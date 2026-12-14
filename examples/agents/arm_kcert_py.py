"""KCert Python-schedule arm (`kcert_py`): agent writes `def schedule(session) -> Session`.

Key properties:
  1. 100% formally verified & tamper-proof: the agent's Python script runs in an isolated CPU-only
     subprocess (CUDA_VISIBLE_DEVICES="", timeout=30s) and ONLY its resulting `session.recipe()`
     JSON crosses the boundary into `Session.replay(mlir, contract, recipe)` -> `session.build()`.
  2. No raw `source.mlir` dump in prompts: uses `stage_digest(session, mlir_text)` to emit a
     compact structural summary per stage (and collapses repeated multi-stage families), keeping
     prompts compact even on large multi-stage pipelines.
"""
from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import traceback
from collections import OrderedDict
from pathlib import Path
from typing import Any, Callable

try:
    from . import arm_cuda as AC
    from . import arm_kcert as AK
except ImportError:  # pragma: no cover
    import arm_cuda as AC  # type: ignore
    import arm_kcert as AK  # type: ignore

REPO_ROOT = AK.REPO_ROOT
TARGET = AK.TARGET


# ---------------------------------------------------------------- compact structural stage digest
_FUNC_RE = re.compile(r"func\.func\s+(?:private\s+)?@([A-Za-z0-9_.$]+)\s*\(([^)]*)\)")


def _extract_func_bodies(mlir_text: str) -> dict[str, tuple[str, str]]:
    """Return {symbol: (arg_sig, body_text)} for each func.func in source.mlir."""
    funcs: dict[str, tuple[str, str]] = {}
    lines = mlir_text.splitlines()
    i = 0
    while i < len(lines):
        m = _FUNC_RE.search(lines[i])
        if m:
            sym, sig = m.group(1), m.group(2)
            depth = lines[i].count("{") - lines[i].count("}")
            body = [lines[i]]
            i += 1
            while i < len(lines) and depth > 0:
                body.append(lines[i])
                depth += lines[i].count("{") - lines[i].count("}")
                i += 1
            funcs[sym] = (sig, "\n".join(body))
        else:
            i += 1
    return funcs


def _classify_stage_body(body: str) -> str:
    has_iter = "iter_args(" in body
    has_bitcast_tf32 = ("arith.bitcast" in body and "4096" in body and "-8192" in body)
    n_fma = body.count("math.fma")
    has_subf = "arith.subf" in body
    has_mul_add = ("arith.mulf" in body and "arith.addf" in body)
    flags: list[str] = []

    if has_iter:
        # Check whether memref.store happens inside an iter_args loop (row scan like cumsum)
        if has_bitcast_tf32 and n_fma >= 3 and has_subf:
            kind = "3fma-split-tf32-contraction"
        elif has_bitcast_tf32 and (n_fma >= 1 or has_mul_add):
            kind = "single-tf32-contraction"
        elif n_fma >= 1 or has_mul_add:
            kind = "fp32-contraction-or-fold"
        else:
            kind = "reduction-fold"
        if "memref.store" in body:
            # Heuristic: carried scan stores inside the iter_args block
            after_iter = body.split("iter_args(", 1)[1]
            if "memref.store" in after_iter.split("scf.yield", 1)[0]:
                kind = "carried-row-scan"
                if body.count("memref.load") >= 2:
                    flags.append("masked")
        if "arith.maxnumf" in body or "arith.maximumf" in body or "arith.cmpf ogt" in body:
            flags.append("has-max")
    else:
        kind = "elementwise"
        if "math.sqrt" in body:
            flags.append("has-sqrt(no-vec)")
        if "math.fma" in body:
            flags.append("has-fma(no-vec)")
        if any(k in body for k in ("arith.index_cast", "arith.sitofp", "arith.uitofp", "arith.ext", "arith.trunc")):
            flags.append("has-cast(no-vec)")

    n_loops = body.count("scf.for ")
    flags.append(f"loops={n_loops}")
    return f"{kind} [{', '.join(flags)}]"


def stage_digest(session: Any, mlir_text: str, collapse_threshold: int = 30) -> str:
    """Compact structural summary of all stages (collapses repeated L3 families when >threshold)."""
    funcs = _extract_func_bodies(mlir_text)
    entries: list[tuple[str, str, str]] = []
    for st in session.stages():
        sym = getattr(st, "symbol", st.id)
        sig, body = funcs.get(sym, ("", ""))
        form = _classify_stage_body(body) if body else "unknown"
        labels = session.labels(st.id)
        shapes = re.findall(r"memref<[^>]+>", sig)[:4]
        desc = f"form={form} labels={json.dumps(labels)} memrefs={shapes}"
        # Pattern key for collapsing e.g. s12_bmm_0..41 -> s<N>_bmm_<M>
        pat = re.sub(r"\d+", "*", st.id)
        entries.append((st.id, pat, desc))

    if len(entries) <= collapse_threshold:
        return "\n".join(f"- {sid}: {desc}" for sid, _, desc in entries)

    # Group by (pattern, desc) to collapse 695-stage L3 transformers into ~15-25 concise lines
    groups: OrderedDict[tuple[str, str], list[str]] = OrderedDict()
    for sid, pat, desc in entries:
        groups.setdefault((pat, desc), []).append(sid)

    out = [f"Total stages: {len(entries)} (grouped by identical structure):"]
    for (pat, desc), sids in groups.items():
        if len(sids) == 1:
            out.append(f"- {sids[0]}: {desc}")
        else:
            sample = ", ".join(sids[:3]) + (f", ..., {sids[-1]}" if len(sids) > 3 else "")
            out.append(f"- glob `{pat}` ({len(sids)} stages: {sample}): {desc}")
    return "\n".join(out)


# ---------------------------------------------------------------- sandboxed Python schedule runner
_RUNNER_CODE = r'''
import json, sys, traceback
from pathlib import Path
from kcert import Session, Rejected

spec = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
out_path = Path(sys.argv[2])
try:
    contract = json.loads(Path(spec["contract_path"]).read_text(encoding="utf-8"))
    sess = Session(Path(spec["mlir_path"]), contract, target=spec["target"],
                   allowed_policies=tuple(spec["policies"]))
    ns = {"Session": Session, "Rejected": Rejected}
    exec(compile(Path(spec["script_path"]).read_text(encoding="utf-8"), spec["script_path"], "exec"), ns)
    fn = ns.get("schedule")
    if not callable(fn):
        raise ValueError("Script must define a callable `def schedule(session): ... return session`")
    res = fn(sess)
    if not isinstance(res, Session):
        raise TypeError(f"schedule(session) must return a kcert.Session, got {type(res).__name__}")
    unlowered = [st for st in res.stages() if not getattr(st, "dead", False) and st.state == "serial"]
    if unlowered:
        sample = [{"stage": st.id, "labels": res.labels(st.id)} for st in unlowered[:8]]
        out_path.write_text(json.dumps({
            "ok": False, "error_type": "UnloweredStages",
            "feedback": {
                "code": "unlowered_stages",
                "reason": f"{len(unlowered)} non-dead serial stage(s) were left unlowered; every stage must end in state='lowered'.",
                "sample_unlowered": sample,
                "hint": "Pass kwargs directly to session.lower(..., grid=..., block=..., integers=...) — NEVER params={...}. Do not silently swallow Rejected without a fallback; raise the last Rejected reason if a stage cannot be lowered.",
            },
        }), encoding="utf-8")
    else:
        out_path.write_text(json.dumps({
            "ok": True,
            "recipe": res.recipe(),
            "summary": res.summary(),
            "candidate_identity": res.candidate_identity,
        }), encoding="utf-8")
except Rejected as exc:
    out_path.write_text(json.dumps({
        "ok": False, "error_type": "Rejected",
        "feedback": {"code": exc.code, "reason": exc.reason, "diagnostic": exc.diagnostic},
    }), encoding="utf-8")
except Exception as exc:
    out_path.write_text(json.dumps({
        "ok": False, "error_type": type(exc).__name__,
        "feedback": {"code": "script_error", "reason": f"{type(exc).__name__}: {exc}",
                     "traceback": traceback.format_exc()[-2000:]},
    }), encoding="utf-8")
'''


def run_schedule_script(
    script_path: Path, *, mlir_path: Path, contract_path: Path, policies: tuple[str, ...], timeout_s: int = 90,
) -> dict[str, Any]:
    """Execute user's `schedule(session)` in a CPU-only subprocess and return its recipe JSON."""
    with tempfile.TemporaryDirectory(prefix="kcert_py_") as td:
        spec_p = Path(td) / "spec.json"
        out_p = Path(td) / "out.json"
        spec_p.write_text(json.dumps({
            "script_path": str(script_path),
            "mlir_path": str(mlir_path),
            "contract_path": str(contract_path),
            "target": TARGET,
            "policies": list(policies),
        }), encoding="utf-8")
        env = {**os.environ, "CUDA_VISIBLE_DEVICES": ""}
        proc = subprocess.run(
            [sys.executable, "-c", _RUNNER_CODE, str(spec_p), str(out_p)],
            cwd=str(REPO_ROOT), env=env, capture_output=True, text=True, timeout=timeout_s,
        )
        if not out_p.exists():
            raise AK.ActionError("ScriptError", {
                "code": "script_crash",
                "reason": f"schedule subprocess exited {proc.returncode}: {(proc.stderr or proc.stdout)[-800:]}",
            })
        data = json.loads(out_p.read_text(encoding="utf-8"))
        if not data.get("ok"):
            fb = data.get("feedback") or {}
            diag = fb.get("diagnostic") or {}
            fam = diag.get("family")
            if isinstance(fam, str) and fam in AK._PREMISE_HINTS:
                fb["premise_hint"] = AK._PREMISE_HINTS[fam]
            raise AK.ActionError(str(data.get("error_type") or "ScriptError"), fb)
        return data


def kcert_py_candidate(
    ind: AC.KernelIndividual, *, raw_py_text: str, mlir_path: Path, contract_path: Path,
    contract: dict[str, Any], policies: tuple[str, ...], task: Any, regime: str,
    phase: str, round_idx: int, code_dir: Path, eval_dir: Path, rej_dir: Path,
    evaluate_fn: Callable[..., Any], candidate_cls: type, timeout_s: int,
    launch_meta: dict[str, Any] | None = None,
) -> None:
    """Execute `schedule(session)` in CPU sandbox -> `Session.replay()` -> `session.build()` -> harness."""
    from kcert import Session

    stem = f"round{round_idx:03d}_{phase}"
    extra: dict[str, Any] = {}
    try:
        try:
            code = AC.extract_code_block(raw_py_text)
        except RuntimeError as exc:
            raise AK.ActionError("InvalidScript", {"code": "no_code_block", "reason": str(exc)[:500]}) from exc
        ind.code = code
        ind.code_path.write_text(code, encoding="utf-8")

        out = run_schedule_script(
            ind.code_path, mlir_path=mlir_path, contract_path=contract_path, policies=policies,
        )
        recipe = out["recipe"]
        # Replay from scratch on pristine inputs (guarantees 100% formal verification & zero tampering)
        session = Session.replay(mlir_path, contract, recipe)
        if session.candidate_identity != out["candidate_identity"]:
            raise AK.ActionError("ReplayMismatch", {
                "code": "replay_mismatch",
                "reason": f"replayed {session.candidate_identity} != {out['candidate_identity']}",
            })
        recipe_path = code_dir / f"{stem}_recipe.json"
        recipe_path.write_text(json.dumps(session.recipe(), indent=2, sort_keys=True), encoding="utf-8")
        extra.update(recipe=str(recipe_path), session_summary=session.summary(),
                     candidate_identity=session.candidate_identity, replay_verified=True)
        ind.session, ind.recipe_path = session, recipe_path

        build_dir = code_dir / f"{stem}_build"
        if build_dir.exists():
            shutil.rmtree(build_dir)
        receipt = session.build(build_dir)
        ind.build_dir = build_dir
        extra["build"] = {"dir": str(build_dir), "cache_misses": receipt.cache_misses,
                          "artifacts": sorted(p.name for p in build_dir.iterdir()),
                          "emission_assurance": {rec["id"]: rec["emission_assurance"] for rec in receipt.stages}}

        cand = candidate_cls(kind="kcert_build", path=str(build_dir),
                             meta={**(launch_meta or {}), "round": round_idx, "phase": phase, "id": ind.id,
                                   "candidate_identity": session.candidate_identity})
        res = evaluate_fn(task, cand, regime, timeout_s=timeout_s)
        ind.eval_result = res
        if res.compiled and res.correct:
            sp = getattr(res, "speedup_eager", None)
            ind.metrics = {"runnable": True, "phase": phase, **AC._to_dict(res), "kcert": extra}
            ind.score = float(sp) if sp is not None else 0.0
            print(f"[{phase}] score={ind.score:.4f}", flush=True)
        else:
            msg = res.error or AC._last_n_lines(res.log or "")
            ind.metrics = {"runnable": False, "phase": phase,
                           "error_type": "CompilationError" if not res.compiled else "AccuracyError",
                           "message": msg or "failed with no message", **AC._to_dict(res), "kcert": extra}
            ind.score = float("-inf")
            print(f"[{phase}] failed: {str(msg)[:200]}", flush=True)
    except AK.ActionError as exc:
        fb = json.dumps(exc.feedback, indent=2, default=str)
        (rej_dir / f"{stem}_{exc.error_type}.json").write_text(fb, encoding="utf-8")
        ind.metrics = {"runnable": False, "phase": phase, "error_type": exc.error_type, "message": fb,
                       "kcert": extra, "gpu_used": False}
        ind.score = float("-inf")
        print(f"[{phase}] {exc.error_type}: {exc.feedback.get('code')} (no GPU used)", flush=True)
    except Exception as exc:  # noqa: BLE001
        err_type = "BuildError" if getattr(ind, "build_dir", None) is None else type(exc).__name__
        ind.metrics = {"runnable": False, "phase": phase, "error_type": err_type,
                       "message": f"{type(exc).__name__}: {exc}\n{traceback.format_exc()[-1500:]}", "kcert": extra}
        ind.score = float("-inf")
        print(f"[{phase}] {err_type}: {exc}", flush=True)
    (eval_dir / f"{stem}_eval.json").write_text(json.dumps(ind.metrics, indent=2, default=str), encoding="utf-8")


# ---------------------------------------------------------------- CudaForge Coder/Judge loop for kcert_py
_JUDGE_REPAIR_SYS_PY = (
    "You are an expert KCert GPU schedule engineer diagnosing why a Python `def schedule(session)` script "
    "failed KCert formal verification or execution. Given the PyTorch reference, compact KCert stage digest, "
    "failing Python schedule, and error/rejection log, identify the exact root cause and concrete fix. "
    "Output a concise JSON object with keys `root_cause` and `fix`."
)

_JUDGE_OPT_SYS_PY = (
    "You are an expert NVIDIA A100 GPU performance engineer optimizing a KCert Python `def schedule(session)` script. "
    "Given the PyTorch reference, compact KCert stage digest, current schedule, measured speedups, and hardware profile, "
    "propose ONE concrete, high-impact schedule improvement (e.g. better pass/tile/grid/block/fusion/expand/drop_param). "
    "Output a concise JSON object with keys `bottleneck` and `strategy`."
)


def run_task(
    task: Any,
    *,
    regime: str,
    client: Any,
    out_dir: Path,
    rounds: int = 10,
    gpu: str = "A100",
    profiler_backend: str = "torch",
    profile_target: str = "current",
    evaluate_fn: Callable[..., Any] | None = None,
    candidate_cls: type | None = None,
    profile_fn: Callable[..., str] | None = None,
    final_hidden: bool = True,
    timeout_s: int = 120,
    launch_meta_override: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """CudaForge Coder/Judge sequential loop (`--rounds 10`) for Arm B (`kcert_py`)."""
    from . import accelopt_loop as AL
    from .prompts_kcert import prompts as KP
    from .bedrock_client import BudgetExceeded

    if evaluate_fn is None or candidate_cls is None:
        evaluate_fn, candidate_cls = AC._default_harness()
    if profile_fn is None:
        profile_fn = AC._default_profile()

    code_dir, eval_dir = out_dir / "code", out_dir / "evaluation"
    io_dir, prof_dir, rej_dir = eval_dir / "llm_io", out_dir / "profiling", eval_dir / "rejections"
    for d in (code_dir, eval_dir, io_dir, prof_dir, rej_dir):
        d.mkdir(parents=True, exist_ok=True)

    launch_meta = launch_meta_override if launch_meta_override is not None else AK.task_launch_meta(task, regime)
    base, mlir_path, contract, policies = AK._make_session(task, regime)
    _, contract_rel = task.pipeline_for(regime)
    contract_path = Path(contract_rel) if Path(contract_rel).is_absolute() else REPO_ROOT / contract_rel

    ref = Path(getattr(task, "model_py", None) or task.kernelbench_py)
    arch_path = ref if ref.is_absolute() else REPO_ROOT / ref
    ref_source = arch_path.read_text(encoding="utf-8")
    digest_text = stage_digest(base, mlir_path.read_text(encoding="utf-8"))
    ctx = (
        f"# PyTorch Reference\n```python\n{ref_source}\n```\n\n"
        f"# KCert Stage Digest (compact structural view — no raw MLIR)\n{digest_text}\n"
    )

    coder_sys = KP.coder_system(regime, policies) + "\n\n" + AL._PY_SCHED_INSTRUCTIONS
    ref_doc = KP.REGIME[regime] + f"\nAllowed policies: {list(policies)}.\n\n" + KP._reference(regime, policies, target=TARGET)
    judge_repair_sys = _JUDGE_REPAIR_SYS_PY + "\n\n" + ref_doc
    judge_opt_sys = _JUDGE_OPT_SYS_PY + "\n\n" + ref_doc

    client.transcript_dir = out_dir / "transcripts"
    ledger = client.ledger
    tid = task.task_id

    def call_llm(prompt: str, sys_prompt: str, call_type: str, round_idx: int) -> str:
        return client.chat(sys_prompt, prompt, call_type=call_type, round_idx=round_idx, task_id=tid)

    current: AC.KernelIndividual | None = None
    best: AC.KernelIndividual | None = None
    best_score = float("-inf")
    best_round = None
    history: list[dict[str, Any]] = []
    stopped = "completed"
    nid = 0
    t_start = time.monotonic()

    try:
        for round_idx in range(rounds):
            if ledger is not None and ledger.over_budget(tid):
                raise BudgetExceeded("budget reached before round start")
            print(f"[{tid}/kcert_py] Round {round_idx}", flush=True)
            if round_idx == 0:
                phase, call_type = "seed", "seed"
                prompt = (
                    ctx + f"\nWrite `def schedule(session): ... return session` to lower every stage "
                    f"to a fast {gpu} GPU kernel.\nOutput ONE ```python block."
                )
                (io_dir / f"round{round_idx:03d}_seed_prompt.txt").write_text(prompt, encoding="utf-8")
            else:
                is_runnable = bool((current.metrics or {}).get("runnable", False)) if current else False
                if not is_runnable:
                    phase, call_type = "repair", "repair"
                    error_log = AC._last_n_lines((current.metrics or {}).get("message", ""), 120) if current else ""
                    jp = (
                        ctx + f"\n# Failed Python Schedule\n```python\n{current.code if current else ''}\n```\n\n"
                        f"# Error / Rejection Log\n```\n{error_log}\n```\n\n"
                        "Diagnose the root cause and concrete fix in JSON."
                    )
                    (io_dir / f"round{round_idx:03d}_problem_identify_prompt.txt").write_text(jp, encoding="utf-8")
                    raw_j = call_llm(jp, judge_repair_sys, "problem_identify", round_idx)
                    (io_dir / f"{round_idx}_raw_problem_identify_reply.txt").write_text(raw_j, encoding="utf-8")
                    try:
                        problem: Any = AC.extract_json(raw_j)
                    except ValueError:
                        problem = raw_j
                    prompt = (
                        ctx + f"\n# Failed Python Schedule\n```python\n{current.code if current else ''}\n```\n\n"
                        f"# Error / Rejection Log\n```\n{error_log}\n```\n\n"
                        f"# Judge Diagnosis\n```json\n{json.dumps(problem, indent=2) if not isinstance(problem, str) else problem}\n```\n\n"
                        "Fix `def schedule(session): ... return session` so every stage verifies and lowers cleanly. Output ONE ```python block."
                    )
                    (io_dir / f"round{round_idx:03d}_repair_prompt.txt").write_text(prompt, encoding="utf-8")
                else:
                    phase, call_type = "opt", "optimization"
                    target = best if (profile_target == "best" and best is not None) else current
                    block = AK._profile_block(profile_fn, task, candidate_cls, target, regime, profiler_backend, round_idx, launch_meta)
                    (prof_dir / f"round{round_idx:03d}_profile.txt").write_text(block, encoding="utf-8")
                    jp = (
                        ctx + f"\n# Current Python Schedule ({AK._measured(target)})\n```python\n{target.code}\n```\n\n"
                        f"# Hardware Profile\n{block}\n\n"
                        "Propose one high-impact KCert schedule optimization strategy in JSON."
                    )
                    (io_dir / f"round{round_idx:03d}_judge_optimization_prompt.txt").write_text(jp, encoding="utf-8")
                    raw_j = call_llm(jp, judge_opt_sys, "judge_optimization", round_idx)
                    (io_dir / f"{round_idx}_optimization_strategy_reply.txt").write_text(raw_j, encoding="utf-8")
                    try:
                        strategy: Any = AC.extract_json(raw_j)
                    except ValueError:
                        strategy = raw_j
                    prompt = (
                        ctx + f"\n# Current Python Schedule ({AK._measured(target)})\n```python\n{target.code}\n```\n\n"
                        f"# Optimization Strategy\n```json\n{json.dumps(strategy, indent=2) if not isinstance(strategy, str) else strategy}\n```\n\n"
                        "Update `def schedule(session): ... return session` to implement this optimization. Output ONE ```python block."
                    )
                    (io_dir / f"round{round_idx:03d}_opt_prompt.txt").write_text(prompt, encoding="utf-8")

            raw = call_llm(prompt, coder_sys, call_type, round_idx)
            (io_dir / f"{round_idx}_raw_reply.txt").write_text(raw, encoding="utf-8")
            ind = AC.KernelIndividual("", nid)
            ind.code_path = code_dir / f"round{round_idx:03d}_{call_type}_sched{nid:04d}.py"
            kcert_py_candidate(
                ind, raw_py_text=raw, mlir_path=mlir_path, contract_path=contract_path,
                contract=contract, policies=policies, task=task, regime=regime,
                phase=phase, round_idx=round_idx, code_dir=code_dir, eval_dir=eval_dir,
                rej_dir=rej_dir, evaluate_fn=evaluate_fn, candidate_cls=candidate_cls,
                timeout_s=timeout_s, launch_meta=launch_meta,
            )
            nid += 1

            current = ind
            runnable = bool((ind.metrics or {}).get("runnable", False))
            history.append({
                "round": round_idx, "phase": phase, "runnable": runnable,
                "score": ind.score if runnable else None,
                "code_path": str(ind.code_path),
                "error": None if runnable else (ind.metrics or {}).get("message", "")[:500],
            })
            if runnable and ind.score is not None and ind.score > best_score:
                best, best_score, best_round = ind, ind.score, round_idx
                (out_dir / "best_schedule.py").write_text(ind.code, encoding="utf-8")
                if getattr(ind, "recipe_path", None) and Path(ind.recipe_path).exists():
                    shutil.copyfile(ind.recipe_path, out_dir / "best_recipe.json")
    except BudgetExceeded as exc:
        stopped = f"budget: {exc}"
        print(f"[{tid}/kcert_py] circuit breaker: {exc}", flush=True)

    final = None
    if best is not None and final_hidden and getattr(best, "build_dir", None) is not None:
        try:
            cand = candidate_cls(
                kind="kcert_build", path=str(best.build_dir),
                meta={**(launch_meta or {}), "final": True},
            )
            final = AC._to_dict(evaluate_fn(task, cand, regime, hidden=True, timeout_s=timeout_s))
        except Exception as exc:  # noqa: BLE001
            final = {"error": f"final hidden evaluation raised: {exc}"}

    summary = {
        "framework": "cudaforge",
        "task_id": tid, "regime": regime, "model": client.model, "region": client.region,
        "rounds_requested": rounds, "rounds_run": len(history), "stopped_reason": stopped,
        "profiler": profiler_backend, "profile_target": profile_target,
        "best_round": best_round,
        "best_score": best_score if best is not None else None,
        "best_runnable": best is not None,
        "best_kernel": str(out_dir / "best_recipe.json") if best is not None else None,
        "final_hidden_eval": final,
        "cost": ledger.summary(tid) if ledger is not None else None,
        "wall_s": round(time.monotonic() - t_start, 2),
        "history": history,
    }
    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2, default=str), encoding="utf-8")
    return summary
