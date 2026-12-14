"""Raw CUDA arm: OptimAI-Lab/CudaForge Coder/Judge loop with the shared harness and cost ledger.

Minimal port of ``_run_single_task`` from CudaForge ``main.py``:

  1. LLM backend:  ``query_server`` -> ``LLMProvider`` / ``BedrockClient`` (+ usage ledger, $ breaker)
  2. ``_bench_and_score`` -> ``harness.evaluate`` (shared timing / correctness / hack harness)
  3. ``run_ncu`` / ``profile_bench`` -> ``profiler.profile`` (backend ncu | torch | none)
  4. regime instruction appended to the Coder and Judge-optimization system prompts
"""
from __future__ import annotations

import argparse
import dataclasses
import json
import os
import re
import sys
import time
import traceback
from pathlib import Path
from typing import Any, Callable

try:
    from .bedrock_client import BedrockClient, BudgetExceeded
    from .ledger import Ledger, DEFAULT_BUDGET_USD
    from .prompts_cuda.generate_custom_cuda import build_seed_prompt, default_system_prompt
    from .prompts_cuda.error import build_error_prompt
    from .prompts_cuda.optimization import build_optimization_prompt
    from .prompts_cuda.judger_repair import build_correctness_prompts
    from .prompts_cuda.judger_optimization import build_judger_optimization_prompts
    from .prompts_cuda.regime import regime_instruction
except ImportError:  # pragma: no cover - flat import when run as a script
    from bedrock_client import BedrockClient, BudgetExceeded  # type: ignore
    from ledger import Ledger, DEFAULT_BUDGET_USD  # type: ignore
    from prompts_cuda.generate_custom_cuda import build_seed_prompt, default_system_prompt  # type: ignore
    from prompts_cuda.error import build_error_prompt  # type: ignore
    from prompts_cuda.optimization import build_optimization_prompt  # type: ignore
    from prompts_cuda.judger_repair import build_correctness_prompts  # type: ignore
    from prompts_cuda.judger_optimization import build_judger_optimization_prompts  # type: ignore
    from prompts_cuda.regime import regime_instruction  # type: ignore

REPO_ROOT = Path(__file__).resolve().parents[2]
# Large run outputs (kernels, transcripts); override with KCERT_EVAL_OUT.
DEFAULT_OUT_ROOT = Path(os.environ.get("KCERT_EVAL_OUT", REPO_ROOT / "outputs" / "agents")) / "arm_cuda"


# ---------------------------------------------------------------- upstream helpers (ported)
_CODE_FENCE_OPEN_RE = re.compile(r"```(?:[A-Za-z0-9_+\-]+)?\s*\n?")


def extract_code_block(text: str) -> str:
    """CudaForge utils/kernel_io.extract_code_block, minus the dump-to-cwd side effect."""
    text = text or ""
    m_open = _CODE_FENCE_OPEN_RE.search(text)
    if not m_open:
        raise RuntimeError("No ``` code block found in LLM output")
    start = m_open.end()
    m_close = re.search(r"```", text[start:])
    block = text[start:start + m_close.start()] if m_close else text[start:]
    return block.strip() + "\n"


def extract_json(raw: str) -> Any:
    """CudaForge utils/kernel_io.extract_json (verbatim logic)."""
    if not isinstance(raw, str):
        raw = str(raw)
    match = re.search(r"```(?:json)?\s*([\s\S]*?)\s*```", raw, re.IGNORECASE)
    if match:
        try:
            return json.loads(match.group(1).strip())
        except json.JSONDecodeError:
            pass
    match = re.search(r"(\{[\s\S]*\}|\[[\s\S]*\])", raw)
    if match:
        try:
            return json.loads(match.group(1).strip())
        except json.JSONDecodeError:
            pass
    try:
        return json.loads(raw.strip())
    except json.JSONDecodeError:
        raise ValueError(f"Failed to extract valid JSON from reply:\n{raw}")


def _last_n_lines(text: str, n: int = 150) -> str:
    lines = (text or "").splitlines()
    return "\n".join(lines[-n:]) if len(lines) > n else (text or "")


class KernelIndividual:
    """CudaForge scripts/individual.py (id/code/metrics/score/code_path)."""

    def __init__(self, code: str, ind_id: int):
        self.id = ind_id
        self.code = code
        self.metrics: dict[str, Any] | None = None
        self.score: float | None = None
        self.code_path: Path | None = None
        self.eval_result: Any = None


def _to_dict(obj: Any) -> dict[str, Any]:
    if dataclasses.is_dataclass(obj) and not isinstance(obj, type):
        return dataclasses.asdict(obj)
    return dict(vars(obj)) if hasattr(obj, "__dict__") else {"repr": repr(obj)}


# ---------------------------------------------------------------- swap point 2: harness
def _default_harness() -> tuple[Callable[..., Any], type]:
    try:
        from .harness import evaluate, Candidate
    except ImportError:  # pragma: no cover
        from harness import evaluate, Candidate  # type: ignore
    return evaluate, Candidate


def _default_profile() -> Callable[..., str]:
    try:
        from .profiler import profile
    except ImportError:  # pragma: no cover
        from profiler import profile  # type: ignore
    return profile


def bench_and_score(ind: KernelIndividual, *, task: Any, regime: str, phase: str, round_idx: int,
                    evaluate_fn: Callable[..., Any], candidate_cls: type, eval_dir: Path,
                    timeout_s: int = 120) -> None:
    """Replacement for CudaForge ``_bench_and_score``: fill ``ind.metrics`` / ``ind.score`` from the
    shared harness. ``runnable`` means compiled and correct (upstream raises on accuracy failure)."""
    cand = candidate_cls(kind="cuda_src", path=str(ind.code_path),
                         meta={"round": round_idx, "phase": phase, "id": ind.id})
    try:
        res = evaluate_fn(task, cand, regime, timeout_s=timeout_s)
        ind.eval_result = res
        runnable = bool(res.compiled and res.correct)
        if runnable:
            sp = getattr(res, "speedup_eager", None)
            ind.metrics = {"runnable": True, "phase": phase, **_to_dict(res)}
            ind.score = float(sp) if sp is not None else 0.0
            print(f"[{phase}] score={ind.score:.4f}")
        else:
            msg = res.error or _last_n_lines(res.log or "")
            ind.metrics = {"runnable": False, "phase": phase, "error_type":
                           "CompilationError" if not res.compiled else "AccuracyError",
                           "message": msg or "failed with no message", **_to_dict(res)}
            ind.score = float("-inf")
            print(f"[{phase}] failed: {str(msg)[:200]}")
    except Exception as exc:  # noqa: BLE001 - harness crash must not kill the loop
        ind.metrics = {"runnable": False, "phase": phase, "error_type": type(exc).__name__,
                       "message": f"harness raised: {exc}\n{traceback.format_exc()[-1500:]}"}
        ind.score = float("-inf")
        print(f"[{phase}] harness exception: {exc}")
    (eval_dir / f"round{round_idx:03d}_{phase}_eval.json").write_text(
        json.dumps(ind.metrics, indent=2, default=str), encoding="utf-8")


_NO_DELEGATION_RULE = (
    "\n\nSTRICT NO-DELEGATION RULE: You MUST write custom CUDA C++ kernels for ALL compute operations "
    "(matmul, conv, norm, softmax, rnn, elementwise, reductions). Do NOT delegate compute to PyTorch "
    "(`F.conv*`, `F.linear`, `torch.matmul`, `torch.bmm`, `nn.Conv*`, `nn.Linear`, `nn.GRU`, `nn.LayerNorm`, etc.) "
    "or external libraries (cuBLAS, cuDNN, CUTLASS, thrust, cub). Any candidate with library delegation "
    "will be rejected immediately."
)


# ---------------------------------------------------------------- the loop
def run_task(
    task: Any,
    *,
    regime: str,
    client: BedrockClient,
    out_dir: Path,
    rounds: int = 10,
    gpu: str = "A100",
    profiler_backend: str = "none",
    profile_target: str = "current",
    evaluate_fn: Callable[..., Any] | None = None,
    candidate_cls: type | None = None,
    profile_fn: Callable[..., str] | None = None,
    final_hidden: bool = True,
    timeout_s: int = 120,
    ban_delegation: bool = False,
) -> dict[str, Any]:
    if evaluate_fn is None or candidate_cls is None:
        evaluate_fn, candidate_cls = _default_harness()
    if profile_fn is None:
        profile_fn = _default_profile()

    ref = Path(getattr(task, "model_py", None) or task.kernelbench_py)
    arch_path = ref if ref.is_absolute() else REPO_ROOT / ref
    code_dir, eval_dir = out_dir / "code", out_dir / "evaluation"
    io_dir, prof_dir = eval_dir / "llm_io", out_dir / "profiling"
    for d in (code_dir, eval_dir, io_dir, prof_dir):
        d.mkdir(parents=True, exist_ok=True)

    regime_txt = regime_instruction(regime) + (_NO_DELEGATION_RULE if ban_delegation else "")
    coder_sys = default_system_prompt + regime_txt
    client.transcript_dir = out_dir / "transcripts"
    ledger = client.ledger
    tid = task.task_id

    def call_llm(prompt: str, sys_prompt: str | None, call_type: str, round_idx: int) -> str:
        sp = coder_sys if sys_prompt is None else sys_prompt
        return client.chat(sp, prompt, call_type=call_type, round_idx=round_idx, task_id=tid)

    def llm_to_kernel(prompt: str, round_idx: int, call_type: str, nid: int) -> KernelIndividual:
        raw = call_llm(prompt, None, call_type, round_idx)
        (io_dir / f"{round_idx}_raw_reply.txt").write_text(raw, encoding="utf-8")
        err = None
        try:
            code = extract_code_block(raw)
        except RuntimeError as exc:  # upstream crashes here; we record a failed candidate
            code, err = raw if raw.strip() else "# empty reply\n", str(exc)
        ind = KernelIndividual(code, nid)
        ind.code_path = code_dir / f"round{round_idx:03d}_{call_type}_kernel_{nid:04d}.py"
        ind.code_path.write_text(code, encoding="utf-8")
        ind.extract_error = err  # type: ignore[attr-defined]
        return ind

    current: KernelIndividual | None = None
    best: KernelIndividual | None = None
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
            print(f"[{tid}] Round {round_idx}")
            if round_idx == 0:
                phase = "seed"
                seed_prompt = build_seed_prompt(arch_path=arch_path, gpu_name=gpu)
                (io_dir / f"round{round_idx:03d}_seed_prompt.txt").write_text(seed_prompt, encoding="utf-8")
                ind = llm_to_kernel(seed_prompt, round_idx, "seed", nid)
            else:
                is_runnable = bool((current.metrics or {}).get("runnable", False)) if current else False
                if not is_runnable:
                    phase = "repair"
                    error_log = _last_n_lines((current.metrics or {}).get("message", "")) if current else ""
                    prob_sys, prob_prompt = build_correctness_prompts(
                        error_log=error_log, arch_path=arch_path, cuda_code=current.code)
                    (io_dir / f"round{round_idx:03d}_problem_identify_prompt.txt").write_text(
                        prob_prompt, encoding="utf-8")
                    raw = call_llm(prob_prompt, prob_sys, "problem_identify", round_idx)
                    (io_dir / f"{round_idx}_raw_problem_identify_reply.txt").write_text(raw, encoding="utf-8")
                    try:
                        problem = extract_json(raw)
                    except ValueError:  # upstream crashes; we pass no hint
                        problem = None
                    repair_prompt = build_error_prompt(
                        old_code=current.code, error_log=error_log, problem=problem, gpu_name=gpu)
                    (io_dir / f"round{round_idx:03d}_repair_prompt.txt").write_text(repair_prompt, encoding="utf-8")
                    ind = llm_to_kernel(repair_prompt, round_idx, "repair", nid)
                else:
                    phase = "opt"
                    target = best if (profile_target == "best" and best is not None) else current
                    block = _profile_block(profile_fn, task, candidate_cls, target, regime,
                                           profiler_backend, round_idx)
                    (prof_dir / f"round{round_idx:03d}_profile.txt").write_text(block, encoding="utf-8")
                    judge_sys, judge_prompt = build_judger_optimization_prompts(
                        arch_path=arch_path, gpu_name=gpu, ncu_metrics_block=block, cuda_code=target.code)
                    judge_sys += regime_txt
                    (io_dir / f"round{round_idx:03d}_judge_optimization_prompt.txt").write_text(
                        judge_prompt, encoding="utf-8")
                    raw = call_llm(judge_prompt, judge_sys, "judge_optimization", round_idx)
                    (io_dir / f"{round_idx}_optimization_strategy_reply.txt").write_text(raw, encoding="utf-8")
                    try:
                        strategy = extract_json(raw)
                    except ValueError:  # upstream crashes; pass the raw text as the strategy
                        strategy = raw
                    opt_prompt = build_optimization_prompt(
                        arch_path=target.code_path, gpu_name=gpu, optimization_suggestion=strategy)
                    (io_dir / f"round{round_idx:03d}_opt_prompt.txt").write_text(opt_prompt, encoding="utf-8")
                    ind = llm_to_kernel(opt_prompt, round_idx, "optimization", nid)
            nid += 1

            if getattr(ind, "extract_error", None):
                ind.metrics = {"runnable": False, "phase": phase, "error_type": "NoCodeBlock",
                               "message": ind.extract_error}  # type: ignore[attr-defined]
                ind.score = float("-inf")
                (eval_dir / f"round{round_idx:03d}_{phase}_eval.json").write_text(
                    json.dumps(ind.metrics, indent=2), encoding="utf-8")
            elif ban_delegation:
                from . import hacks as _hacks
                hits = _hacks.scan_fallback_source(ind.code)
                if hits:
                    msg = (
                        "DelegationError: Library delegation (torch_fallback) is disallowed under --ban-delegation. "
                        f"Detected forbidden PyTorch/library compute calls: {', '.join(hits[:12])}. "
                        "Replace them with custom CUDA C++ kernels."
                    )
                    ind.metrics = {"runnable": False, "phase": phase, "error_type": "DelegationError",
                                   "message": msg, "gpu_used": False}
                    ind.score = float("-inf")
                    print(f"[{phase}] DelegationError: {', '.join(hits[:5])} (no GPU used)", flush=True)
                    (eval_dir / f"round{round_idx:03d}_{phase}_eval.json").write_text(
                        json.dumps(ind.metrics, indent=2), encoding="utf-8")
                else:
                    bench_and_score(ind, task=task, regime=regime, phase=phase, round_idx=round_idx,
                                    evaluate_fn=evaluate_fn, candidate_cls=candidate_cls,
                                    eval_dir=eval_dir, timeout_s=timeout_s)
            else:
                bench_and_score(ind, task=task, regime=regime, phase=phase, round_idx=round_idx,
                                evaluate_fn=evaluate_fn, candidate_cls=candidate_cls,
                                eval_dir=eval_dir, timeout_s=timeout_s)

            current = ind
            runnable = bool((ind.metrics or {}).get("runnable", False))
            history.append({"round": round_idx, "phase": phase, "runnable": runnable,
                            "score": ind.score if runnable else None,
                            "code_path": str(ind.code_path),
                            "error": None if runnable else (ind.metrics or {}).get("message", "")[:500]})
            if runnable and ind.score is not None and ind.score > best_score:
                best, best_score, best_round = ind, ind.score, round_idx
                (out_dir / "best_kernel.py").write_text(ind.code, encoding="utf-8")
    except BudgetExceeded as exc:
        stopped = f"budget: {exc}"
        print(f"[{tid}] circuit breaker: {exc}")

    final = None
    if best is not None and final_hidden:
        try:
            cand = candidate_cls(kind="cuda_src", path=str(best.code_path), meta={"final": True})
            final = _to_dict(evaluate_fn(task, cand, regime, hidden=True, timeout_s=timeout_s))
        except Exception as exc:  # noqa: BLE001
            final = {"error": f"final hidden evaluation raised: {exc}"}

    summary = {
        "task_id": tid, "regime": regime, "model": client.model, "region": client.region,
        "rounds_requested": rounds, "rounds_run": len(history), "stopped_reason": stopped,
        "profiler": profiler_backend, "profile_target": profile_target,
        "best_round": best_round,
        "best_score": best_score if best is not None else None,
        "best_runnable": best is not None,
        "best_kernel": str(out_dir / "best_kernel.py") if best is not None else None,
        "final_hidden_eval": final,
        "cost": ledger.summary(tid) if ledger is not None else None,
        "wall_s": round(time.monotonic() - t_start, 2),
        "history": history,
    }
    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2, default=str), encoding="utf-8")
    return summary


def _profile_block(profile_fn: Callable[..., str], task: Any, candidate_cls: type,
                   ind: KernelIndividual | None, regime: str, backend: str, round_idx: int) -> str:
    """Swap point 3: Nsight-Compute JSON block -> profiler.profile() text for the Judge."""
    if ind is None:
        return "(no profile available)"
    cand = candidate_cls(kind="cuda_src", path=str(ind.code_path), meta={"round": round_idx})
    try:
        out = profile_fn(task, cand, regime, backend)
    except Exception as exc:  # noqa: BLE001
        return f"(profiling failed: {type(exc).__name__}: {exc})"
    return out if out else "(profiling disabled)" if backend == "none" else "(empty profile)"


# ---------------------------------------------------------------- CLI
def _build_arg_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser("Arm A: CudaForge raw-CUDA loop on Bedrock + shared harness")
    p.add_argument("--task", "-t", action="append", required=True, help="task_id, e.g. L1_13 (repeatable)")
    p.add_argument("--regime", choices=["fp32", "tf32"], required=True)
    p.add_argument("--model", required=True, help="Bedrock model id / inference profile")
    p.add_argument("--region", default="us-east-1")
    p.add_argument("--round", "--rounds", "-G", dest="rounds", type=int, default=10)
    p.add_argument("--profiler", choices=["ncu", "torch", "none"], default="none")
    p.add_argument("--profile-target", choices=["best", "current"], default="current",
                   help="current = profile & edit the latest runnable kernel (avoids stateless duplicate loops on best)")
    p.add_argument("--gpu", default="A100", help="key in prompts_cuda/gpu_specs.py")
    p.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_ROOT)
    p.add_argument("--run-name", default=None, help="subdirectory name (default: timestamp)")
    p.add_argument("--max-tokens", type=int, default=16384)
    p.add_argument("--temperature", type=float, default=0.2)
    p.add_argument("--top-p", type=float, default=None)
    p.add_argument("--budget-usd", type=float, default=DEFAULT_BUDGET_USD, help="per-task soft cap")
    p.add_argument("--budget-tokens", type=int, default=None)
    p.add_argument("--price-table", default=None)
    p.add_argument("--timeout-s", type=int, default=120)
    p.add_argument("--no-final-hidden", action="store_true")
    return p


def main(argv: list[str] | None = None) -> int:
    args = _build_arg_parser().parse_args(argv)
    try:
        from .tasks import get_task
    except ImportError:  # pragma: no cover
        from tasks import get_task  # type: ignore
    run = args.out_dir / (args.run_name or time.strftime("%Y%m%d_%H%M%S"))
    rc = 0
    for tid in args.task:
        task = get_task(tid)
        tdir = run / tid / args.regime
        tdir.mkdir(parents=True, exist_ok=True)
        ledger = Ledger(tdir / "usage.jsonl", task_id=tid, arm="cuda", regime=args.regime,
                        price_table_path=args.price_table, budget_usd=args.budget_usd,
                        budget_tokens=args.budget_tokens)
        client = BedrockClient(args.model, args.region, ledger=ledger, max_tokens=args.max_tokens,
                               temperature=args.temperature, top_p=args.top_p)
        s = run_task(task, regime=args.regime, client=client, out_dir=tdir, rounds=args.rounds,
                     gpu=args.gpu, profiler_backend=args.profiler, profile_target=args.profile_target,
                     final_hidden=not args.no_final_hidden, timeout_s=args.timeout_s)
        print(json.dumps({k: s[k] for k in ("task_id", "best_score", "best_runnable", "rounds_run",
                                            "stopped_reason", "cost")}, default=str))
        rc |= 0 if s["best_runnable"] else 1
    return rc


if __name__ == "__main__":
    sys.exit(main())
