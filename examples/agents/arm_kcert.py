"""KCert JSON-action arm: Coder/Judge loop emitting ``kcert.Session`` pass schedules.

Loop structure, call types (seed / problem_identify / repair / judge_optimization / optimization), archive
layout, ``summary.json`` schema, CLI flags, LLM client and ``usage.jsonl`` ledger are shared with
``arm_cuda.py``. Differences:

  * The Coder returns a JSON action list (reorder / prune_dead / fuse / expand / lower), applied to a fresh
    ``Session`` built from the task's unoptimized ``source.mlir`` + ``contract.json``.
  * A ``kcert.Rejected`` (or malformed action) is fed back as structured feedback with NO build or GPU use.
  * An accepted schedule is replay-verified (``Session.replay``), built (``session.build``), and only then timed
    through the shared harness as ``Candidate(kind="kcert_build", path=<build dir>)``.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import sys
import time
import traceback
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable

try:
    from . import arm_cuda as A
    from .arm_cuda import extract_json, _last_n_lines, _to_dict, KernelIndividual, _default_harness, _default_profile
    from .bedrock_client import BedrockClient, BudgetExceeded
    from .ledger import Ledger, DEFAULT_BUDGET_USD
    from .prompts_kcert import prompts as P
except ImportError:  # pragma: no cover - flat import when run as a script
    import arm_cuda as A  # type: ignore
    from arm_cuda import extract_json, _last_n_lines, _to_dict, KernelIndividual, _default_harness, _default_profile  # type: ignore
    from bedrock_client import BedrockClient, BudgetExceeded  # type: ignore
    from ledger import Ledger, DEFAULT_BUDGET_USD  # type: ignore
    from prompts_kcert import prompts as P  # type: ignore

REPO_ROOT = A.REPO_ROOT
# Large run outputs (builds, transcripts); override with KCERT_EVAL_OUT.
DEFAULT_OUT_ROOT = Path(os.environ.get("KCERT_EVAL_OUT", REPO_ROOT / "outputs" / "agents")) / "arm_kcert"
TARGET = "a100@v0"


# ---------------------------------------------------------------- actions -> Session calls
class ActionError(Exception):
    """A schedule action that failed; ``feedback`` is the structured, JSON-serializable record for the Judge."""

    def __init__(self, error_type: str, feedback: dict[str, Any]):
        super().__init__(feedback.get("reason", error_type))
        self.error_type, self.feedback = error_type, feedback


_OPS: dict[str, tuple[set[str], set[str]]] = {  # op -> (required, optional)
    "lower": ({"pass"}, {"stage", "stages", "stage_glob", "at", "names", "policy", "params"}),
    "fuse": ({"stages"}, {"via", "name", "mode", "params"}),
    "expand": ({"stage", "via"}, {"names", "policy", "params"}),
    "reorder": ({"first", "second"}, set()),
    "prune_dead": (set(), {"stages"}),
}

_POST_LOWERING_PASSES = {"loop.vectorize", "loop.register_product"}


def parse_actions(raw: str) -> list[dict[str, Any]]:
    obj = extract_json(raw)
    actions = obj.get("actions") if isinstance(obj, dict) else obj
    if not isinstance(actions, list) or not all(isinstance(a, dict) for a in actions):
        raise ValueError('expected {"actions": [ {...}, ... ]}')
    return actions


def apply_action(session: Any, a: dict[str, Any]) -> Any:
    op = a.get("op")
    if op not in _OPS:
        raise ValueError(f"unknown op {op!r}; expected one of {sorted(_OPS)}")
    req, opt = _OPS[op]
    keys = set(a) - {"op"}
    if keys - req - opt or req - keys:
        raise ValueError(f"op {op!r}: missing {sorted(req - keys)}, unexpected {sorted(keys - req - opt)}")
    params = dict(a.get("params") or {})
    if op == "lower":
        glob_pat = a.get("stage_glob")
        target = a.get("stages") or a.get("stage")
        if glob_pat and target:
            raise ValueError("lower: pass either 'stage_glob' or 'stage'/'stages', not both")
        if glob_pat:
            import fnmatch
            want_state = "lowered" if a["pass"] in _POST_LOWERING_PASSES else "serial"
            matched = [st.id for st in session.stages()
                       if not getattr(st, "dead", False) and st.state == want_state
                       and fnmatch.fnmatchcase(st.id, str(glob_pat))]
            if not matched:
                raise ValueError(f"lower stage_glob={glob_pat!r} matched 0 {want_state} stages")
            for sid in matched:
                session = session.lower(sid, a["pass"], at=a.get("at"), names=a.get("names"),
                                        policy=a.get("policy"), **params)
            return session
        if not target:
            raise ValueError("lower needs 'stage', 'stages', or 'stage_glob'")
        return session.lower(target, a["pass"], at=a.get("at"), names=a.get("names"),
                             policy=a.get("policy"), **params)
    if op == "fuse":
        kw = {k: a[k] for k in ("via", "name", "mode") if k in a}
        return session.fuse(a["stages"], **kw, **params)
    if op == "expand":
        return session.expand(a["stage"], via=a["via"], names=a.get("names"), policy=a.get("policy"), **params)
    if op == "reorder":
        return session.reorder(a["first"], a["second"])
    return session.prune_dead(a.get("stages"))


_PREMISE_HINTS: dict[str, str] = {
    "loop.parallelize": (
        "Requires an unmodified, independent flat serial loop with NO inner iter_args reduction "
        "and NO prior loop.unroll_hint on the same loop (put loop.unroll_hint only on inner loops, never on the loop being parallelized)."
    ),
    "loop.vectorize": (
        "Requires an already-parallelized (after loop.parallelize) 1D elementwise loop with width=4 or width=8, "
        "and `at` MUST be the numeric site [initial_serial_site + 7] (do NOT pass 'elem'). "
        "Refuses math.sqrt, math.fma, casts (index_cast/sitofp/uitofp/ext/trunc), general scf.if, and nested scf.for."
    ),
    "loop.unroll_hint": (
        "Requires a serial inner loop with no existing unroll attribute; do not apply to an already-lowered loop "
        "or to the outer loop you intend to pass to loop.parallelize."
    ),
    "index.narrow_readonly": (
        "Requires a serial readonly inner loop (no memref.store / nested scf.for / scf.if) with narrowable 64-bit index arithmetic and params={'integers': [32]}."
    ),
    "floating.ordered_max": (
        "Requires a serial max-reduction inner loop (max_pool/max_reduce) before loop.unroll_hint and loop.map_output_folds."
    ),
    "loop.map_output_folds": (
        "Requires a serial stage with two independent outer output loops enclosing a readonly inner iter_args reduction and ROW-MAJOR stores only. "
        "If refused on a strided/multi-slot store stage (e.g. softmax/norm), switch to loop.map_output_folds_tiled! "
        "Refuses carried row scans with stores inside iter_args (use loop.stage_row_scans)."
    ),
    "loop.map_output_folds_tiled": (
        "Requires a serial stage with independent outer output loops enclosing a readonly inner iter_args reduction (accepts both row-major and strided/multi-slot stores); "
        "target the OUTERMOST output loop with 3 ints integers=[groups, block, column_tiles] (+ optional strings=['static_launch'|'static_grid'|'static_block']; do not mix strings with kwargs)."
    ),
    "loop.map_output_folds_lanes": (
        "Requires a serial stage with independent outer output loops enclosing a readonly inner iter_args reduction (row-major stores only); "
        "target the OUTERMOST output loop with 4 ints integers=[row_groups, column_tiles, row_lanes, column_lanes]."
    ),
    "loop.map_rectangular": "Requires 2 independent serial loops with readonly row setup (NO inner iter_args fold); integers=[grid_x, block_x].",
    "loop.output-group": "Requires independent serial rows with affine grouped stores row*width+lane; integers=[grid_x, block_x].",
    "loop.register_product": "Requires an already-mapped 2D output loop; integers=[member_rows, member_cols, max_rows, max_cols] with product <= 64.",
    "loop.tile_serial": "Requires a serial loop with exact 2 ints integers=[width, stride] (width 2..64).",
    "loop.stage_row_scans": (
        "Requires a canonical serial FP32 carried row-scan stage (cumsum / masked_cumsum); target outer row loop ('row' or [4]) "
        "with integers=[rows_per_wg, chunks_per_tile] (1<=rows<=16, 1<=chunks<=8, rows*chunks<=64, cols%(32*chunks)==0). "
        "CRITICAL for masked_cumsum: chunks_per_tile MUST be 4 or 8 (e.g. [8, 4], [4, 8]); [8, 2] is refused!"
    ),
    "loop.warp_fold_tree": "Requires at=[], integers=[32, warps] (lanes=32 first, warps 1..32).",
    "loop.warp_row_softmax": "Requires at=[], integers=[lanes, warps] (1..32), strings=['tree'] or ['single'].",
    "loop.warp_row_layernorm": "Requires at=[], integers=[lanes, warps] (1..32), empty strings.",
    "loop.persistent_rnn": "Requires at=[], integers=[units, groups, threads] (0 < units,groups <= threads <= 1024), empty strings.",
    "cta.stable_row": "H100 (h100@v0) only — unconditionally refused on a100@v0; lower individual stages with single-stage passes instead.",
    "cta.norm": "H100 (h100@v0) only — unconditionally refused on a100@v0; lower individual stages with loop.map_output_folds_tiled / loop.map_output_folds / loop.parallelize instead.",
    "contraction.strided_leaf": "H100 (h100@v0) only — unconditionally refused on a100@v0; use contraction.ordered_fp32_* or contraction.tf32_* single-stage passes instead.",
    "attention.online_softmax": "Requires policy 'fp32-online-softmax/v1', which is unavailable in fp32/tf32 regimes; lower individual stages instead.",
    "contraction.ordered_fp32_tiles": (
        "Requires an UNMODIFIED bare strict-FP32 GEMM stage (NO prior index.narrow_readonly/loop.unroll_hint, no epilogue, no TF32 bitcast rounding), "
        "policy='exact', at=[], and a valid 7-int tuple [BM, BN, BK, WM, WN, LM, blocks]."
    ),
    "contraction.ordered_fp32_tiles_balanced": (
        "Requires an UNMODIFIED bare strict-FP32 row-major GEMM stage (NO prior hint passes), policy='exact', at=[], "
        "and a 13-int tuple [BM, BN, BK, WM, WN, LM, blocks, r1, BM2, BN2, WM2, WN2, LM2] (NOT 7 ints)."
    ),
    "contraction.ordered_fp32_tiles_epilogue": (
        "Requires an UNMODIFIED strict-FP32 GEMM stage WITH a straight-line scalar epilogue (NO prior hint passes), "
        "policy='exact', at=[], and a valid 7-int tuple."
    ),
    "contraction.ordered_fp32_conv": (
        "Requires an UNMODIFIED strict-FP32 conv stage (NO prior hint passes), policy='exact', at=[], "
        "7-int [BM,BN,BK,WM,WN,LM,blocks] (direct 2D/3D) | 5-int [MB,C,TR,NT,grid] e.g. [8,32,8,256,216] (phase gather) | "
        "3-int [TR,GROUPS,GRID] (Winograd) | 2-int [TP,grid] e.g. [128,16384] (transpose)."
    ),
    "contraction.ordered_fp32_conv_epilogue": (
        "Requires an UNMODIFIED strict-FP32 conv+epilogue stage (NO prior hint passes), policy='exact', at=[], and a 7-int tuple."
    ),
    "contraction.ordered_fp32_conv_tail": (
        "Requires an UNMODIFIED strict-FP32 conv+affine-tail stage (NO prior hint passes), policy='exact', at=[], and a 7-int tuple."
    ),
    "contraction.tf32_mma": (
        "Requires an UNMODIFIED single-TF32 conv1d / unit-stride unpadded 2D/3D / strided transposed phase conv stage "
        "(1 FMA/k-step, bitcast 4096/-8192, NO prior hint passes), policy='a100-tf32-mma/v1', at=[], integers=[grid]."
    ),
    "contraction.tf32_mma_gemm": (
        "Requires an UNMODIFIED single-TF32 bare GEMM stage (1 FMA/k-step, bitcast 4096/-8192, NO prior hint passes), "
        "policy='a100-tf32-mma/v1', at=[], integers=[grid] (optional strings=['steady-peel'|'tail-128x128'|'wide-128x256'|'staged-cs'|'small-64x64w2'])."
    ),
    "contraction.tf32_mma_gemm_epilogue": (
        "Requires an UNMODIFIED single-TF32 GEMM+epilogue stage (bitcast 4096/-8192, NO prior hint passes), "
        "policy='a100-tf32-mma/v1', at=[], integers=[grid] (or [grid, width] for GEMM+GroupNorm partials only)."
    ),
    "contraction.split_tf32_mma": (
        "Requires an UNMODIFIED 3-FMA split-TF32 precision GEMM stage (arith.subf hi/lo split, 3 FMAs/k-step, NOT single-TF32), "
        "policy='a100-tf32-mma/v1', at=[], integers=[grid]."
    ),
    "contraction.split_tf32_conv": (
        "Requires an UNMODIFIED 3-FMA split-TF32 conv stage (arith.subf hi/lo split), policy='a100-tf32-mma/v1', at=[], exact 2 ints integers=[grid, slots] (slots in {128, 256})."
    ),
    "contraction.tf32_phase_staged": "Requires an UNMODIFIED TF32-rounded strided transposed-conv phase stage (NEVER for GEMM), policy='a100-tf32-mma/v1', at=[], integers=[grid].",
    "contraction.tf32_phase_epilogue": "Requires an UNMODIFIED TF32-rounded strided transposed-conv+epilogue phase stage (NEVER for GEMM), policy='a100-tf32-mma/v1', at=[], integers=[grid].",
    "contraction.tf32_row_packed": "Requires an UNMODIFIED TF32-rounded row-run conv stage (NEVER for GEMM), policy='a100-tf32-mma/v1', at=[], integers=[grid].",
    "contraction.tf32_row_conv_epilogue": "Requires an UNMODIFIED TF32-rounded row-run conv+epilogue stage (NEVER for GEMM), policy='a100-tf32-mma/v1', at=[], integers=[grid].",
    "contraction.tf32_row_conv_interleave": "Requires an UNMODIFIED TF32-rounded row-run conv stage (NEVER for GEMM), policy='a100-tf32-mma/v1', at=[], integers=[grid].",
    "contraction.tf32_window_narrow": "Requires an UNMODIFIED TF32-rounded windowed conv stage (NEVER for GEMM), policy='a100-tf32-mma/v1', at=[], integers=[grid].",
    "contraction.tf32_window_prerounded": "Requires an UNMODIFIED TF32-rounded prerounded windowed conv stage (NEVER for GEMM), policy='a100-tf32-mma/v1', at=[], integers=[grid].",
    "contraction.tf32_window_prerounded_periodic": "Requires an UNMODIFIED TF32-rounded periodic prerounded windowed conv stage (NEVER for GEMM), policy='a100-tf32-mma/v1', at=[], integers=[grid].",
    "contraction.tf32_wgmma": "H100 (sm_90a) only — always refused on A100.",
}


def _rejection_context(session: Any, action: dict[str, Any], prior_actions: list[dict[str, Any]]) -> dict[str, Any]:
    ctx: dict[str, Any] = {}
    stage = action.get("stage")
    if isinstance(stage, str):
        try:
            for st in session.stages():
                if st.id == stage:
                    ctx["stage_state"] = st.state
                    ctx["stage_policy"] = st.policy
                    break
            ctx["current_labels"] = session.labels(stage)
        except Exception:  # noqa: BLE001
            pass
        prior_on_stage = [a.get("pass") or a.get("op") for a in prior_actions if a.get("stage") == stage]
        if prior_on_stage:
            ctx["prior_passes_on_stage"] = prior_on_stage
    p = action.get("pass")
    if isinstance(p, str) and p in _PREMISE_HINTS:
        ctx["premise_hint"] = _PREMISE_HINTS[p]
    return ctx


def apply_actions(session: Any, actions: list[dict[str, Any]]) -> Any:
    from kcert import Rejected
    for i, a in enumerate(actions):
        try:
            session = apply_action(session, a)
        except Rejected as exc:
            fb: dict[str, Any] = {
                "action_index": i, "action": a, "code": exc.code,
                "reason": exc.reason, "diagnostic": exc.diagnostic,
            }
            fb.update(_rejection_context(session, a, actions[:i]))
            raise ActionError("Rejected", fb) from exc
        except (ValueError, TypeError, KeyError) as exc:
            raise ActionError("InvalidAction", {"action_index": i, "action": a, "code": "invalid_action",
                                                "reason": f"{type(exc).__name__}: {exc}"}) from exc
        except Exception as exc:  # noqa: BLE001 - verifier internal errors are still candidate failures
            raise ActionError("InternalError", {"action_index": i, "action": a, "code": "internal_error",
                                                "reason": f"{type(exc).__name__}: {exc}"}) from exc
    return session


def stages_text(session: Any) -> str:
    out = []
    for st in session.stages():
        out.append(f"- {st.id}: state={st.state} policy={st.policy} reads={list(st.reads)} writes={list(st.writes)} "
                   f"sites(label->idx)={json.dumps(session.labels(st.id))}")
    return "\n".join(out)


def replay_verify(session: Any, mlir_path: Path, contract: dict[str, Any], target: str) -> None:
    """Session.replay the recorded recipe on the pristine inputs; it must reproduce candidate and MLIR."""
    from kcert import Session
    again = Session.replay(mlir_path, contract, session.recipe())
    if again.candidate_identity != session.candidate_identity or again.mlir() != session.mlir():
        raise ActionError("ReplayMismatch", {"code": "replay_mismatch", "reason":
                          f"replayed candidate_identity {again.candidate_identity} != {session.candidate_identity}"})


# ---------------------------------------------------------------- evaluation of one schedule
def kcert_candidate(ind: KernelIndividual, *, raw_actions_text: str, base_session: Any, mlir_path: Path,
                    contract: dict[str, Any], task: Any, regime: str, phase: str, round_idx: int,
                    code_dir: Path, eval_dir: Path, rej_dir: Path, evaluate_fn: Callable[..., Any],
                    candidate_cls: type, timeout_s: int, launch_meta: dict[str, Any] | None = None) -> None:
    """Fill ``ind.metrics`` / ``ind.score``: parse -> apply (Rejected => feedback, no GPU) -> replay -> build -> harness."""
    stem = f"round{round_idx:03d}_{phase}"
    extra: dict[str, Any] = {}
    try:
        try:
            actions = parse_actions(raw_actions_text)
        except (ValueError, RuntimeError) as exc:
            raise ActionError("InvalidAction", {"code": "unparseable_reply", "reason": str(exc)[:500]}) from exc
        ind.code = json.dumps({"actions": actions}, indent=2) + "\n"
        ind.code_path.write_text(ind.code, encoding="utf-8")
        session = apply_actions(base_session, actions)
        recipe_path = code_dir / f"{stem}_recipe.json"
        recipe_path.write_text(json.dumps(session.recipe(), indent=2, sort_keys=True), encoding="utf-8")
        (code_dir / f"{stem}_emitted.mlir").write_text(session.mlir(), encoding="utf-8")
        extra.update(recipe=str(recipe_path), session_summary=session.summary(),
                     candidate_identity=session.candidate_identity)
        ind.session, ind.recipe_path = session, recipe_path
        replay_verify(session, mlir_path, contract, TARGET)
        extra["replay_verified"] = True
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
            ind.metrics = {"runnable": True, "phase": phase, **_to_dict(res), "kcert": extra}
            ind.score = float(sp) if sp is not None else 0.0
            print(f"[{phase}] score={ind.score:.4f}")
        else:
            msg = res.error or _last_n_lines(res.log or "")
            ind.metrics = {"runnable": False, "phase": phase, "error_type":
                           "CompilationError" if not res.compiled else "AccuracyError",
                           "message": msg or "failed with no message", **_to_dict(res), "kcert": extra}
            ind.score = float("-inf")
            print(f"[{phase}] failed: {str(msg)[:200]}")
    except ActionError as exc:
        fb = json.dumps(exc.feedback, indent=2, default=str)
        (rej_dir / f"{stem}_{exc.error_type}.json").write_text(fb, encoding="utf-8")
        ind.metrics = {"runnable": False, "phase": phase, "error_type": exc.error_type, "message": fb,
                       "kcert": extra, "gpu_used": False}
        ind.score = float("-inf")
        print(f"[{phase}] {exc.error_type}: {exc.feedback.get('code')} (no GPU used)")
    except Exception as exc:  # noqa: BLE001 - build / harness crash must not kill the loop
        err_type = "BuildError" if getattr(ind, "build_dir", None) is None else type(exc).__name__
        ind.metrics = {"runnable": False, "phase": phase, "error_type": err_type,
                       "message": f"{type(exc).__name__}: {exc}\n{traceback.format_exc()[-1500:]}", "kcert": extra}
        ind.score = float("-inf")
        print(f"[{phase}] {err_type}: {exc}")
    (eval_dir / f"{stem}_eval.json").write_text(json.dumps(ind.metrics, indent=2, default=str), encoding="utf-8")


# ---------------------------------------------------------------- task -> harness launch meta
class InvalidTask(ValueError):
    """The task's pipeline cannot be evaluated against its KernelBench reference through ``kcert_build``."""


@dataclass(frozen=True)
class RefTensor:
    """One tensor the harness binds, in harness order: tensor inputs, then parameters, then buffers.

    ``name`` is the forward() argument name (inputs) or the state_dict key (parameters/buffers); ``None`` when unknown.
    """
    name: str | None
    kind: str          # "input" | "param" | "buffer"
    numel: int
    dtype: str = "float32"

    def memref_extent(self, elem: str | None) -> int | None:
        """Extent a memref of MLIR element type ``elem`` needs to alias this tensor's bytes, ``None`` if incompatible."""
        if self.dtype in ("bool", "torch.bool"):     # bool tensors are one byte per element; the export packs 4 per i32 word
            return -(-self.numel // 4) if elem in (None, "i32") else None
        return self.numel


def reference_tensors(kernelbench_py: str | Path) -> tuple[list[RefTensor], int]:
    """(tensors the harness binds, in order, with names; numel of the model output). Meta device: no allocation, no CUDA."""
    import importlib.util
    import inspect
    import torch
    kb = Path(kernelbench_py)
    kb = kb if kb.is_absolute() else REPO_ROOT / kb
    spec = importlib.util.spec_from_file_location(f"kb_meta_{abs(hash(str(kb)))}", kb)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)  # type: ignore[union-attr]
    with torch.device("meta"):
        init = mod.get_init_inputs() if hasattr(mod, "get_init_inputs") else []
        args, kwargs = ([], dict(init)) if isinstance(init, dict) else (list(init), {})
        model = mod.Model(*args, **kwargs).eval()
        inp = mod.get_inputs()
        inp = list(inp) if isinstance(inp, (list, tuple)) else [inp]
        try:
            fparams = [p for p in inspect.signature(model.forward).parameters.values()
                       if p.kind in (p.POSITIONAL_ONLY, p.POSITIONAL_OR_KEYWORD)]
            fnames = [p.name for p in fparams] if len(fparams) >= len(inp) else [None] * len(inp)
        except (TypeError, ValueError):
            fnames = [None] * len(inp)
        refs = [RefTensor(fnames[i], "input", int(x.numel()), str(x.dtype).removeprefix("torch."))
                for i, x in enumerate(inp) if isinstance(x, torch.Tensor)]
        refs += [RefTensor(n, "param", int(t.numel()), str(t.dtype).removeprefix("torch.")) for n, t in model.named_parameters()]
        refs += [RefTensor(n, "buffer", int(t.numel()), str(t.dtype).removeprefix("torch.")) for n, t in model.named_buffers()]
        with torch.no_grad():
            out = model(*inp)
    return refs, int(out.numel())


def reference_shapes(kernelbench_py: str | Path) -> tuple[list[int], int]:
    """Numel of each bound tensor (see ``reference_tensors``) and of the output; kept for callers that bind by extent only."""
    refs, out = reference_tensors(kernelbench_py)
    return [r.numel for r in refs], out


_NORM_MODULE = re.compile(r"(norm|^bn|^ln|^gn|batch|layer|group)", re.I)
_SCHEMA_STORAGE = re.compile(r"^s\d+$")


def _is_norm(key: str) -> bool:
    mod, _, _ = key.rpartition(".")
    return bool(mod) and bool(_NORM_MODULE.search(mod.rsplit(".", 1)[-1]))


def _name_hits(name: str, refs: list[RefTensor]) -> list[int]:
    """Indices of the reference tensors a memref ``name`` refers to by name; ``[]`` when the name says nothing.

    Order of rules (first non-empty wins): exact; case-insensitive; the export's role aliases (``w``/``weight`` = a
    non-normalization ``.weight``, ``gamma``/``beta`` = a normalization ``.weight``/``.bias``, ``bias``/``conv_bias``/``b0``
    = a non-normalization ``.bias``, ``extra_bias`` = the model's own top-level ``bias``); for names of 3+ characters, a
    token-subset match (``add`` -> ``add_input``)."""
    keys = [r.name for r in refs]
    for pred in (lambda k: k == name, lambda k: k.lower() == name.lower()):
        hit = [i for i, k in enumerate(keys) if k is not None and pred(k)]
        if hit:
            return hit
    low = name.lower()
    alias: Callable[[str], bool] | None = None
    if low in ("w", "weight", "kernel"):
        alias = lambda k: k.endswith(".weight") and not _is_norm(k)
    elif low in ("bias", "conv_bias", "b", "b0"):
        alias = lambda k: k.endswith(".bias") and not _is_norm(k)
    elif low == "gamma":
        alias = lambda k: k.endswith(".weight") and _is_norm(k)
    elif low == "beta":
        alias = lambda k: k.endswith(".bias") and _is_norm(k)
    elif low == "extra_bias":
        alias = lambda k: k == "bias"
    if alias is not None:
        hit = [i for i, k in enumerate(keys) if k is not None and alias(k)]
        if not hit and low in ("w", "weight", "kernel", "bias", "conv_bias", "b", "b0"):   # norm-only models (L1 35 gn.weight/bias)
            suffix = ".weight" if low in ("w", "weight", "kernel") else ".bias"
            hit = [i for i, k in enumerate(keys) if k is not None and k.endswith(suffix)]
        return hit
    if len(low) >= 3:
        toks = set(re.split(r"[_.]", low))
        return [i for i, k in enumerate(keys) if k is not None and toks <= set(re.split(r"[_.]", k.lower()))]
    return []


def _storage_index_candidates(mem: list[dict[str, Any]], refs: list[RefTensor]) -> dict[int, list[int]] | None:
    """The L3 exporter names a segment's public memrefs ``s<N>``: N < number of state tensors is the N-th state tensor
    (parameters then buffers, i.e. ``refs[n_inputs + N]``), larger N are the model inputs in increasing N. Returns
    ``{memref param: [ref index]}`` when every memref follows this scheme with matching extents, else ``None``."""
    n_in = sum(r.kind == "input" for r in refs)
    n_state = len(refs) - n_in
    out: dict[int, list[int]] = {}
    inputs = sorted((p for p in mem if int(p["name"][1:]) >= n_state), key=lambda p: int(p["name"][1:]))
    for p in mem:
        n = int(p["name"][1:])
        if n < n_state:
            out[p["param"]] = [n_in + n]
    if len(inputs) != n_in:
        return None
    for j, p in enumerate(inputs):
        out[p["param"]] = [j]
    for p in mem:
        r = refs[out[p["param"]][0]]
        if r.memref_extent(p.get("elem")) != p["extent"]:
            return None
    return out


def _bind_by_name(ins: list[dict[str, Any]], refs: list[RefTensor], overrides: dict[str, str] | None = None) -> list[int]:
    """Reference tensor index -> memref ``param``, as a list in reference order. Raises ``InvalidTask`` unless the binding
    is a unique bijection consistent with names and extents."""
    def lbl(i: int) -> str:
        r = refs[i]
        return f"{r.name or r.kind}[{r.numel}{' bool' if r.dtype == 'bool' else ''}]"

    def mlbl(p: dict[str, Any]) -> str:
        return f"{p['name']}[{p['extent']} {p.get('elem', '?')}]"

    if len(ins) != len(refs):
        # name the unmatched side by multiset of extents so the missing/extra tensors are visible
        mine = [(p["extent"], mlbl(p)) for p in ins]
        theirs = [(r.memref_extent(None), lbl(i)) for i, r in enumerate(refs)]
        unmatched_m, unmatched_r = list(mine), list(theirs)
        for item in mine:
            m = next((t for t in unmatched_r if t[0] == item[0]), None)
            if m is not None:
                unmatched_r.remove(m)
                unmatched_m.remove(item)
        raise InvalidTask(
            f"pipeline has {len(ins)} non-output memrefs but the reference binds {len(refs)} tensors (inputs + parameters + "
            f"buffers). Memrefs with no same-extent reference tensor: {[m[1] for m in unmatched_m]}; reference tensors with no "
            f"same-extent memref: {[t[1] for t in unmatched_r]}. The export does not expose the reference's tensors "
            "(missing parameter or extra workspace inputs); this needs an export change, not a binding fix")
    overrides = overrides or {}
    if not overrides and all(_SCHEMA_STORAGE.match(p["name"]) for p in ins):
        by_idx = _storage_index_candidates(ins, refs)
        if by_idx is not None:
            bound = {c[0]: p for p, c in ((p, by_idx[p["param"]]) for p in ins)}
            return [bound[i]["param"] for i in range(len(refs))]
    cands: dict[int, list[int]] = {}
    for p in ins:
        if p["name"] in overrides:
            named = [i for i, r in enumerate(refs) if r.name == overrides[p["name"]]]
            if not named:
                raise InvalidTask(f"binding override {p['name']!r} -> {overrides[p['name']]!r}: no such reference tensor "
                                  f"(have {[lbl(i) for i in range(len(refs))]})")
        else:
            named = _name_hits(p["name"], refs)
        pool = named if named else list(range(len(refs)))
        ok = [i for i in pool if refs[i].memref_extent(p.get("elem")) == p["extent"]]
        if not ok:
            raise InvalidTask(
                f"memref {mlbl(p)} has no reference tensor of that extent among its "
                f"{'name matches ' + str([lbl(i) for i in named]) if named else 'candidates (name unknown)'}; "
                f"reference tensors: {[lbl(i) for i in range(len(refs))]}")
        cands[p["param"]] = ok
    order = sorted(ins, key=lambda p: len(cands[p["param"]]))
    sols: list[dict[int, int]] = []

    def go(k: int, used: set[int], cur: dict[int, int]):
        if len(sols) > 1:
            return
        if k == len(order):
            sols.append(dict(cur))
            return
        p = order[k]
        for i in cands[p["param"]]:
            if i not in used:
                used.add(i)
                cur[p["param"]] = i
                go(k + 1, used, cur)
                used.discard(i)
                del cur[p["param"]]

    go(0, set(), {})
    if not sols:
        covered = {i for c in cands.values() for i in c}
        raise InvalidTask("no one-to-one binding of memrefs to reference tensors exists; per-memref candidates: "
                          f"{ {p['name']: [lbl(i) for i in cands[p['param']]] for p in ins} }; reference tensors no memref "
                          f"can receive: {[lbl(i) for i in range(len(refs)) if i not in covered]}")
    if len(sols) > 1:
        a, b = sols
        diff = {next(p['name'] for p in ins if p['param'] == q): (lbl(a[q]), lbl(b[q])) for q in a if a[q] != b[q]}
        raise InvalidTask(f"ambiguous binding (memref names do not decide it, extents tie): e.g. {diff}")
    inv = {i: q for q, i in sols[0].items()}
    return [inv[i] for i in range(len(refs))]


def derive_launch_meta(source_mlir: str | Path, contract_json: str | Path | dict[str, Any],
                       tensors: list[RefTensor] | list[int], output_numel: int, *,
                       ignored: list[dict[str, Any]] | None = None,
                       overrides: dict[str, str] | None = None,
                       scratch: list[str] | None = None,
                       output_name: str | None = None) -> dict[str, Any]:
    """``candidate.meta`` for ``Candidate(kind="kcert_build")`` from the public ``@pipeline`` signature and contract.

    * the output is the single memref the contract gives ``role: output`` (else: writable and not readable), wherever
      it sits in the signature; its extent must be the reference output's numel;
    * the other memrefs are bound to the reference tensors (``tensors``: inputs, parameters, buffers, harness order) by
      name (see ``_name_hits``; L3 ``s<N>`` storage ids by index), then by unique extent where a name says nothing. The
      binding must be a unique bijection; a bool reference tensor binds to an ``i32`` memref packing 4 elements per word;
    * every index parameter is a contract scalar and is bound to its ``upper`` bound (the capacity/active-count convention).
    ``ignored`` (task.ignored_reference_tensors: ``{"name", "reason"}``) lists reference tensors the pipeline intentionally
    does not take; only those are skipped (no "unused tensor" heuristic) and their ``buffers`` entry is ``None``.
    ``overrides`` (task.binding_overrides) pins ``{memref name: reference tensor name}`` ahead of the name heuristics.
    ``buffers`` in the result is, per reference tensor in harness order, the memref ``param`` that receives it
    (``None`` for an ignored tensor; the harness must tolerate that).
    Raises ``InvalidTask`` on anything else (missing or extra tensors, ambiguity, a non-full-shape pipeline).
    """
    from kcert.contract import normalize_program_contract
    from kcert.program import parse_program_mlir
    mlir_path = Path(source_mlir)
    mlir_path = mlir_path if mlir_path.is_absolute() else REPO_ROOT / mlir_path
    ir, _ = parse_program_mlir(mlir_path.read_text(encoding="utf-8"))
    params = ir["public_params"]
    if not isinstance(contract_json, dict):
        cp = Path(contract_json)
        contract_json = json.loads((cp if cp.is_absolute() else REPO_ROOT / cp).read_text(encoding="utf-8"))
    contract = normalize_program_contract(contract_json, params)
    flags = {int(b["argument"]): b for b in contract["buffers"]}
    mem = [p for p in params if p["kind"] == "memref"]
    if output_name:
        outs = [p for p in mem if p["name"] == output_name]
        if len(outs) != 1:
            raise InvalidTask(f"output_memref {output_name!r} did not match exactly one memref among {[p['name'] for p in mem]}")
    else:
        roles = [p for p in mem if flags[p["param"]].get("role") == "output"]
        outs = roles or [p for p in mem if flags[p["param"]].get("writable") and not flags[p["param"]].get("readable")]
    if not outs:
        st = [p["name"] for p in mem if flags[p["param"]].get("role") == "state"]
        raise InvalidTask(f"no memref has contract role 'output' (nor writable-and-not-readable); public state memrefs "
                          f"{st} are read-write, so the final output and any intermediates cannot be told apart and the "
                          "harness cannot allocate the workspaces among them; this needs an export change (internal allocs plus "
                          "an output role) or harness scratch support")
    if len(outs) != 1:
        raise InvalidTask(f"expected exactly one output memref (contract role 'output'); got {[p['name'] for p in outs]} "
                          f"among {[p['name'] for p in mem]}")
    out = outs[0]
    refs = [r if isinstance(r, RefTensor) else RefTensor(None, "input", int(r)) for r in tensors]
    if out["extent"] != output_numel:
        raise InvalidTask(f"output memref {out['name']}[{out['extent']}] differs from the reference output numel {output_numel}; "
                          "the pipeline is not full-shape")
    scratch_set = set(scratch or [])
    scratch_params = [p for p in mem if p is not out and p["name"] in scratch_set]
    if len(scratch_params) != len(scratch_set):
        missing = sorted(scratch_set - {p["name"] for p in scratch_params})
        raise InvalidTask(f"scratch_memrefs {missing} not found among non-output memrefs {[p['name'] for p in mem if p is not out]}")
    ins = [p for p in mem if p is not out and p["name"] not in scratch_set]
    skip: set[int] = set()
    for ig in ignored or []:
        hit = [i for i, r in enumerate(refs) if r.name == ig["name"]]
        if len(hit) != 1:
            raise InvalidTask(f"ignored_reference_tensors entry {ig['name']!r} does not name exactly one reference tensor "
                              f"(have {[r.name for r in refs]})")
        if not ig.get("reason"):
            raise InvalidTask(f"ignored_reference_tensors entry {ig['name']!r} has no reason")
        skip.add(hit[0])
    active = [i for i in range(len(refs)) if i not in skip]
    bound = _bind_by_name(ins, [refs[i] for i in active], overrides)
    buffers: list[int | None] = [None] * len(refs)
    for i, q in zip(active, bound):
        buffers[i] = q
    scalars = {int(sc["argument"]): int(sc["upper"]) for sc in contract["scalars"]}
    idx = {p["param"] for p in params if p["kind"] == "index"}
    if set(scalars) != idx:
        raise InvalidTask(f"index params {sorted(idx)} and contract scalars {sorted(scalars)} differ")
    meta: dict[str, Any] = {"buffers": buffers, "output": out["param"], "scalars": scalars}
    if scratch_params:
        meta["scratch"] = {p["param"]: {"extent": int(p["extent"]), "elem": p.get("elem", "f32")} for p in scratch_params}
    return meta


def _task_pipeline(task: Any, regime: str = "fp32") -> tuple[str | None, str | None]:
    if hasattr(task, "source_for"):
        return task.source_for(regime)
    if hasattr(task, "pipeline_for"):
        return task.pipeline_for(regime)
    mlir = getattr(task, "source_mlir", None) or getattr(task, "pipeline_mlir", None)
    contract = getattr(task, "contract_json", None) or getattr(task, "pipeline_contract", None)
    return mlir, contract


def task_launch_meta(task: Any, regime: str = "fp32") -> dict[str, Any]:
    mlir, contract = _task_pipeline(task, regime)
    if not mlir or not contract:
        raise InvalidTask(f"{task.task_id}: no KCert source.mlir / contract.json configured")
    model_py = getattr(task, "model_py", None) or getattr(task, "kernelbench_py", None)
    refs, out_numel = reference_tensors(model_py)
    return derive_launch_meta(mlir, contract, refs, out_numel,
                              ignored=list(getattr(task, "ignored_reference_tensors", []) or []),
                              overrides=dict(getattr(task, "binding_overrides", {}) or {}),
                              scratch=list(getattr(task, "scratch_memrefs", []) or []),
                              output_name=getattr(task, "output_memref", None))


# ---------------------------------------------------------------- the loop
def _make_session(task: Any, regime: str):
    from kcert import Session
    mlir_s, contract_s = _task_pipeline(task, regime)
    mlir = Path(mlir_s)
    contract_path = Path(contract_s)
    mlir = mlir if mlir.is_absolute() else REPO_ROOT / mlir
    contract_path = contract_path if contract_path.is_absolute() else REPO_ROOT / contract_path
    contract = json.loads(contract_path.read_text(encoding="utf-8"))
    pol = tuple((task.policies or {}).get(regime) or ("exact",))
    return Session(mlir, contract, target=TARGET, allowed_policies=pol), mlir, contract, pol


def _measured(ind: KernelIndividual | None) -> str:
    m = (ind.metrics or {}) if ind else {}
    return (f"latency_ms={m.get('latency_ms')} speedup_vs_eager={m.get('speedup_eager')} "
            f"speedup_vs_compile={m.get('speedup_compile')}")


def run_task(task: Any, *, regime: str, client: BedrockClient, out_dir: Path, rounds: int = 10,
             gpu: str = "A100", profiler_backend: str = "none", profile_target: str = "current",
             evaluate_fn: Callable[..., Any] | None = None, candidate_cls: type | None = None,
             profile_fn: Callable[..., str] | None = None, final_hidden: bool = True,
             timeout_s: int = 120, launch_meta_override: dict[str, Any] | None = None) -> dict[str, Any]:
    if evaluate_fn is None or candidate_cls is None:
        evaluate_fn, candidate_cls = _default_harness()
    if profile_fn is None:
        profile_fn = _default_profile()
    mlir_s, contract_s = _task_pipeline(task, regime)
    if not mlir_s or not contract_s:
        raise ValueError(f"task {task.task_id} has no A100 KCert pipeline for regime {regime!r}")

    launch_meta = launch_meta_override if launch_meta_override is not None else task_launch_meta(task, regime)  # InvalidTask fails early
    base, mlir_path, contract, policies = _make_session(task, regime)
    pipeline_text = mlir_path.read_text(encoding="utf-8")
    stages = stages_text(base)
    code_dir, eval_dir = out_dir / "code", out_dir / "evaluation"
    io_dir, prof_dir, rej_dir = eval_dir / "llm_io", out_dir / "profiling", eval_dir / "rejections"
    for d in (code_dir, eval_dir, io_dir, prof_dir, rej_dir):
        d.mkdir(parents=True, exist_ok=True)

    coder_sys = P.coder_system(regime, policies)
    client.transcript_dir = out_dir / "transcripts"
    ledger = client.ledger
    tid = task.task_id

    def call_llm(prompt: str, sys_prompt: str | None, call_type: str, round_idx: int) -> str:
        return client.chat(coder_sys if sys_prompt is None else sys_prompt, prompt,
                           call_type=call_type, round_idx=round_idx, task_id=tid)

    current: KernelIndividual | None = None
    best: KernelIndividual | None = None
    best_score, best_round = float("-inf"), None
    history: list[dict[str, Any]] = []
    stopped, nid, t_start = "completed", 0, time.monotonic()

    try:
        for round_idx in range(rounds):
            if ledger is not None and ledger.over_budget(tid):
                raise BudgetExceeded("budget reached before round start")
            print(f"[{tid}] Round {round_idx}")
            if round_idx == 0:
                phase, call_type = "seed", "seed"
                prompt = P.build_seed_prompt(pipeline_mlir=pipeline_text, stages=stages)
                (io_dir / f"round{round_idx:03d}_seed_prompt.txt").write_text(prompt, encoding="utf-8")
            else:
                runnable = bool((current.metrics or {}).get("runnable", False)) if current else False
                if not runnable:
                    phase, call_type = "repair", "repair"
                    error_log = _last_n_lines((current.metrics or {}).get("message", "")) if current else ""
                    jp = P.build_judge_repair_prompt(schedule=current.code, error_log=error_log, stages=stages,
                                                     pipeline_mlir=pipeline_text)
                    (io_dir / f"round{round_idx:03d}_problem_identify_prompt.txt").write_text(jp, encoding="utf-8")
                    raw = call_llm(jp, P.judge_repair_system(regime), "problem_identify", round_idx)
                    (io_dir / f"{round_idx}_raw_problem_identify_reply.txt").write_text(raw, encoding="utf-8")
                    try:
                        problem = extract_json(raw)
                    except ValueError:
                        problem = None
                    prompt = P.build_repair_prompt(pipeline_mlir=pipeline_text, stages=stages,
                                                   schedule=current.code, error_log=error_log, problem=problem)
                    (io_dir / f"round{round_idx:03d}_repair_prompt.txt").write_text(prompt, encoding="utf-8")
                else:
                    phase, call_type = "opt", "optimization"
                    target = best if (profile_target == "best" and best is not None) else current
                    block = _profile_block(profile_fn, task, candidate_cls, target, regime, profiler_backend, round_idx, launch_meta)
                    (prof_dir / f"round{round_idx:03d}_profile.txt").write_text(block, encoding="utf-8")
                    summ = json.dumps(target.session.summary(), indent=2) if getattr(target, "session", None) else "{}"
                    jp = P.build_judge_opt_prompt(pipeline_mlir=pipeline_text, schedule=target.code, summary=summ,
                                                  profile=block, measured=_measured(target))
                    (io_dir / f"round{round_idx:03d}_judge_optimization_prompt.txt").write_text(jp, encoding="utf-8")
                    raw = call_llm(jp, P.judge_opt_system(regime), "judge_optimization", round_idx)
                    (io_dir / f"{round_idx}_optimization_strategy_reply.txt").write_text(raw, encoding="utf-8")
                    try:
                        strategy: Any = extract_json(raw)
                    except ValueError:
                        strategy = raw
                    prompt = P.build_optimization_prompt(pipeline_mlir=pipeline_text, stages=stages,
                                                         schedule=target.code, strategy=strategy)
                    (io_dir / f"round{round_idx:03d}_opt_prompt.txt").write_text(prompt, encoding="utf-8")

            raw_reply = call_llm(prompt, None, call_type, round_idx)
            (io_dir / f"{round_idx}_raw_reply.txt").write_text(raw_reply, encoding="utf-8")
            ind = KernelIndividual(raw_reply, nid)
            ind.code_path = code_dir / f"round{round_idx:03d}_{call_type}_schedule_{nid:04d}.json"
            ind.code_path.write_text(raw_reply, encoding="utf-8")
            nid += 1
            kcert_candidate(ind, raw_actions_text=raw_reply, base_session=base, mlir_path=mlir_path,
                            contract=contract, task=task, regime=regime, phase=phase, round_idx=round_idx,
                            code_dir=code_dir, eval_dir=eval_dir, rej_dir=rej_dir, evaluate_fn=evaluate_fn,
                            candidate_cls=candidate_cls, timeout_s=timeout_s, launch_meta=launch_meta)
            current = ind
            runnable = bool((ind.metrics or {}).get("runnable", False))
            history.append({"round": round_idx, "phase": phase, "runnable": runnable,
                            "score": ind.score if runnable else None, "code_path": str(ind.code_path),
                            "error": None if runnable else (ind.metrics or {}).get("message", "")[:500]})
            if runnable and ind.score is not None and ind.score > best_score:
                best, best_score, best_round = ind, ind.score, round_idx
                shutil.copyfile(ind.recipe_path, out_dir / "best_recipe.json")
    except BudgetExceeded as exc:
        stopped = f"budget: {exc}"
        print(f"[{tid}] circuit breaker: {exc}")

    final = None
    if best is not None and final_hidden:
        try:
            cand = candidate_cls(kind="kcert_build", path=str(best.build_dir), meta={**launch_meta, "final": True})
            final = _to_dict(evaluate_fn(task, cand, regime, hidden=True, timeout_s=timeout_s))
        except Exception as exc:  # noqa: BLE001
            final = {"error": f"final hidden evaluation raised: {exc}"}

    summary = {  # keys identical to arm_cuda.run_task; "best_kernel" is best_recipe.json here
        "task_id": tid, "regime": regime, "model": client.model, "region": client.region,
        "rounds_requested": rounds, "rounds_run": len(history), "stopped_reason": stopped,
        "profiler": profiler_backend, "profile_target": profile_target,
        "best_round": best_round, "best_score": best_score if best is not None else None,
        "best_runnable": best is not None,
        "best_kernel": str(out_dir / "best_recipe.json") if best is not None else None,
        "final_hidden_eval": final,
        "cost": ledger.summary(tid) if ledger is not None else None,
        "wall_s": round(time.monotonic() - t_start, 2), "history": history,
    }
    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2, default=str), encoding="utf-8")
    return summary


def _profile_block(profile_fn, task, candidate_cls, ind, regime, backend, round_idx, launch_meta=None) -> str:
    launch_meta = launch_meta or {}
    if ind is None or getattr(ind, "build_dir", None) is None:
        return "(no profile available)"
    cand = candidate_cls(kind="kcert_build", path=str(ind.build_dir), meta={**launch_meta, "round": round_idx})
    try:
        out = profile_fn(task, cand, regime, backend)
    except Exception as exc:  # noqa: BLE001
        return f"(profiling failed: {type(exc).__name__}: {exc})"
    return out if out else "(profiling disabled)" if backend == "none" else "(empty profile)"


# ---------------------------------------------------------------- CLI (same flags as arm_cuda; --gpu kept for parity)
def _build_arg_parser() -> argparse.ArgumentParser:
    p = A._build_arg_parser()
    p.description = "Arm B: KCert pass-schedule loop on Bedrock + shared harness"
    p.set_defaults(out_dir=DEFAULT_OUT_ROOT)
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
        ledger = Ledger(tdir / "usage.jsonl", task_id=tid, arm="kcert", regime=args.regime,
                        price_table_path=args.price_table, budget_usd=args.budget_usd,
                        budget_tokens=args.budget_tokens)
        client = BedrockClient(args.model, args.region, ledger=ledger, max_tokens=args.max_tokens,
                               temperature=args.temperature, top_p=args.top_p)
        s = run_task(task, regime=args.regime, client=client, out_dir=tdir, rounds=args.rounds, gpu=args.gpu,
                     profiler_backend=args.profiler, profile_target=args.profile_target,
                     final_hidden=not args.no_final_hidden, timeout_s=args.timeout_s)
        print(json.dumps({k: s[k] for k in ("task_id", "best_score", "best_runnable", "rounds_run",
                                            "stopped_reason", "cost")}, default=str))
        rc |= 0 if s["best_runnable"] else 1
    return rc


if __name__ == "__main__":
    sys.exit(main())
