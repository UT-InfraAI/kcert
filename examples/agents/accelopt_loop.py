"""AccelOpt (MLSys 2026) beam-search + optimization-memory loop for raw CUDA and KCert arms.

Faithful port of `zhang677/AccelOpt`'s 4-role loop (Planner, Executor, Fixer, Summarizer)
running directly on `examples.agents` LLM providers (with prompt caching + USD ledger) and the
shared evaluation/profiling harness (`harness.py`, `profiler.py`):

  * Beam search (`--beam K`, default 2): retains the top-K fastest valid candidates in a
    persistent archive, so the best kernel/schedule is NEVER lost on a regressing round.
  * Optimization Memory (`--memory-size M`, default 10): Summarizer distills slow -> fast
    pairs (and failed/regressed contrasts) into structured insights injected into the Planner.
  * Planner (`--breadth B`, default 2): proposes B distinct optimization plans per beam
    candidate using its code/schedule, hardware profile, and Optimization Memory.
  * Executor + Fixer (`--max-fix F`, default 1): implements each plan, skips exact duplicates,
    and allows up to F bounded Fixer repairs on compile/accuracy/Rejected failures.

Outputs the exact same `summary.json` and `usage.jsonl` schema as `arm_cuda.py` / `arm_kcert.py`
so `run_eval.py` and `report.py` work identically.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable

try:
    from . import arm_cuda as AC
    from . import arm_kcert as AK
    from .bedrock_client import BedrockClient, BudgetExceeded
    from .ledger import DEFAULT_BUDGET_USD, Ledger
    from .prompts_cuda.generate_custom_cuda import build_seed_prompt as cuda_seed_prompt
    from .prompts_cuda.generate_custom_cuda import default_system_prompt as cuda_sys_prompt
    from .prompts_cuda.regime import regime_instruction as cuda_regime_instruction
    from .prompts_kcert import prompts as KP
except ImportError:  # pragma: no cover
    import arm_cuda as AC  # type: ignore
    import arm_kcert as AK  # type: ignore
    from bedrock_client import BedrockClient, BudgetExceeded  # type: ignore
    from ledger import DEFAULT_BUDGET_USD, Ledger  # type: ignore
    from prompts_cuda.generate_custom_cuda import build_seed_prompt as cuda_seed_prompt  # type: ignore
    from prompts_cuda.generate_custom_cuda import default_system_prompt as cuda_sys_prompt  # type: ignore
    from prompts_cuda.regime import regime_instruction as cuda_regime_instruction  # type: ignore
    from prompts_kcert import prompts as KP  # type: ignore

REPO_ROOT = AC.REPO_ROOT
DEFAULT_OUT_ROOT = Path(os.environ.get("KCERT_EVAL_OUT", REPO_ROOT / "outputs" / "agents"))

# ---------------------------------------------------------------- AccelOpt role prompts
_PLANNER_SYS_CUDA = """\
You are an AccelOpt CUDA Performance Planner for NVIDIA A100 GPUs.
Given a working CUDA candidate, its PyTorch reference, its hardware profile, and curated
Optimization Memory from earlier slow->fast pairs, propose exactly $breadth DISTINCT,
high-impact optimization plans. Avoid repeating strategies that already failed or regressed.

Output ONE ```json block (STRICT RFC-8259 JSON only — NO // or /* */ comments, NO trailing commas):
```json
{"plans": [
  {"bottleneck": "<max 25 words>", "strategy": "<max 30 words>", "plan": "<concrete code-level edit, max 60 words>"}
]}
```"""

_PLANNER_SYS_KCERT = """\
You are an AccelOpt KCert Pass-Schedule Planner for NVIDIA A100 GPUs.
Given a verified KCert pass schedule, the unoptimized pipeline MLIR, `session.summary()`,
its hardware profile, and curated Optimization Memory from earlier slow->fast pairs,
propose exactly $breadth DISTINCT, high-impact schedule modifications using ONLY valid
passes from the KCert Pass Reference Guide & Catalog below. Avoid repeating rejected or
regressed moves.

Output ONE ```json block (STRICT RFC-8259 JSON only — NO // or /* */ comments, NO trailing commas):
```json
{"plans": [
  {"bottleneck": "<max 25 words>", "strategy": "<max 30 words>", "plan": "<exact pass/stage/site/params change, max 60 words>"}
]}
```"""

_PLANNER_SYS_KCERT_PY = """\
You are an AccelOpt KCert Python-Schedule Planner for NVIDIA A100 GPUs.
Given a working Python `schedule(session)` function, the PyTorch reference, the compact
KCert Stage Digest, the Hardware Profile, and curated Optimization Memory from earlier
slow->fast pairs, propose exactly $breadth DISTINCT, high-impact edits to `schedule(session)`
using ONLY valid passes and Session methods from the KCert Pass Reference Guide & Catalog below.

Planning rules:
1. **Attack the #1 bottleneck in the Hardware Profile first!** Do NOT waste plans tweaking kernels that take <5% of GPU time when a conv/GEMM/reduction takes >20% or hundreds of tiny kernels cause launch overhead.
2. **Respect Stage Digest `form=` labels:**
   - `form=fp32-contraction-or-fold` is exact FP32 — use `contraction.ordered_fp32_*` (including small tiles like `[16, 64, 8, 16, 64, 2, 1]`), OR in `tf32` when `tf32-rna/v1` is allowed and the GEMM shape is large enough (`M>=64, N>=64`), you can opt into TF32 via `session.expand(sid, via="round_tf32_rna")` (returns a new stage id!) followed by `contraction.tf32_mma_gemm`.
   - `form=single-tf32-contraction` -> try specialized TF32 conv passes (`tf32_window_prerounded`, `tf32_row_conv_interleave`, `tf32_row_packed`, `tf32_phase_staged`) or `tf32_mma_gemm` (with `strings=["steady-peel"|"wide-128x256"|"small-64x64w2"]`) and tune `grid` (`108`, `216`, `432`, `864`).
   - `form=3fma-split-tf32-contraction` -> `contraction.split_tf32_conv` (`integers=[grid, 128|256]`) or `contraction.split_tf32_mma`.
3. **Use Python Session API syntax** (`session.lower(sid, pass_name, at=..., **kwargs)` with direct kwargs — NEVER `params={...}`; `session.fuse([a, b], via="same_index"|"horizontal")` BEFORE lowering adjacent compatible elementwise stages).
4. Avoid repeating strategies that already failed or regressed.

Output ONE ```json block (STRICT RFC-8259 JSON only — NO // or /* */ comments, NO trailing commas):
```json
{"plans": [
  {"bottleneck": "<max 25 words>", "strategy": "<max 30 words>", "plan": "<exact Python schedule(session) edit with pass/kwargs/fuse, max 60 words>"}
]}
```"""

_SUMMARIZER_SYS = """\
You are an AccelOpt Optimization Memory Summarizer.
Given one or more parent->child optimization transitions (either speedups or failures/regressions),
distill concise, reusable optimization insights (1-3 entries max) that will help the Planner
make better decisions on future iterations of this kernel.

Output ONE ```json block (STRICT RFC-8259 JSON only — NO // or /* */ comments, NO trailing commas):
```json
{"insights": [
  {"kind": "speedup" | "pitfall", "pattern": "<short change>", "effect": "<observed speedup or failure>", "lesson": "<actionable rule, max 30 words>"}
]}
```"""


def _format_memory(memory: list[dict[str, Any]]) -> str:
    if not memory:
        return "(empty — no curated insights yet)"
    lines = []
    for i, m in enumerate(memory, 1):
        lines.append(f"{i}. [{m.get('kind', 'note')}] {m.get('pattern', '')} -> {m.get('effect', '')}. Lesson: {m.get('lesson', '')}")
    return "\n".join(lines)


def _extract_plans(raw: str, breadth: int) -> list[dict[str, Any]]:
    try:
        obj = AC.extract_json(raw)
        plans = obj.get("plans") if isinstance(obj, dict) else obj
        if isinstance(plans, list) and plans:
            out = [p if isinstance(p, dict) else {"plan": str(p)} for p in plans[:breadth]]
            return out
    except ValueError:
        pass
    return [{"bottleneck": "unparsed", "strategy": "general", "plan": raw.strip()[:800]}]


def _extract_insights(raw: str) -> list[dict[str, Any]]:
    try:
        obj = AC.extract_json(raw)
        items = obj.get("insights") if isinstance(obj, dict) else obj
        if isinstance(items, list):
            return [x for x in items if isinstance(x, dict)]
    except ValueError:
        pass
    return []


def _code_digest(text: str) -> str:
    return hashlib.sha256(text.strip().encode("utf-8")).hexdigest()[:16]


@dataclass
class _Node:
    nid: int
    iter_idx: int
    phase: str
    code: str
    digest: str
    ind: Any
    runnable: bool = False
    score: float = float("-inf")
    parent_nid: int | None = None
    plan_summary: str = ""
    error: str = ""
    profile_text: str | None = None
    extra: dict[str, Any] = field(default_factory=dict)


# ---------------------------------------------------------------- Arm adapters
_NO_DELEGATION_RULE = (
    "\n\nSTRICT NO-DELEGATION RULE: You MUST write custom CUDA C++ kernels for ALL compute operations "
    "(matmul, conv, norm, softmax, rnn, elementwise, reductions). Do NOT delegate compute to PyTorch "
    "(`F.conv*`, `F.linear`, `torch.matmul`, `torch.bmm`, `nn.Conv*`, `nn.Linear`, `nn.GRU`, `nn.LayerNorm`, etc.) "
    "or external libraries (cuBLAS, cuDNN, CUTLASS, thrust, cub). Any candidate with library delegation "
    "will be rejected immediately."
)


class _CudaAdapter:
    arm = "cuda"

    def __init__(self, task: Any, regime: str, gpu: str, out_dir: Path,
                 evaluate_fn: Callable, candidate_cls: type, profile_fn: Callable,
                 profiler_backend: str, timeout_s: int, ban_delegation: bool = False):
        self.task, self.regime, self.gpu = task, regime, gpu
        self.out_dir = out_dir
        self.evaluate_fn, self.candidate_cls, self.profile_fn = evaluate_fn, candidate_cls, profile_fn
        self.profiler_backend, self.timeout_s = profiler_backend, timeout_s
        self.ban_delegation = ban_delegation
        ref = Path(getattr(task, "model_py", None) or task.kernelbench_py)
        self.arch_path = ref if ref.is_absolute() else REPO_ROOT / ref
        self.ref_source = self.arch_path.read_text(encoding="utf-8")
        self.regime_txt = cuda_regime_instruction(regime) + (_NO_DELEGATION_RULE if ban_delegation else "")
        self.coder_sys = cuda_sys_prompt + self.regime_txt
        self.code_dir = out_dir / "code"
        self.eval_dir = out_dir / "evaluation"
        self.prof_dir = out_dir / "profiling"
        for d in (self.code_dir, self.eval_dir, self.prof_dir):
            d.mkdir(parents=True, exist_ok=True)

    def planner_system(self, breadth: int) -> str:
        return _PLANNER_SYS_CUDA.replace("$breadth", str(breadth)) + self.regime_txt

    def seed_prompt(self, seed_idx: int) -> str:
        base = cuda_seed_prompt(arch_path=self.arch_path, gpu_name=self.gpu)
        if seed_idx > 0:
            base += "\n\nProvide an alternative, structurally distinct CUDA implementation strategy from a standard naive baseline."
        return base

    def planner_prompt(self, node: _Node, profile: str, memory: list[dict[str, Any]], breadth: int) -> str:
        return (
            f"# PyTorch Reference\n```python\n{self.ref_source}\n```\n\n"
            f"# Current CUDA Candidate (speedup_vs_eager={node.score:.4f}x)\n```python\n{node.code}\n```\n\n"
            f"# Hardware Profile\n{profile}\n\n"
            f"# Optimization Memory\n{_format_memory(memory)}\n\n"
            f"Propose {breadth} distinct optimization plans in the required JSON format."
        )

    def executor_prompt(self, parent: _Node, plan: dict[str, Any]) -> str:
        return (
            f"# PyTorch Reference\n```python\n{self.ref_source}\n```\n\n"
            f"# Parent CUDA Candidate (speedup_vs_eager={parent.score:.4f}x)\n```python\n{parent.code}\n```\n\n"
            f"# Optimization Plan to Implement\n```json\n{json.dumps(plan, indent=2)}\n```\n\n"
            "Apply this optimization plan and output the complete updated Python file containing `class ModelNew` "
            "inside a single ```python code block."
        )

    def fixer_prompt(self, failed: _Node) -> str:
        return (
            f"# PyTorch Reference\n```python\n{self.ref_source}\n```\n\n"
            f"# Failed CUDA Candidate\n```python\n{failed.code}\n```\n\n"
            f"# Error Log\n```\n{AC._last_n_lines(failed.error, 120)}\n```\n\n"
            "Fix the compile/runtime/correctness error above while preserving the intended optimization. "
            "Output the complete fixed Python file containing `class ModelNew` inside a single ```python code block."
        )

    def parse_reply(self, raw: str) -> tuple[str, str | None]:
        try:
            return AC.extract_code_block(raw), None
        except RuntimeError as exc:
            return (raw if raw.strip() else "# empty reply\n"), str(exc)

    def evaluate_candidate(self, nid: int, iter_idx: int, phase: str, code: str, parse_err: str | None) -> _Node:
        ind = AC.KernelIndividual(code, nid)
        ind.code_path = self.code_dir / f"iter{iter_idx:02d}_{phase}_cand{nid:04d}.py"
        ind.code_path.write_text(code, encoding="utf-8")
        if parse_err:
            ind.metrics = {"runnable": False, "phase": phase, "error_type": "NoCodeBlock", "message": parse_err}
            ind.score = float("-inf")
        elif self.ban_delegation:
            from . import hacks as _hacks
            hits = _hacks.scan_fallback_source(code)
            if hits:
                msg = (
                    "DelegationError: Library delegation (torch_fallback) is disallowed under --ban-delegation. "
                    f"Detected forbidden PyTorch/library compute calls: {', '.join(hits[:12])}. "
                    "Replace them with custom CUDA C++ kernels."
                )
                ind.metrics = {"runnable": False, "phase": phase, "error_type": "DelegationError",
                               "message": msg, "gpu_used": False}
                ind.score = float("-inf")
                print(f"[i{iter_idx}_{phase}_{nid}] DelegationError: {', '.join(hits[:5])} (no GPU used)", flush=True)
            else:
                AC.bench_and_score(
                    ind, task=self.task, regime=self.regime, phase=f"i{iter_idx}_{phase}_{nid}",
                    round_idx=iter_idx, evaluate_fn=self.evaluate_fn, candidate_cls=self.candidate_cls,
                    eval_dir=self.eval_dir, timeout_s=self.timeout_s,
                )
        else:
            AC.bench_and_score(
                ind, task=self.task, regime=self.regime, phase=f"i{iter_idx}_{phase}_{nid}",
                round_idx=iter_idx, evaluate_fn=self.evaluate_fn, candidate_cls=self.candidate_cls,
                eval_dir=self.eval_dir, timeout_s=self.timeout_s,
            )
        runnable = bool((ind.metrics or {}).get("runnable", False))
        return _Node(
            nid=nid, iter_idx=iter_idx, phase=phase, code=code, digest=_code_digest(code), ind=ind,
            runnable=runnable, score=float(ind.score) if runnable else float("-inf"),
            error="" if runnable else str((ind.metrics or {}).get("message", "")),
        )

    def profile_node(self, node: _Node) -> str:
        if node.profile_text is not None:
            return node.profile_text
        block = AC._profile_block(
            self.profile_fn, self.task, self.candidate_cls, node.ind,
            self.regime, self.profiler_backend, node.iter_idx,
        )
        (self.prof_dir / f"cand{node.nid:04d}_profile.txt").write_text(block, encoding="utf-8")
        node.profile_text = block
        return block

    def save_best(self, node: _Node) -> str:
        dst = self.out_dir / "best_kernel.py"
        dst.write_text(node.code, encoding="utf-8")
        return str(dst)

    def final_hidden_eval(self, node: _Node) -> dict[str, Any]:
        cand = self.candidate_cls(kind="cuda_src", path=str(node.ind.code_path), meta={"final": True})
        return AC._to_dict(self.evaluate_fn(self.task, cand, self.regime, hidden=True, timeout_s=max(self.timeout_s, 240)))


def _compact_mlir_for_prompt(mlir: str, max_chars: int = 160_000) -> str:
    """Keep full MLIR when it fits; otherwise keep @pipeline + per-stage headers/loop/FMA cues."""
    if len(mlir) <= max_chars:
        return mlir
    lines = mlir.splitlines()
    out: list[str] = []
    i = 0
    in_pipeline = False
    stage_lines = 0
    elided = 0
    while i < len(lines):
        ln = lines[i]
        if "func.func @pipeline" in ln:
            in_pipeline = True
            stage_lines = 0
            out.append(ln)
        elif "func.func " in ln:
            in_pipeline = False
            if elided:
                out.append(f"    // ... ({elided} lines elided) ...")
                elided = 0
            stage_lines = 1
            out.append(ln)
        elif in_pipeline:
            out.append(ln)
            if ln.strip() == "}":
                in_pipeline = False
        else:
            stage_lines += 1
            # Keep first 24 lines of each stage + any scf.for / bitcast / fma / subf / store / return / closing brace
            if stage_lines <= 24 or any(k in ln for k in ("scf.for", "kcert.id", "math.fma", "arith.subf", "memref.store", "return")) or ln.strip() == "}":
                if elided:
                    out.append(f"    // ... ({elided} lines elided) ...")
                    elided = 0
                out.append(ln)
            else:
                elided += 1
        i += 1
    res = "\n".join(out)
    if len(res) > max_chars:
        res = res[:max_chars] + "\n// ... (truncated to fit model context window) ...\n"
    return res


class _KcertAdapter:
    arm = "kcert"

    def __init__(self, task: Any, regime: str, out_dir: Path,
                 evaluate_fn: Callable, candidate_cls: type, profile_fn: Callable,
                 profiler_backend: str, timeout_s: int, launch_meta_override: dict[str, Any] | None = None):
        self.task, self.regime, self.out_dir = task, regime, out_dir
        self.evaluate_fn, self.candidate_cls, self.profile_fn = evaluate_fn, candidate_cls, profile_fn
        self.profiler_backend, self.timeout_s = profiler_backend, timeout_s
        self.launch_meta = (launch_meta_override if launch_meta_override is not None
                            else AK.task_launch_meta(task, regime))
        self.base, self.mlir_path, self.contract, self.policies = AK._make_session(task, regime)
        self.pipeline_text = _compact_mlir_for_prompt(self.mlir_path.read_text(encoding="utf-8"))
        self.stages = AK.stages_text(self.base)
        self.coder_sys = KP.coder_system(regime, self.policies)
        self.code_dir = out_dir / "code"
        self.eval_dir = out_dir / "evaluation"
        self.prof_dir = out_dir / "profiling"
        self.rej_dir = self.eval_dir / "rejections"
        for d in (self.code_dir, self.eval_dir, self.prof_dir, self.rej_dir):
            d.mkdir(parents=True, exist_ok=True)

    def planner_system(self, breadth: int) -> str:
        return (_PLANNER_SYS_KCERT.replace("$breadth", str(breadth))
                + "\n\n" + KP.REGIME[self.regime]
                + f"\nAllowed policies: {list(self.policies)}.\n\n"
                + KP._reference(self.regime, self.policies, target=AK.TARGET))

    def seed_prompt(self, seed_idx: int) -> str:
        base = KP.build_seed_prompt(pipeline_mlir=self.pipeline_text, stages=self.stages)
        if seed_idx > 0:
            base += "\n\nPropose an alternative valid pass schedule (e.g., different tile/grid/block or fusion/pass choice)."
        return base

    def planner_prompt(self, node: _Node, profile: str, memory: list[dict[str, Any]], breadth: int) -> str:
        summ = json.dumps(node.ind.session.summary(), indent=2) if getattr(node.ind, "session", None) else "{}"
        return (
            f"# Unoptimized Pipeline\n```mlir\n{self.pipeline_text}\n```\n\n"
            f"# Stages and Sites\n{self.stages}\n\n"
            f"# Current Schedule (speedup_vs_eager={node.score:.4f}x)\n```json\n{node.code}\n```\n\n"
            f"# session.summary()\n```json\n{summ}\n```\n\n"
            f"# Hardware Profile\n{profile}\n\n"
            f"# Optimization Memory\n{_format_memory(memory)}\n\n"
            f"Propose {breadth} distinct schedule optimization plans in the required JSON format."
        )

    def executor_prompt(self, parent: _Node, plan: dict[str, Any]) -> str:
        return KP.build_optimization_prompt(
            pipeline_mlir=self.pipeline_text, stages=self.stages,
            schedule=parent.code, strategy=plan,
        )

    def fixer_prompt(self, failed: _Node) -> str:
        return KP.build_repair_prompt(
            pipeline_mlir=self.pipeline_text, stages=self.stages,
            schedule=failed.code, error_log=AC._last_n_lines(failed.error, 120), problem=None,
        )

    def parse_reply(self, raw: str) -> tuple[str, str | None]:
        return raw, None

    def evaluate_candidate(self, nid: int, iter_idx: int, phase: str, code: str, parse_err: str | None) -> _Node:
        ind = AC.KernelIndividual(code, nid)
        ind.code_path = self.code_dir / f"iter{iter_idx:02d}_{phase}_sched{nid:04d}.json"
        ind.code_path.write_text(code, encoding="utf-8")
        AK.kcert_candidate(
            ind, raw_actions_text=code, base_session=self.base, mlir_path=self.mlir_path,
            contract=self.contract, task=self.task, regime=self.regime,
            phase=f"i{iter_idx}_{phase}_{nid}", round_idx=iter_idx,
            code_dir=self.code_dir, eval_dir=self.eval_dir, rej_dir=self.rej_dir,
            evaluate_fn=self.evaluate_fn, candidate_cls=self.candidate_cls,
            timeout_s=self.timeout_s, launch_meta=self.launch_meta,
        )
        runnable = bool((ind.metrics or {}).get("runnable", False))
        # Normalize canonical schedule text for deduplication when parseable
        canon = code
        try:
            canon = json.dumps(AK.parse_actions(code), sort_keys=True)
        except Exception:
            pass
        return _Node(
            nid=nid, iter_idx=iter_idx, phase=phase, code=code, digest=_code_digest(canon), ind=ind,
            runnable=runnable, score=float(ind.score) if runnable else float("-inf"),
            error="" if runnable else str((ind.metrics or {}).get("message", "")),
        )

    def profile_node(self, node: _Node) -> str:
        if node.profile_text is not None:
            return node.profile_text
        block = AK._profile_block(
            self.profile_fn, self.task, self.candidate_cls, node.ind,
            self.regime, self.profiler_backend, node.iter_idx, self.launch_meta,
        )
        (self.prof_dir / f"cand{node.nid:04d}_profile.txt").write_text(block, encoding="utf-8")
        node.profile_text = block
        return block

    def save_best(self, node: _Node) -> str:
        dst = self.out_dir / "best_recipe.json"
        shutil.copyfile(node.ind.recipe_path, dst)
        return str(dst)

    def final_hidden_eval(self, node: _Node) -> dict[str, Any]:
        cand = self.candidate_cls(
            kind="kcert_build", path=str(node.ind.build_dir), meta={**self.launch_meta, "final": True},
        )
        return AC._to_dict(self.evaluate_fn(self.task, cand, self.regime, hidden=True, timeout_s=max(self.timeout_s, 240)))


_PY_SCHED_INSTRUCTIONS = """\
Write a concise Python function `def schedule(session): ... return session` inside ONE ```python block.
`Session` and `Rejected` are pre-imported (`from kcert import Session, Rejected`).

## Exact Python Session API (overrides any JSON examples in the Pass Guide)
- `session.stages()` -> list of stages (`st.id`, `st.state` in `"serial"`/`"lowered"`, `st.policy` — NOTE: `st.policy` is `"exact"` until lowered, NOT the stage_digest `form=...` string!)
- `session.labels(stage_id)` -> dict mapping loop label -> numeric site path (e.g. `{"elem": [3]}` or `{"row": [14], "col": [14, 7], "k": [14, 7, 0]}`)
- `session.lower(stage_id, pass_name, at=..., policy=..., **kwargs)` -> new `Session` (raises `Rejected` on refusal).
  **CRITICAL — JSON-to-Python parameter mapping:**
  Pass every parameter from the Pass Guide directly as Python keyword arguments — **NEVER** pass `params={...}`!
  - JSON `"params": {"grid": 65535, "block": 256}` -> `session.lower(sid, "loop.parallelize", at="elem", grid=65535, block=256)`
  - JSON `"params": {"width": 4}` -> `session.lower(sid, "loop.vectorize", at=[site + 7], width=4)`
  - JSON `"params": {"integers": [216]}` -> `session.lower(sid, "contraction.tf32_mma_gemm", at=[], policy="a100-tf32-mma/v1", integers=[216])`
  - JSON `"params": {"integers": [1024, 128, 16], "strings": ["static_launch"]}` -> `session.lower(sid, "loop.map_output_folds_tiled", at=outer, integers=[1024, 128, 16], strings=["static_launch"])`
  - Only pass `policy="a100-tf32-mma/v1"` or `"tf32-rne/v1"` when that policy is in Allowed policies; omit `policy` (or pass `policy="exact"`) for exact passes.
- `session.fuse(stages, via="same_index"|"horizontal", ...)`, `session.expand(stage_id, via="round_tf32_rna"|"split_k"|"nhwc_layout"|..., ...)`, `session.reorder(a, b)`, `session.prune_dead(...)`
  - **NOTE on `expand`:** `expand` replaces `stage_id` with one or more **new stage IDs**; discover the new ID(s) via `new_ids = [s.id for s in nxt.stages() if s.id not in old_ids]`.

## Crucial Lowering Order & Error-Handling Rules
1. **Try Tensor Core / contraction passes FIRST** on any stage with `{"row", "col", "k"} <= lbl.keys()` BEFORE trying `loop.map_output_folds*`! Contractions also have `"row"` in `labels`, so checking `"row"` first will trap GEMMs/convs into slow scalar reductions.
2. **Every non-dead stage MUST end in `st.state == "lowered"`.** NEVER silently swallow `Rejected` without a fallback; if all fallbacks fail on a stage, `raise` the last `Rejected` so you see the exact diagnostic.
3. For `loop.map_output_folds*`, use the actual outer label present in `lbl` (e.g. `outer = next(iter(lbl))`) — softmax/norm stages often use `"loop0"` rather than `"row"`.

## Idiomatic Working Pattern (~30 lines, works for 1 to 700 stages)
```python
def schedule(session):
    def try_lower(sess, sid, name, at, **kw):
        try:
            return sess.lower(sid, name, at=at, **kw), None
        except Rejected as e:
            return None, f"{name}: {e.code} ({e.reason})"

    for st in list(session.stages()):
        if st.state != "serial":
            continue
        sid, lbl, errs = st.id, session.labels(st.id), []
        # 1) Elementwise: parallelize + optional vectorize (+7 site shift)
        # NOTE: For small tensors (<64k elems) or multi-stage L3 models, use grid=216 or 432
        # instead of grid=65535 (launching 65535 empty blocks wastes ~50 us per small stage!).
        if "elem" in lbl:
            nxt, err = try_lower(session, sid, "loop.parallelize", at="elem", grid=216, block=256)
            if nxt is not None:
                session = nxt
                v_nxt, _ = try_lower(session, sid, "loop.vectorize", at=[lbl["elem"][0] + 7], width=4)
                if v_nxt is not None:
                    session = v_nxt
                continue
            errs.append(err)
        # 2) Contractions (check BEFORE generic reductions!)
        if {"row", "col", "k"} <= lbl.keys():
            for name, kw in [
                # TF32 Tensor Core: GEMM + specialized Conv templates BEFORE generic tf32_mma
                ("contraction.tf32_mma_gemm_epilogue",          dict(at=[], policy="a100-tf32-mma/v1", integers=[216])),
                ("contraction.tf32_mma_gemm",                   dict(at=[], policy="a100-tf32-mma/v1", integers=[216])),
                ("contraction.tf32_window_prerounded",          dict(at=[], policy="a100-tf32-mma/v1", integers=[216])),
                ("contraction.tf32_window_prerounded_periodic", dict(at=[], policy="a100-tf32-mma/v1", integers=[216])),
                ("contraction.tf32_window_narrow",              dict(at=[], policy="a100-tf32-mma/v1", integers=[216])),
                ("contraction.tf32_row_conv_epilogue",          dict(at=[], policy="a100-tf32-mma/v1", integers=[216])),
                ("contraction.tf32_row_conv_interleave",        dict(at=[], policy="a100-tf32-mma/v1", integers=[216])),
                ("contraction.tf32_row_packed",                 dict(at=[], policy="a100-tf32-mma/v1", integers=[216])),
                ("contraction.tf32_phase_epilogue",             dict(at=[], policy="a100-tf32-mma/v1", integers=[216])),
                ("contraction.tf32_phase_staged",               dict(at=[], policy="a100-tf32-mma/v1", integers=[216])),
                ("contraction.split_tf32_conv",                 dict(at=[], policy="a100-tf32-mma/v1", integers=[216, 128])),
                ("contraction.split_tf32_mma",                  dict(at=[], policy="a100-tf32-mma/v1", integers=[216])),
                ("contraction.tf32_mma",                        dict(at=[], policy="a100-tf32-mma/v1", integers=[216])),
                # Exact FP32 GEMM/Conv (cascade from large to small tiles for small M/N/K shapes)
                ("contraction.ordered_fp32_tiles_epilogue",     dict(at=[], integers=[64, 64, 16, 32, 32, 4, 1])),
                ("contraction.ordered_fp32_tiles_epilogue",     dict(at=[], integers=[16, 64, 8, 16, 64, 2, 1])),
                ("contraction.ordered_fp32_tiles",              dict(at=[], integers=[64, 64, 16, 32, 32, 4, 1])),
                ("contraction.ordered_fp32_tiles",              dict(at=[], integers=[16, 64, 8, 16, 64, 2, 1])),
                ("contraction.ordered_fp32_conv",               dict(at=[], integers=[64, 64, 16, 32, 32, 4, 1])),
            ]:
                nxt, err = try_lower(session, sid, name, **kw)
                if nxt is not None:
                    session = nxt
                    break
                errs.append(err)
            if next(s for s in session.stages() if s.id == sid).state == "lowered":
                continue
        # 3) Reductions / scans / fallback
        outer = next(iter(lbl))
        for name, kw in [
            ("loop.map_output_folds_tiled", dict(at=outer, integers=[1024, 128, 16], strings=["static_launch"])),
            ("loop.map_output_folds",       dict(at=outer, groups=1024, block=128)),
        ]:
            nxt, err = try_lower(session, sid, name, **kw)
            if nxt is not None:
                session = nxt
                break
            errs.append(err)
        else:
            raise RuntimeError(f"Unlowered stage {sid} (labels={lbl}): {errs[-3:]}")
    return session
```
Adapt and tune the passes, tile sizes, grids, fusion, and ordering for this specific model! Only the resulting `session.recipe()` is replayed and verified by `Session.replay()`."""


class _KcertPyAdapter:
    arm = "kcert_py"

    def __init__(self, task: Any, regime: str, out_dir: Path,
                 evaluate_fn: Callable, candidate_cls: type, profile_fn: Callable,
                 profiler_backend: str, timeout_s: int, launch_meta_override: dict[str, Any] | None = None):
        from . import arm_kcert_py as AKP
        self.AKP = AKP
        self.task, self.regime, self.out_dir = task, regime, out_dir
        self.evaluate_fn, self.candidate_cls, self.profile_fn = evaluate_fn, candidate_cls, profile_fn
        self.profiler_backend, self.timeout_s = profiler_backend, timeout_s
        self.launch_meta = (launch_meta_override if launch_meta_override is not None
                            else AK.task_launch_meta(task, regime))
        self.base, self.mlir_path, self.contract, self.policies = AK._make_session(task, regime)
        _, contract_rel = task.pipeline_for(regime)
        self.contract_path = Path(contract_rel) if Path(contract_rel).is_absolute() else REPO_ROOT / contract_rel
        # NO raw source.mlir dump! Use compact PyTorch reference + structural stage_digest().
        ref = Path(getattr(task, "model_py", None) or task.kernelbench_py)
        arch_path = ref if ref.is_absolute() else REPO_ROOT / ref
        self.ref_source = arch_path.read_text(encoding="utf-8")
        self.digest_text = AKP.stage_digest(self.base, self.mlir_path.read_text(encoding="utf-8"))
        self.coder_sys = KP.coder_system(regime, self.policies) + "\n\n" + _PY_SCHED_INSTRUCTIONS
        self.code_dir = out_dir / "code"
        self.eval_dir = out_dir / "evaluation"
        self.prof_dir = out_dir / "profiling"
        self.rej_dir = self.eval_dir / "rejections"
        for d in (self.code_dir, self.eval_dir, self.prof_dir, self.rej_dir):
            d.mkdir(parents=True, exist_ok=True)

    def planner_system(self, breadth: int) -> str:
        return (_PLANNER_SYS_KCERT_PY.replace("$breadth", str(breadth))
                + "\n\n" + KP.REGIME[self.regime]
                + f"\nAllowed policies: {list(self.policies)}.\n\n"
                + KP._reference(self.regime, self.policies, target=AK.TARGET))

    def _ctx(self) -> str:
        return (f"# PyTorch Reference\n```python\n{self.ref_source}\n```\n\n"
                f"# KCert Stage Digest (compact structural view — no raw MLIR)\n{self.digest_text}\n")

    def seed_prompt(self, seed_idx: int) -> str:
        extra = ("\nTry an alternative pass/tiling strategy." if seed_idx > 0 else "")
        return (self._ctx() + "\nWrite `def schedule(session): ... return session` to lower every stage "
                f"to a fast A100 GPU kernel.{extra}\nOutput ONE ```python block.")

    def planner_prompt(self, node: _Node, profile: str, memory: list[dict[str, Any]], breadth: int) -> str:
        return (
            self._ctx() + "\n"
            f"# Current Python Schedule (speedup_vs_eager={node.score:.4f}x)\n```python\n{node.code}\n```\n\n"
            f"# Hardware Profile\n{profile}\n\n"
            f"# Optimization Memory\n{_format_memory(memory)}\n\n"
            f"Propose {breadth} distinct schedule optimization plans in the required JSON format."
        )

    def executor_prompt(self, parent: _Node, plan: dict[str, Any]) -> str:
        return (
            self._ctx() + "\n"
            f"# Parent Python Schedule (speedup_vs_eager={parent.score:.4f}x)\n```python\n{parent.code}\n```\n\n"
            f"# Optimization Plan\n```json\n{json.dumps(plan, indent=2)}\n```\n\n"
            "Update `def schedule(session): ... return session` to implement this plan. Output ONE ```python block."
        )

    def fixer_prompt(self, failed: _Node) -> str:
        return (
            self._ctx() + "\n"
            f"# Failed Python Schedule\n```python\n{failed.code}\n```\n\n"
            f"# Error / Rejection Log\n```\n{AC._last_n_lines(failed.error, 120)}\n```\n\n"
            "Fix `def schedule(session): ... return session` so every stage verifies and lowers cleanly. Output ONE ```python block."
        )

    def parse_reply(self, raw: str) -> tuple[str, str | None]:
        try:
            return AC.extract_code_block(raw), None
        except RuntimeError as exc:
            return raw, str(exc)

    def evaluate_candidate(self, nid: int, iter_idx: int, phase: str, code: str, parse_err: str | None) -> _Node:
        ind = AC.KernelIndividual(code, nid)
        ind.code_path = self.code_dir / f"iter{iter_idx:02d}_{phase}_sched{nid:04d}.py"
        ind.code_path.write_text(code, encoding="utf-8")
        self.AKP.kcert_py_candidate(
            ind, raw_py_text=f"```python\n{code}\n```", mlir_path=self.mlir_path,
            contract_path=self.contract_path, contract=self.contract, policies=self.policies,
            task=self.task, regime=self.regime, phase=f"i{iter_idx}_{phase}_{nid}",
            round_idx=iter_idx, code_dir=self.code_dir, eval_dir=self.eval_dir, rej_dir=self.rej_dir,
            evaluate_fn=self.evaluate_fn, candidate_cls=self.candidate_cls,
            timeout_s=self.timeout_s, launch_meta=self.launch_meta,
        )
        runnable = bool((ind.metrics or {}).get("runnable", False))
        # Deduplicate by verified candidate_identity when available, else script digest
        cid = ((ind.metrics or {}).get("kcert") or {}).get("candidate_identity")
        dig = _code_digest(cid or code)
        return _Node(
            nid=nid, iter_idx=iter_idx, phase=phase, code=code, digest=dig, ind=ind,
            runnable=runnable, score=float(ind.score) if runnable else float("-inf"),
            error="" if runnable else str((ind.metrics or {}).get("message", "")),
        )

    def profile_node(self, node: _Node) -> str:
        if node.profile_text is not None:
            return node.profile_text
        block = AK._profile_block(
            self.profile_fn, self.task, self.candidate_cls, node.ind,
            self.regime, self.profiler_backend, node.iter_idx, self.launch_meta,
        )
        (self.prof_dir / f"cand{node.nid:04d}_profile.txt").write_text(block, encoding="utf-8")
        node.profile_text = block
        return block

    def save_best(self, node: _Node) -> str:
        dst = self.out_dir / "best_recipe.json"
        shutil.copyfile(node.ind.recipe_path, dst)
        (self.out_dir / "best_schedule.py").write_text(node.code, encoding="utf-8")
        return str(dst)

    def final_hidden_eval(self, node: _Node) -> dict[str, Any]:
        cand = self.candidate_cls(
            kind="kcert_build", path=str(node.ind.build_dir), meta={**self.launch_meta, "final": True},
        )
        return AC._to_dict(self.evaluate_fn(self.task, cand, self.regime, hidden=True, timeout_s=max(self.timeout_s, 240)))


# ---------------------------------------------------------------- main AccelOpt loop
def run_task(
    task: Any,
    *,
    arm: str,
    regime: str,
    client: BedrockClient,
    out_dir: Path,
    iters: int = 3,
    beam: int = 2,
    breadth: int = 2,
    max_fix: int = 1,
    memory_size: int = 10,
    gpu: str = "A100",
    profiler_backend: str = "ncu",
    evaluate_fn: Callable[..., Any] | None = None,
    candidate_cls: type | None = None,
    profile_fn: Callable[..., str] | None = None,
    final_hidden: bool = True,
    timeout_s: int = 120,
    launch_meta_override: dict[str, Any] | None = None,
    ban_delegation: bool = False,
) -> dict[str, Any]:
    if evaluate_fn is None or candidate_cls is None:
        evaluate_fn, candidate_cls = AC._default_harness()
    if profile_fn is None:
        profile_fn = AC._default_profile()

    out_dir.mkdir(parents=True, exist_ok=True)
    client.transcript_dir = out_dir / "transcripts"
    ledger = client.ledger
    tid = task.task_id

    if arm == "cuda":
        adapter: Any = _CudaAdapter(
            task, regime, gpu, out_dir, evaluate_fn, candidate_cls, profile_fn, profiler_backend, timeout_s,
            ban_delegation=ban_delegation,
        )
    elif arm == "kcert":
        adapter = _KcertAdapter(
            task, regime, out_dir, evaluate_fn, candidate_cls, profile_fn, profiler_backend, timeout_s,
            launch_meta_override=launch_meta_override,
        )
    elif arm == "kcert_py":
        adapter = _KcertPyAdapter(
            task, regime, out_dir, evaluate_fn, candidate_cls, profile_fn, profiler_backend, timeout_s,
            launch_meta_override=launch_meta_override,
        )
    else:
        raise ValueError(f"unknown arm {arm!r}; expected 'cuda', 'kcert', or 'kcert_py'")

    archive: list[_Node] = []
    seen_digests: set[str] = set()
    memory: list[dict[str, Any]] = []
    history: list[dict[str, Any]] = []
    best: _Node | None = None
    best_path: str | None = None
    stopped = "completed"
    nid = 0
    t_start = time.monotonic()

    def _check_budget() -> None:
        if ledger is not None and ledger.over_budget(tid):
            raise BudgetExceeded("per-task budget reached")

    def _record_node(node: _Node) -> None:
        nonlocal best, best_path
        archive.append(node)
        seen_digests.add(node.digest)
        history.append({
            "round": node.iter_idx, "nid": node.nid, "phase": node.phase,
            "parent_nid": node.parent_nid, "runnable": node.runnable,
            "score": node.score if node.runnable else None,
            "code_path": str(node.ind.code_path),
            "error": None if node.runnable else node.error[:500],
        })
        if node.runnable and (best is None or node.score > best.score):
            best = node
            best_path = adapter.save_best(node)

    def _eval_with_fixer(raw_reply: str, iter_idx: int, phase: str,
                         parent_nid: int | None, plan_summary: str) -> _Node:
        nonlocal nid
        code, parse_err = adapter.parse_reply(raw_reply)
        cur = adapter.evaluate_candidate(nid, iter_idx, phase, code, parse_err)
        cur.parent_nid = parent_nid
        cur.plan_summary = plan_summary
        nid += 1
        _record_node(cur)

        fixes = 0
        while not cur.runnable and fixes < max_fix:
            _check_budget()
            fixes += 1
            fix_raw = client.chat(
                adapter.coder_sys, adapter.fixer_prompt(cur),
                call_type="repair", round_idx=iter_idx, task_id=tid,
            )
            fcode, ferr = adapter.parse_reply(fix_raw)
            cur = adapter.evaluate_candidate(nid, iter_idx, f"fix{fixes}", fcode, ferr)
            cur.parent_nid = parent_nid
            cur.plan_summary = plan_summary
            nid += 1
            _record_node(cur)
        return cur

    def _curate_memory(transitions: list[dict[str, Any]], iter_idx: int) -> None:
        if not transitions:
            return
        _check_budget()
        prompt = (
            f"# Existing Optimization Memory\n{_format_memory(memory)}\n\n"
            f"# New Transitions from Iteration {iter_idx}\n```json\n{json.dumps(transitions, indent=2)}\n```\n\n"
            "Distill 1-3 concise, reusable insights in the required JSON format."
        )
        raw = client.chat(_SUMMARIZER_SYS, prompt, call_type="judge", round_idx=iter_idx, task_id=tid)
        new_items = _extract_insights(raw)
        if new_items:
            memory.extend(new_items)
            if len(memory) > memory_size:
                del memory[:-memory_size]
            (out_dir / "memory.json").write_text(json.dumps(memory, indent=2) + "\n", encoding="utf-8")

    try:
        # ---- Iteration 0: Seeds ----
        n_seeds = max(1, min(beam, 2))
        for s_idx in range(n_seeds):
            _check_budget()
            print(f"[{tid}/{arm}] Iter 0 Seed {s_idx + 1}/{n_seeds}", flush=True)
            raw = client.chat(
                adapter.coder_sys, adapter.seed_prompt(s_idx),
                call_type="seed", round_idx=0, task_id=tid,
            )
            _eval_with_fixer(raw, 0, f"seed{s_idx}", None, "initial seed")

        # ---- Iterations 1..iters: Beam Search + Planner + Executor + Fixer + Summarizer ----
        planner_sys = adapter.planner_system(breadth)
        for iter_idx in range(1, iters + 1):
            _check_budget()
            by_digest: dict[str, _Node] = {}
            for n in archive:
                if n.runnable and (n.digest not in by_digest or n.score > by_digest[n.digest].score):
                    by_digest[n.digest] = n
            runnable_nodes = sorted(by_digest.values(), key=lambda n: n.score, reverse=True)
            if not runnable_nodes:
                # No valid seed yet: try one more seed + fixer
                print(f"[{tid}/{arm}] Iter {iter_idx}: empty beam, retrying seed", flush=True)
                raw = client.chat(
                    adapter.coder_sys, adapter.seed_prompt(iter_idx),
                    call_type="seed", round_idx=iter_idx, task_id=tid,
                )
                _eval_with_fixer(raw, iter_idx, "reseed", None, "reseed after empty beam")
                continue

            beam_nodes = runnable_nodes[:beam]
            print(f"[{tid}/{arm}] Iter {iter_idx}/{iters}: beam={[f'#{n.nid}:{n.score:.3f}x' for n in beam_nodes]} "
                  f"memory={len(memory)}", flush=True)
            transitions: list[dict[str, Any]] = []

            for parent in beam_nodes:
                _check_budget()
                profile = adapter.profile_node(parent)
                plan_raw = client.chat(
                    planner_sys, adapter.planner_prompt(parent, profile, memory, breadth),
                    call_type="judge_optimization", round_idx=iter_idx, task_id=tid,
                )
                plans = _extract_plans(plan_raw, breadth)

                for p_idx, plan in enumerate(plans):
                    _check_budget()
                    plan_str = str(plan.get("strategy") or plan.get("plan") or "")[:160]
                    exec_raw = client.chat(
                        adapter.coder_sys, adapter.executor_prompt(parent, plan),
                        call_type="optimization", round_idx=iter_idx, task_id=tid,
                    )
                    code, _ = adapter.parse_reply(exec_raw)
                    # Deduplicate identical candidates to avoid wasting GPU/ncu time
                    dig = _code_digest(code)
                    if arm == "kcert":
                        try:
                            dig = _code_digest(json.dumps(AK.parse_actions(code), sort_keys=True))
                        except Exception:
                            pass
                    if dig in seen_digests:
                        print(f"  [iter {iter_idx}] skipping duplicate candidate for plan {p_idx}", flush=True)
                        transitions.append({
                            "parent_score": round(parent.score, 4), "plan": plan_str,
                            "outcome": "duplicate_skipped",
                        })
                        continue

                    child = _eval_with_fixer(exec_raw, iter_idx, f"opt_p{p_idx}", parent.nid, plan_str)
                    if child.runnable:
                        transitions.append({
                            "parent_score": round(parent.score, 4), "child_score": round(child.score, 4),
                            "ratio": round(child.score / max(1e-9, parent.score), 3),
                            "plan": plan_str, "outcome": "speedup" if child.score > parent.score else "regressed",
                        })
                    else:
                        transitions.append({
                            "parent_score": round(parent.score, 4), "plan": plan_str,
                            "outcome": "failed", "error": child.error[:240],
                        })

            _curate_memory(transitions, iter_idx)
    except BudgetExceeded as exc:
        stopped = f"budget: {exc}"
        print(f"[{tid}/{arm}] circuit breaker: {exc}", flush=True)

    final = None
    if best is not None and final_hidden:
        try:
            final = adapter.final_hidden_eval(best)
        except Exception as exc:  # noqa: BLE001
            final = {"error": f"final hidden evaluation raised: {exc}"}

    summary = {
        "framework": "accelopt",
        "task_id": tid, "regime": regime, "model": client.model, "region": client.region,
        "rounds_requested": iters + 1, "rounds_run": len(history),
        "iters": iters, "beam": beam, "breadth": breadth, "max_fix": max_fix,
        "memory_entries": len(memory),
        "stopped_reason": stopped, "profiler": profiler_backend, "profile_target": "beam",
        "best_round": best.iter_idx if best is not None else None,
        "best_score": best.score if best is not None else None,
        "best_runnable": best is not None,
        "best_kernel": best_path,
        "final_hidden_eval": final,
        "cost": ledger.summary(tid) if ledger is not None else None,
        "wall_s": round(time.monotonic() - t_start, 2),
        "history": history,
    }
    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2, default=str), encoding="utf-8")
    return summary


# ---------------------------------------------------------------- CLI
def _build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser("AccelOpt (MLSys 2026) beam-search + memory driver for Arm A / Arm B")
    p.add_argument("--arm", choices=["cuda", "kcert", "kcert_py"], required=True)
    p.add_argument("--task", "-t", action="append", required=True)
    p.add_argument("--regime", choices=["fp32", "tf32"], required=True)
    p.add_argument("--model", required=True)
    p.add_argument("--region", default="us-east-1")
    p.add_argument("--iters", type=int, default=3, help="Beam iterations after seed (default 3)")
    p.add_argument("--beam", type=int, default=2, help="Top-K beam width (default 2)")
    p.add_argument("--breadth", type=int, default=2, help="Plans per beam candidate (default 2)")
    p.add_argument("--max-fix", type=int, default=1, help="Fixer retries per failed candidate (default 1)")
    p.add_argument("--memory-size", type=int, default=10, help="Max curated insights in Optimization Memory")
    p.add_argument("--profiler", choices=["ncu", "torch", "none"], default="ncu")
    p.add_argument("--gpu", default="A100")
    p.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_ROOT)
    p.add_argument("--run-name", default=None)
    p.add_argument("--max-tokens", type=int, default=16384)
    p.add_argument("--temperature", type=float, default=None)
    p.add_argument("--top-p", type=float, default=None)
    p.add_argument("--budget-usd", type=float, default=DEFAULT_BUDGET_USD)
    p.add_argument("--budget-tokens", type=int, default=None)
    p.add_argument("--price-table", default=None)
    p.add_argument("--timeout-s", type=int, default=120)
    p.add_argument("--no-final-hidden", action="store_true")
    return p


def main(argv: list[str] | None = None) -> int:
    args = _build_parser().parse_args(argv)
    try:
        from .tasks import get_task
    except ImportError:  # pragma: no cover
        from tasks import get_task  # type: ignore
    sub = {"cuda": "arm_cuda", "kcert": "arm_kcert", "kcert_py": "arm_kcert_py"}[args.arm]
    run = args.out_dir / sub / (args.run_name or time.strftime("accelopt_%Y%m%d_%H%M%S"))
    rc = 0
    for tid in args.task:
        task = get_task(tid)
        tdir = run / tid / args.regime
        tdir.mkdir(parents=True, exist_ok=True)
        ledger = Ledger(
            tdir / "usage.jsonl", task_id=tid, arm=args.arm, regime=args.regime,
            price_table_path=args.price_table, budget_usd=args.budget_usd, budget_tokens=args.budget_tokens,
        )
        client = BedrockClient(
            args.model, args.region, ledger=ledger, max_tokens=args.max_tokens,
            temperature=args.temperature, top_p=args.top_p,
        )
        s = run_task(
            task, arm=args.arm, regime=args.regime, client=client, out_dir=tdir,
            iters=args.iters, beam=args.beam, breadth=args.breadth, max_fix=args.max_fix,
            memory_size=args.memory_size, gpu=args.gpu, profiler_backend=args.profiler,
            final_hidden=not args.no_final_hidden, timeout_s=args.timeout_s,
        )
        print(json.dumps({k: s[k] for k in ("framework", "task_id", "best_score", "best_runnable",
                                            "rounds_run", "memory_entries", "stopped_reason", "cost")}, default=str))
        rc |= 0 if s["best_runnable"] else 1
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
