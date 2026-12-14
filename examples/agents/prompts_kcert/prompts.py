"""KCert pass-schedule prompts, parallel to prompts_cuda/: Coder seed / repair / optimization and
Judge repair (problem_identify) / optimization prompts.

The Coder never writes CUDA. It returns a JSON schedule that arm_kcert.py applies to a ``kcert.Session``
built from the task's unoptimized `source.mlir` + `contract.json`. The pass catalog is auto-generated (catalog.md).
"""
from __future__ import annotations

import json
from pathlib import Path
from string import Template

CATALOG = (Path(__file__).with_name("catalog.md")).read_text(encoding="utf-8")
PASS_GUIDE = (Path(__file__).with_name("pass_guide.md")).read_text(encoding="utf-8")

REGIME = {
    "fp32": ("NUMERICAL REGIME (STRICT): FP32. The Session only admits policy 'exact' (bitwise FP32). "
             "Do not request tf32/fp16 policies or passes; they will be rejected."),
    "tf32": ("NUMERICAL REGIME: TF32 & bounded FP32 reassociation allowed. The Session admits "
             "exact, tf32-rna/v1 (via expand round_tf32_rna), tf32-rne/v1, a100-tf32-mma/v1, and "
             "the bounded reassociation policies (fp32-split-k/v1, fp32-reassociated-conv/v1, "
             "fp32-collapse-tf32-conv/v1, fp32-reassociated-stats/v1, fp32-winograd-f2x2/v1, fp32-online-softmax/v1) when listed in Allowed policies."),
}

ACTION_FORMAT = """\
Reply with ONE ```json block holding the COMPLETE schedule (it is applied to the unoptimized pipeline from
scratch every round, in order; the first rejected action stops the schedule):
```json
{"actions": [
  {"op": "lower", "stage": "<stage id>", "pass": "<pass or subgraph family>", "at": "<label>" | [site, ...],
   "names": ["..."], "policy": "<optional>", "params": {"grid": 4, "block": 64}},
  {"op": "fuse", "stages": ["a", "b"], "via": "same_index" | "horizontal", "name": "<optional>", "mode": "<optional>", "params": {}},
  {"op": "expand", "stage": "<stage id>", "via": "<expand family>", "names": ["..."], "policy": "<optional>", "params": {}},
  {"op": "reorder", "first": "<stage>", "second": "<stage>"},
  {"op": "prune_dead", "stages": ["<optional>"]}
]}
```
`lower` takes a single `"stage"` id, `"stages": [..]` (contiguous), OR `"stage_glob": "<fnmatch pattern>"` (e.g. `"*_bmm_*"`, `"*_addmm"`, `"*"`) to apply the same pass to every matching `serial` stage (or `lowered` stage for `loop.vectorize`) in order — **use `"stage_glob"` on large multi-stage L3 pipelines (50+ stages) so your schedule stays compact and never truncates!**
Site & pass selection rules:
- Whole-stage passes (`contraction.*`, `loop.warp_*`, `loop.persistent_rnn`) MUST use `"at": []` (root site).
- Loop passes (`loop.parallelize`, `loop.vectorize`, `loop.map_output_folds*`, `loop.unroll_hint`) take a loop label from `# Stages and loop sites` (e.g. `"at": "row"`) or its integer site path (e.g. `"at": [6]`).
- Pure elementwise / non-reducing stages use `loop.parallelize`; stages with an inner `iter_args` reduction loop (e.g. mean/var/sum/dot/conv) MUST use `loop.map_output_folds` (or `loop.map_output_folds_tiled`) instead of `loop.parallelize`.
- `contraction.tf32_*` passes ONLY match stages whose MLIR explicitly contains TF32 bitcast/rounding ops (`arith.bitcast ... : f32 to i32` with `4096` / `-8192`). If a GEMM/conv stage is plain FP32 `fma`/`mulf+addf`, `contraction.tf32_*` will be refused; use `contraction.ordered_fp32_tiles` or `contraction.ordered_fp32_conv` with `policy: "exact"`.
- `loop.parallelize` shifts loop sites by +7: when adding `loop.vectorize` after `loop.parallelize`, pass `"at": [initial_serial_site + 7]` (numeric list, NEVER the string label `"elem"`). Never put `loop.unroll_hint` or `index.narrow_readonly` on a stage lowered by `loop.parallelize` or `contraction.*`.
Every stage must end up lowered; unlowered serial stages are refused at build time.

Examples of valid schedules:
1. Elementwise / pointwise stage (exact; add `loop.vectorize` after `loop.parallelize` at `[initial_serial_site + 7]` with `width: 4` for 1D elementwise/activation bandwidth):
```json
{"actions": [
  {"op": "lower", "stage": "my_stage", "pass": "loop.parallelize", "at": "elem", "params": {"grid": 65535, "block": 256}},
  {"op": "lower", "stage": "my_stage", "pass": "loop.vectorize", "at": [10], "params": {"width": 4}}
]}
```
2. Exact FP32 GEMM (`contraction.ordered_fp32_tiles`, root site `at: []`, 7-int tile tuple `[BM, BN, BK, WM, WN, LM, blocks]`):
```json
{"actions": [
  {"op": "lower", "stage": "my_gemm", "pass": "contraction.ordered_fp32_tiles", "at": [], "policy": "exact",
   "params": {"integers": [128, 128, 16, 32, 64, 4, 2]}}
]}
```
3. TF32 GEMM/Conv (only when TF32 policies are allowed, root site `at: []`, 1-int grid):
```json
{"actions": [
  {"op": "lower", "stage": "my_gemm", "pass": "contraction.tf32_mma_gemm", "at": [], "policy": "a100-tf32-mma/v1",
   "params": {"integers": [216]}}
]}
```

Output STRICT RFC-8259 JSON inside the single ```json block — NO `//` or `/* */` comments, NO trailing commas, and nothing else besides the JSON block."""

CODER_SYSTEM = Template("""\
You are a KCert pass-schedule specialist. KCert compiles a serial MLIR pipeline into verified GPU kernels
only through a fixed set of certified passes; you choose which passes to apply, to which stages and sites,
with which parameters. A sealed verifier accepts or rejects every action with a structured diagnostic.
You cannot write CUDA or MLIR yourself.

$regime

$catalog
""")

JUDGE_REPAIR_SYSTEM = """\
You are a KCert correctness auditor. Given the schedule that failed and the structured rejection/build/
accuracy log, identify the single critical issue, why it matters, and the minimal fix. Output JSON:
```json
{"critical_issue": "<max 30 words>", "why_it_matters": "<max 35 words>", "minimal_fix_hint": "<max 35 words>"}
```"""

JUDGE_OPT_SYSTEM = """\
You are a senior KCert performance engineer. Read the pipeline, the current schedule, the verified session
summary and the measured profile. Identify exactly one highest-impact bottleneck, propose exactly one
schedule change (pass, stage/site, parameters) and a short modification plan. Only use passes from the
catalog. Output JSON:
```json
{"bottleneck": "<max 30 words>", "optimisation method": "<max 35 words>", "modification plan": "<max 35 words>"}
```"""


def _reference(
    regime: str | None = None,
    policies: list[str] | tuple[str, ...] | None = None,
    target: str = "a100@v0",
) -> str:
    """Return the concatenated per-pass reference manual from `docs/passes/*.md`."""
    try:
        from docs.passes.build_reference import build_reference
        dtypes = ("fp32", "tf32") if regime == "tf32" else (("fp32",) if regime == "fp32" else None)
        return build_reference(target=target, allowed_policies=policies, dtypes=dtypes)
    except Exception:
        return PASS_GUIDE + "\n\n" + CATALOG


def coder_system(regime: str, policies: list[str] | tuple[str, ...], target: str = "a100@v0") -> str:
    pol = f"\nAllowed policies for this task: {list(policies)}.\n"
    return CODER_SYSTEM.substitute(regime=REGIME[regime] + pol, catalog=_reference(regime, policies, target=target))


def judge_repair_system(regime: str, policies: list[str] | tuple[str, ...] | None = None, target: str = "a100@v0") -> str:
    return JUDGE_REPAIR_SYSTEM + "\n\n" + REGIME[regime] + "\n\n" + _reference(regime, policies, target=target)


def judge_opt_system(regime: str, policies: list[str] | tuple[str, ...] | None = None, target: str = "a100@v0") -> str:
    return JUDGE_OPT_SYSTEM + "\n\n" + REGIME[regime] + "\n\n" + _reference(regime, policies, target=target)


def _ctx(pipeline_mlir: str, stages: str) -> str:
    return f"# Unoptimized pipeline\n```mlir\n{pipeline_mlir}\n```\n\n# Stages and loop sites (labels -> site indices)\n{stages}\n"


def build_seed_prompt(*, pipeline_mlir: str, stages: str) -> str:
    return _ctx(pipeline_mlir, stages) + "\nProduce a first schedule that lowers every stage to a fast GPU kernel.\n\n" + ACTION_FORMAT


def build_repair_prompt(*, pipeline_mlir: str, stages: str, schedule: str, error_log: str, problem: object) -> str:
    hint = json.dumps(problem, indent=2) if problem else "(no auditor hint)"
    return (_ctx(pipeline_mlir, stages) + f"\n# Previous schedule (failed)\n```json\n{schedule}\n```\n\n"
            f"# Failure (structured; Rejected diagnostics come from the verifier without any GPU build)\n```\n{error_log}\n```\n\n"
            f"# Auditor hint\n{hint}\n\nFix the schedule. " + ACTION_FORMAT)


def build_judge_repair_prompt(*, schedule: str, error_log: str, stages: str, pipeline_mlir: str = "") -> str:
    src = f"# Unoptimized pipeline\n```mlir\n{pipeline_mlir}\n```\n\n" if pipeline_mlir else ""
    return (f"{src}# Stages and sites\n{stages}\n\n# Failed schedule\n```json\n{schedule}\n```\n\n"
            f"# Failure log\n```\n{error_log}\n```\n\nReturn the JSON in the specified format.")


def build_judge_opt_prompt(*, pipeline_mlir: str, schedule: str, summary: str, profile: str, measured: str) -> str:
    return (f"# Pipeline (unoptimized)\n```mlir\n{pipeline_mlir}\n```\n\n# Current schedule\n```json\n{schedule}\n```\n\n"
            f"# session.summary()\n```json\n{summary}\n```\n\n# Measured\n{measured}\n\n# Profile\n{profile}\n\n"
            "Return the JSON in the specified format.")


def build_optimization_prompt(*, pipeline_mlir: str, stages: str, schedule: str, strategy: object) -> str:
    strat = strategy if isinstance(strategy, str) else json.dumps(strategy, indent=2)
    return (_ctx(pipeline_mlir, stages) + f"\n# Current schedule (correct, verified)\n```json\n{schedule}\n```\n\n"
            f"# Optimization suggestion from the Judge\n{strat}\n\nApply it and return the full new schedule. " + ACTION_FORMAT)
