---
name: kcert-optimize
description: >-
  Optimize GPU kernels with KCert's formally verified compiler (`kcert.Session`).
  Use when lowering or tuning a KCert `source.mlir` + `contract.json` pipeline on
  A100 (`a100@v0`) or Hopper/GH200 (`h100@v0`), choosing verified passes, fixing
  `template_refused` / `unproved-premise` diagnostics, or inspecting `emission_assurance(stage)`.
---

# Optimizing GPU Kernels with KCert

KCert is a fail-closed, formally verified GPU kernel compiler. Every pass you apply through `kcert.Session` is checked by the Rocq-extracted `source_core` checker — invalid schedules are refused with structured diagnostics rather than producing silently wrong kernels.

Read [references/pass-guide.md](references/pass-guide.md) before choosing pass parameters for contractions, reductions, or graph rewrites.

## 1. Environment & Preflight

```bash
python3 -m kcert.doctor
```

Confirm that `mlir-opt` (LLVM 22.x), `ptxas` (CUDA 12.3+), and the compiled `source_core` binary (`outputs/public-native/source_core` or `KCERT_SOURCE_CORE`) are available. If `source_core` is not built yet, run `make proof && python3 src/extract/build_public.py --backend native`.

## 2. Canonical Optimization Workflow (`kcert.Session`)

```python
import json
from pathlib import Path
from kcert import Session

source_mlir = Path("source.mlir").read_text(encoding="utf-8")
contract = json.loads(Path("contract.json").read_text(encoding="utf-8"))

# Target: "a100@v0" (sm_80) or "h100@v0" (sm_90a / H100 & GH200)
# Policies: ("exact",) for strict FP32, or add TF32/reassociation policies when allowed
s = Session(
    source_mlir,
    contract,
    target="a100@v0",
    allowed_policies=("exact",),
)

# Inspect stages (StageInfo objects with .id, .symbol, .state, .policy) and kcert.id site labels
print([st.id for st in s.stages()])
print(s.labels(s.stages()[0].id))
```

### Mandatory Pass Ordering Rules

1. **Graph rewrites first (serial → serial):** `reorder`, `prune_dead`, `fuse` (`same_index`, `horizontal`, `inline_producer`), and `expand` (`round_tf32_rna`, `split_k`, `nhwc_layout`, `pack_phase_weights`, `winograd_f2x2`, etc.) operate ONLY on unlowered `serial` stages.
2. **Pre-lowering serial hints ONLY on inner loops of `loop.map_output_folds*`:** `floating.ordered_max`, `index.narrow_readonly`, and `loop.unroll_hint` apply ONLY to inner serial loops of stages lowered by `loop.map_output_folds*`. **Never** apply them before `loop.parallelize` or any `contraction.*` pass.
3. **Whole-stage passes use `at=[]` on an unmodified serial stage:** All `contraction.*`, `loop.warp_*`, and `loop.persistent_rnn` passes target the root stage (`at=[]`).
4. **Vectorize AFTER parallelizing:** `loop.vectorize` must follow `loop.parallelize` on a `normalized-gpu` stage. Because `loop.parallelize` prepends 7 thread/block index ops, the loop's numeric site shifts by `+7` (for example `[3]` → `[10]`, `[4]` → `[11]`). Always query or compute `initial_site + 7`.
5. **Every stage must be lowered:** Leaving any `serial` stage unlowered is refused at `s.build()`.

### Session Immutability & Exploration

`Session` is immutable — every `lower()`, `fuse()`, `expand()`, `reorder()`, or `prune_dead()` call returns a **new** `Session`. Branch freely from an admitted base session to compare tile sizes or grids without re-admitting `source.mlir`.

## 3. Target-Specific Fast Paths

- **Elementwise / Activations:** `loop.parallelize(grid, block)` → `loop.vectorize(width=4)` (site `+7`).
- **Reductions / Norms / Softmax:**
  - Prefer `reduction.cta_row_reduce` or `attention.online_softmax` (when `fp32-reassociated-stats/v1` / `fp32-online-softmax/v1` is allowed), or `cta.norm` (`nhwc_bn_stats` is supported on both `a100@v0` and `h100@v0`; other `cta.norm` variants and `cta.stable_row` target `h100@v0`).
  - Otherwise use `loop.map_output_folds_tiled` (handles both row-major and strided/multi-slot stores; plain `loop.map_output_folds` only accepts row-major single-slot stores).
- **Strict FP32 GEMM / Conv (`policy="exact"`):** `contraction.ordered_fp32_tiles[_epilogue|_balanced]` and `contraction.ordered_fp32_conv[_epilogue|_tail]`.
- **TF32 Tensor-Core GEMM / Conv:**
  - On **`a100@v0`**: expand plain-FP32 contractions via `expand(..., via="round_tf32_rna")` (if needed), then lower with `contraction.tf32_mma_gemm[_epilogue]`, `contraction.tf32_mma_bmm` (supported on both `a100@v0` and `h100@v0`), `contraction.tf32_window_*`, `contraction.tf32_row_conv_*`, or `pack_phase_weights` + `contraction.tf32_phase_blocktap`.
  - On **`h100@v0` (H100 / GH200)**: use `contraction.tf32_wgmma` (Hopper warpgroup MMA / TMA / `conv-pingpong`), subgraph `contraction.strided_leaf` (including `variant="direct_rne_epilogue"` with `tile_rows=64` or `128`), or `contraction.tf32_mma_bmm` for 3D batched contractions, scaling grids to Hopper's 132 SMs (multiples like `132`, `264`, `396`, `528`).

## 4. Handling Refusals

When KCert raises `kcert.Rejected`, inspect `err.code` and `err.diagnostic`:
- `template_refused`: the stage shape/IR form does not match the pass (e.g., plain FP32 fed to `tf32_mma_gemm`, or `unroll_hint` applied before `contraction.*`). Check stage IR form and `references/pass-guide.md`.
- `unproved-premise`: try `loop.map_output_folds_tiled` instead of `loop.map_output_folds`, check caller alignment/bounds in `contract.json`, or check required value/no-subnormal premises.
- `policy_refused`: pass requires a numerical policy not listed in `allowed_policies`. Do **not** silently loosen `allowed_policies` unless the user permits TF32 / reassociation.
- `retired_variant`: the requested variant was retired; select an active verified pass instead.

## 5. Verify Assurance & Build

```python
from kcert.launch import CompiledPipeline

# Confirm every stage has a verified assurance label (proved, general, async-sync-proved)
for st in s.stages():
    print(st.id, s.emission_assurance(st.id))

# Emit stage MLIR artifacts + manifest.json (returns BuildReceipt)
receipt = s.build(out_dir="outputs/my_kernel")
print(receipt.manifest_path)

# Compile cubins and load on GPU via CompiledPipeline
pipeline = CompiledPipeline.from_build(receipt.manifest_path)
```

KCert has **zero legacy unverified printers**: `Session` unconditionally refuses any unverified emission.
