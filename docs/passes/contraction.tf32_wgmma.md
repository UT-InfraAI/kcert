---
name: contraction.tf32_wgmma
kind: pass
version: 1
category: contraction
targets: [h100@v0]
policies: [exact, a100-tf32-mma/v1]
dtypes: [fp32, tf32]
---

### `contraction.tf32_wgmma` (v1)

```python
session.lower(
    stage,
    "contraction.tf32_wgmma",
    *,
    grid: int,
    variant: str | None = None,
    policy: str | None = None,
) -> Session
```

Maps a serial TF32 GEMM, split-TF32 GEMM, pre-split GEMM, or generalized NHWC TF32 convolution (including epilogue, phase-store, and fragment-moments forms) for Hopper `sm_90a` warpgroup tensor cores (`wgmma`). The IR step is exact; under `a100-tf32-mma/v1` on `h100@v0`, native emission selects the corresponding `wgmma` (and optional TMA / warp-specialized) kernel under `h100_wgmma_tf32_documented_conformance`.

**Parameters**
- **`stage`** (`str`) — ID of a serial stage with 64-bit indices matching the source template required by `variant`: single-TF32 GEMM (`row-major A`, no batch/mask, `kact <= 16384`), split-TF32 GEMM (`kact <= 10240`), pre-split workspace GEMM, or generalized NHWC TF32 convolution / epilogue / phase-store / moments recipe. Non-default variants require an unannotated outer `scf.for`.
- **`grid`** (`int`) — Persistent block count, `1 <= grid <= 65535`.
- **`variant`** (`str | None`) — Optional schedule/kernel family (all non-`None` variants require `cp.async.bulk.tensor` and `mbarrier` except `"split"`):
  - `None` (128 threads): single-TF32 GEMM, 1 warpgroup.
  - `"tma"` (128 threads): TMA-staged single-TF32 GEMM (16-byte global strides, 32-bit box coords).
  - `"wide"`, `"wide-pair"`, `"wide-n128"`, `"wide-n128-multicast"`, `"wide-n128-store"`, `"wide-n128-multicast-store"` (384 threads): 1 TMA producer + 2 consumer warpgroups (`NT = 256`, or `128` for `wide-n128*`).
  - `"split"` (128 threads) / `"wide-split"` (384 threads, `NT = 192`): 3-FMA split-TF32 GEMM with accumulator promotion.
  - `"presplit"` / `"presplit-inkernel"` (384 threads), `"presplit-inkernel-2c"` / `"presplit-inkernel-2c-r0"` (512 threads): pre-split or in-kernel split-TF32 GEMM.
  - `"conv"` (288 threads), `"conv-gw"` (384 threads, 3 guard warps), `"conv-premised"` / `"conv-pingpong"` / `"conv-pingpong-hoisted"` (320 threads, guard-free), `"conv-premised-2t"` (352 threads, 2 tiles/consumer at `OC = 64`): direct im2col `wgmma` convolution.
- **`policy`** (`str | None`) — `"exact"` or `"a100-tf32-mma/v1"`.

**Returns**
- `Session` with `stage` lowered (with advisory `kcert.wgmma_tma` or `kcert.wgmma_split` annotation when applicable) at the variant's launch `(grid, threads)` (or kept serial with exact marking for phase-store / fragment-moments recipes).

**Input -> Output IR**
```mlir
// Input (serial single-TF32 GEMM, split-TF32 GEMM, or NHWC TF32 conv)
scf.for %r = %c0 to %rows step %c1 { ... }

// Output (exact mapped persistent launch + advisory kcert.wgmma_tma or kcert.wgmma_split)
// Native emission on h100@v0 under a100-tf32-mma/v1 selects Hopper wgmma/TMA kernel
```

**Notes**
- Requires target capability `capability_wgmma` (`h100@v0` / `sm_90a`); any `a100@v0` session refuses the pass.
- Guarded `wgmma` kernels exclude subnormal operands as well as large magnitudes in their runtime guard; guard-free convolution variants (`conv-premised*`, `conv-pingpong*`) rely on `v2` contract premises.
- `k_unroll` is accepted by the Python parameter mapper for forward compatibility, but the current Coq gate (`wg_requestb`) accepts only a single integer `[grid]`.

**Raises**
- `Rejected(code="template_refused")` — Non-`h100@v0` target (missing `wgmma`/TMA/`mbarrier`), non-serial stage, `grid` out of `[1, 65535]`, unknown `variant`, extra integers, outer loop already annotated, or source/TMA-stride mismatch.
- `Rejected(code="policy_not_allowed")` — Requested `policy` is not in `allowed_policies`.
- `Rejected(code="invalid_params")` / `Rejected(code="unknown_stage")` — Unsupported keyword arguments or missing stage ID.
