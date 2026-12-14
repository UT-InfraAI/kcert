---
name: contraction.ordered_fp32_conv_tail
kind: pass
version: 1
category: contraction
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32]
---

### `contraction.ordered_fp32_conv_tail` (v1)

```python
session.lower(stage, "contraction.ordered_fp32_conv_tail", tile=[BM, BN, BK, WM, WN, LM, blocks])
```

Lowers a strict ordered FP32 2D/3D convolution with any non-empty straight-line affine scalar epilogue (strict Binary32 operations and declared software unary approximations, with zero hardware-approximation premises) onto the implicit-GEMM tiled convolution kernel. Preserves bitwise-exact Binary32 semantics with no device numerical premise.

**Parameters**
- **`stage`** (`str`) — Stage ID of an unlaunched (`serial`) strict 2D/3D convolution (unit stride/dilation, no padding, FMA fold) with a non-empty straight-line tail between the fold and its single store `out[obase + column] = value`.
- **`tile`** (`Sequence[int]`, 7 ints `[BM, BN, BK, WM, WN, LM, blocks]`) — Same block/warp/lane tile, occupancy hint (`1 <= blocks <= 32`), thread count (`32 <= NT <= 1024`), cooperative-load divisibility, and 48 KiB (`49152` B) static shared-memory constraints as `contraction.ordered_fp32_tiles` over the implicit `[rows x OP x TERMS]` GEMM. No string parameters are accepted.

**Returns**
- `Session` with `stage` marked `"lowered"`, policy `"exact"`, and launch shape `grid = (tiles_m * tiles_n, 1, 1)`, `block = (NT, 1, 1)`.

**Input -> Output IR**
```mlir
// Input (strict 2D/3D conv + general affine straight-line scalar epilogue)
scf.for %r = %c0 to %rows step %c1 {
  scf.for %op = %c0 to %OP step %c1 {
    %dot = scf.for %t = %c0 to %TERMS step %c1 iter_args(%s = %f0) -> (f32) { ... }
    // affine index ops (addi, muli, divui, remui) over column/row/channel,
    // read-only FP32 view loads, strict Binary32 ops, cmpf/select,
    // and declared software unary ops (no hardware-approx ops)
    memref.store %val, %out[%obase_plus_op] : memref<?xf32>
  }
}

// Output (mapped output-fold stage -> tiled implicit-GEMM conv with fused tail)
// Evaluates the exact source epilogue in registers per active output before storing.
```

**Notes**
- Generalizes `contraction.ordered_fp32_conv_epilogue`: supports both trailing and fused-leading `out_index = obase + column` placement, affine index projections (`addi`, `muli`, `divui`, `remui`) from `{column, row, channel}` and root index constants, and loads from read-only FP32 caller views separated from the output.
- Admitted floating ops: strict Binary32 nearest-even `addf`, `subf`, `mulf`, `divf`, `math.fma`, `cmpf`, `select`, and declared software unary ops (`fp32-exp-approx/v1`, `fp32-exp-software/v2`, `fp32-log-approx/v1`, `fp32-log1p-approx/v1`, `fp32-erf-approx/v1`). Hardware-approximate ops (`fp32-exp-hw/v1`, `fp32-div-hw/v1`, `tanh.approx.f32`, `rsqrt.approx.f32`) are rejected (`ep_no_hardwareb`).
- Re-verifies native module selection against the immutable origin at pass application time.

**Raises**
- `Rejected(code="unknown_stage")` — `stage` is not in the session.
- `Rejected(code="invalid_params")` — Unknown keyword arguments or malformed parameter types.
- `Rejected(code="template_refused")` — Stage is already launched, tail is empty or contains hardware-approximate/unsupported ops, epilogue views alias the output, string parameters are non-empty, or tile/shared-memory/contract checks fail.
