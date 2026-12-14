---
name: contraction.ordered_fp32_conv
kind: pass
version: 1
category: contraction
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32]
---

### `contraction.ordered_fp32_conv` (v1)

```python
session.lower(stage, "contraction.ordered_fp32_conv", tile=[BM, BN, BK, WM, WN, LM, blocks])
```

Lowers an exact FP32 convolution or layout-transform stage onto a 1D grid of thread blocks via `loop.map_output_folds`, dispatching by integer-parameter arity to one of four native kernels: implicit-GEMM 2D/3D convolution (7 ints), sub-pixel phase transposed convolution (5 ints), explicit Winograd F(2x2, 3x3) (3 ints), or tiled transpose (2 ints). Preserves bitwise-exact Binary32 results with no device numerical premise.

**Parameters**
- **`stage`** (`str`) — Stage ID of an unlaunched (`serial`) stage matching one of the four checked templates below.
- **`tile`** / **`integers`** (`Sequence[int]`, 7, 5, 3, or 2 ints; no string params) — Disjoint launch specifications:
  - **Implicit-GEMM 2D/3D conv (7 ints `[BM, BN, BK, WM, WN, LM, blocks]`)** — Unit stride/dilation, no padding/bias, FMA fold; same tile, thread-count (`32 <= NT <= 1024`), cooperative-load, and 48 KiB shared-memory bounds as `contraction.ordered_fp32_tiles` over the implicit `[rows x OP x TERMS]` GEMM.
  - **Phase transposed conv (5 ints `[MB, C, TR, NT, GRID]`)** — Strict gather form of grouped, strided, padded 1D–3D transposed convolution; `1 <= MB <= 64`, `1 <= C, TR, NT <= 1024`, `1 <= GRID <= 65535`, `NT % C == 0`, `slots % NT == 0`, `MB * (slots // NT) <= 64`.
  - **Explicit Winograd (3 ints `[TR, GROUPS, GRID]`)** — Checked Winograd F(2x2, 3x3) source (`OC == 32`, `IC % 8 == 0`, even `H`, `W % 4 == 0`); `GROUPS == 1`, `32 % TR == 0`, `(32 // TR) % 2 == 0`, `1 <= GRID <= 65535`; uses `256` threads/block.
  - **Tiled transpose (2 ints `[TP, GRID]`)** — Exact or activated transpose source; `32 <= TP <= 256`, `TP % 32 == 0`, `1 <= GRID <= 65535`; `C % 8 == 0`, `P % TP == 0`, `(TP * C) % 1024 == 0`, `4 * C * (TP + 1) <= 49152`; uses `256` threads/block.

**Returns**
- `Session` with `stage` marked `"lowered"`, policy `"exact"`, and the mode's `(grid, 1, 1)` and `(block, 1, 1)` launch shape.

**Input -> Output IR**
```mlir
// Input (e.g., strict 2D/3D convolution with FMA fold in source order)
scf.for %r = %c0 to %rows step %c1 {           // batch * OC
  scf.for %op = %c0 to %OP step %c1 {          // output spatial positions
    %acc = scf.for %t = %c0 to %TERMS step %c1 iter_args(%s = %f0) -> (f32) {
      %next = math.fma %in_val, %w_val, %s : f32
      scf.yield %next : f32
    }
    memref.store %acc, %out[%idx] : memref<?xf32>
  }
}

// Output (mapped output-fold stage -> mode-specific exact native kernel)
// Implicit-GEMM: grid = tiles_m * tiles_n, block = NT; shared/register-tiled
// with on-the-fly im2col address calculation and exact ascending term order.
```

**Notes**
- All four modes require 64-bit contract indexing, a positive caller upper bound on `rows`, and static shared memory within `49152` bytes (48 KiB) on `a100@v0` and `h100@v0`.
- Does not accept `variant` or string parameters; for convolutions with a fused post-fold epilogue, use `contraction.ordered_fp32_conv_epilogue` or `contraction.ordered_fp32_conv_tail`.

**Raises**
- `Rejected(code="unknown_stage")` — `stage` is not in the session.
- `Rejected(code="invalid_params")` — Unknown keyword arguments or malformed parameter types.
- `Rejected(code="template_refused")` — Stage is already launched, integer arity is not 2/3/5/7, source does not match the template for that arity, or tile/launch/shared-memory/contract checks fail.
