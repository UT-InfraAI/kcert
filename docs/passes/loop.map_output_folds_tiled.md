---
name: loop.map_output_folds_tiled
kind: pass
version: 1
category: loop
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, fp16, bf16, i32]
---

### `loop.map_output_folds_tiled` (v1)

```python
session.lower(stage, "loop.map_output_folds_tiled", *, at=None, groups=..., block=..., tiles=...)
# or: session.lower(stage, "loop.map_output_folds_tiled", *, at=None, integers=[groups, block, tiles], strings=[mode])
```

Partitions independent output columns across multiple blocks per batch group (`tiles` adjacent blocks per batch) while retaining each output's exact serial fold order (`bitwise/v1`).

**Parameters**
- **`stage`** (`str`) — ID of a serial (unlowered) stage in the session.
- **`at`** (`str | Sequence[int] | None`) — Target outer output `scf.for` label or top-level path `[site]`.
- **`groups`** (`int`) — Positive number of batch groups; physical `grid_dim.x = groups * tiles` must fit target launch limits.
- **`block`** (`int`) — Positive `block_dim.x` within target limits (`1 <= block <= 1024`).
- **`tiles`** (`int`) — Positive number of column-tile blocks per batch group.
- **`strings`** (`list[str]`, optional) — Launch-dimension specialization mode: `[]` (dynamic, default), `["static_launch"]`, `["static_grid"]`, or `["static_block"]`.

**Returns**
- `Session` with `stage` transitioned from `serial` to `lowered` (`CompleteLaunchParticipants`, `grid=(groups * tiles, 1, 1)`, `block=(block, 1, 1)`, `dynamic_smem=0`), retaining policy `exact` (`bitwise/v1`).

**Input -> Output IR**
```mlir
// Input (serial output loops with readonly fold; stores at (S*P)*row + k*P + col, 0 <= k < S)
scf.for %b = %c0 to %batches step %c1 {
  scf.for %c = %c0 to %P step %c1 {
    %acc = scf.for %r = %r0 to %rows step %c1 iter_args(%v = %init) -> (f32) { ... }
    memref.store %acc, %out[%idx] : memref<Nxf32>
  }
}

// Output (2D virtual partitioning over 1D grid of groups * tiles blocks)
%b_owner  = arith.divui %bid_x, %tiles : index     // stride = gdim_x / tiles
%c_owner  = arith.addi (arith.muli (arith.remui %bid_x, %tiles), %bdim_x), %tid_x
%c_stride = arith.muli %bdim_x, %tiles : index
scf.for %b = %b_owner to %batches step %b_stride {
  scf.for %c = %c_owner to %P step %c_stride { /* retained folds and strided stores */ }
}
```

**Notes**
- Supports multiple stores per owner at strided addresses `(S * P) * row + k * P + col` (`0 <= k < S`, constant `k` and `P`), generalizing row-major (`S = 1, k = 0`) to broadcast-back norms and feature-strided outputs. Also permits same-index in-place epilogue updates.
- Static modes (`"static_launch"`, `"static_grid"`, `"static_block"`) replace `gpu.grid_dim` and/or `gpu.block_dim` queries with checked literals, enabling constant-folded index arithmetic in LLVM.
- Retains bounded `loop.unroll_hint` annotations (2..64) on output and fold loops.
- Choosing `tiles > 1` increases SM occupancy when `batches` is smaller than the GPU's SM count and `P` is wide.

**Raises**
- `Rejected(code="invalid_params")` — Missing/extra parameters or non-integer values.
- `Rejected(code="ambiguous_target" | "unknown_target")` — Unresolved or ambiguous loop target.
- `Rejected(code="premise_missing")` — Stage already launched, unknown/combined mode string, non-positive geometry, `groups * tiles` or stride overflow, mixed/unaligned strided store coefficients, or missing caller separation.
