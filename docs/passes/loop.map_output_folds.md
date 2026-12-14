---
name: loop.map_output_folds
kind: pass
version: 1
category: loop
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, fp16, bf16, i32]
---

### `loop.map_output_folds` (v1)

```python
session.lower(stage, "loop.map_output_folds", *, at=None, groups=..., block=...)
# or: session.lower(stage, "loop.map_output_folds", *, at=None, integers=[grid_x, block_x])
```

Maps two independent serial output loops (batch/row to blocks, column to threads) while keeping each output's inner serial reduction fold(s) intact in original order. Preserves exact bitwise floating-point and integer semantics (`bitwise/v1`).

**Parameters**
- **`stage`** (`str`) — ID of a serial (unlowered) stage in the session.
- **`at`** (`str | Sequence[int] | None`) — Target outer output `scf.for` label or top-level path `[site]`.
- **`groups`** (`int`) — Positive signed 32-bit `grid_dim.x` within target launch limits (`grid_y = grid_z = 1`).
- **`block`** (`int`) — Positive signed 32-bit `block_dim.x` within target launch limits (`1 <= block <= 1024`, `block_y = block_z = 1`).

**Returns**
- `Session` with `stage` transitioned from `serial` to `lowered` (`CompleteLaunchParticipants`, `grid=(groups, 1, 1)`, `block=(block, 1, 1)`, `dynamic_smem=0`), retaining policy `exact` (`bitwise/v1`).

**Input -> Output IR**
```mlir
// Input (serial outer/inner output loops with readonly inner fold)
scf.for %b = %c0 to %batches step %c1 {
  %out_base = arith.muli %b, %cols : index
  scf.for %c = %c0 to %cols step %c1 {
    %acc = scf.for %r = %r0 to %rows step %c1 iter_args(%v = %init) -> (f32) { ... }
    memref.store %acc, %out[arith.addi %out_base, %c] : memref<Nxf32>
  }
}

// Output (blocks stride outer loop, threads stride columns; inner fold unchanged)
scf.for %b = %bid_x to %batches step %gdim_x {
  %out_base = arith.muli %b, %cols : index
  scf.for %c = %tid_x to %cols step %bdim_x {
    %acc = scf.for %r = %r0 to %rows step %c1 iter_args(%v = %init) -> (f32) { ... }
    memref.store %acc, %out[arith.addi %out_base, %c] : memref<Nxf32>
  }
}
```

**Notes**
- Outer and inner output loops must be zero-based unit-step with readonly row setup; nested folds must be strictly readonly with no barriers or GPU-coordinate dependencies.
- Stores outside folds must target checked row-major addresses `b * cols + c`. An output buffer may also be read once before its store at the exact same affine index in the straight-line epilogue after the last fold (in-place update, e.g., running stats).
- Preserves existing bounded `loop.unroll_hint` annotations (`count` 2..64) on the outer, inner, or fold loops; apply `loop.unroll_hint` or `loop.tile_serial` before mapping.
- When `batches` is small and `cols` is large, prefer `loop.map_output_folds_tiled` to spread columns across multiple blocks per batch.

**Raises**
- `Rejected(code="invalid_params")` — Missing or unexpected parameters.
- `Rejected(code="ambiguous_target" | "unknown_target")` — Unresolved or ambiguous loop target.
- `Rejected(code="premise_missing")` — Stage already launched, stores inside folds, non-row-major store address, missing caller separation, invalid attributes, or launch dimensions outside target limits.
