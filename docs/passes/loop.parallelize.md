---
name: loop.parallelize
kind: pass
version: 1
category: loop
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, fp16, bf16, i32]
---

### `loop.parallelize` (v1)

```python
session.lower(stage, "loop.parallelize", *, at=None, grid=..., block=...)
# or: session.lower(stage, "loop.parallelize", *, at=None, integers=[grid_x, block_x])
```

Distributes a flat, independent serial elementwise loop across a 1D GPU grid-stride launch. Preserves exact bitwise caller-memory semantics (`bitwise/v1`) and termination over the entire admitted contract domain.

**Parameters**
- **`stage`** (`str`) — ID of a serial (unlowered) stage in the session.
- **`at`** (`str | Sequence[int] | None`) — Target top-level `scf.for` loop label or instruction path `[site]`. When `None`, auto-resolves if the stage has exactly one loop.
- **`grid`** (`int`) — Positive signed 32-bit `grid_dim.x` within target launch limits (`grid_dim.y = grid_dim.z = 1`).
- **`block`** (`int`) — Positive signed 32-bit `block_dim.x` within target launch limits (`1 <= block <= 1024`, `block_dim.y = block_dim.z = 1`).

**Returns**
- `Session` with `stage` transitioned from `serial` to `lowered` (`CompleteLaunchParticipants`, `grid=(grid, 1, 1)`, `block=(block, 1, 1)`, `dynamic_smem=0`), retaining policy `exact` (`bitwise/v1`).

**Input -> Output IR**
```mlir
// Input (serial, 1x1 launch; constant-only prefix, unit-step loop before gpu.return)
scf.for %i = %c0 to %n step %c1 {
  %x = memref.load %in[%i] : memref<Nxf32>
  %y = arith.select %cond, %c0f, %x : f32
  memref.store %y, %out[%i] : memref<Nxf32>
}

// Output (1D grid-stride launch; 7 mapping instructions inserted before loop)
%owner  = arith.addi (arith.muli (gpu.block_id x), (gpu.block_dim x)), (gpu.thread_id x) : index
%stride = arith.muli (gpu.grid_dim x), (gpu.block_dim x) : index
scf.for %i = %owner to %n step %stride {
  %x = memref.load %in[%i] : memref<Nxf32>
  %y = arith.select %cond, %c0f, %x : f32
  memref.store %y, %out[%i] : memref<Nxf32>
}
```

**Notes**
- Requires a constant-only prefix, a zero-based unit-step `scf.for` as the final op before empty `gpu.return`, no carried values, and a straight primitive body (plus optional guarded software unary `scf.if`).
- Writes must use the direct induction variable on rank-one identity-layout global views; readonly loads may use broadcast or computed indices when caller separation excludes read/write conflicts.
- Inserts 7 instructions before the loop, shifting raw top-level path `[s]` to `[s + 7]` while preserving `{kcert.id}` loop labels.
- Prerequisite for `loop.vectorize`; cannot be applied a second time to an already launched stage.

**Raises**
- `Rejected(code="invalid_params")` — Missing `grid`/`block` or unknown keyword arguments.
- `Rejected(code="ambiguous_target" | "unknown_target")` — `at=None` matches multiple loops, or label not found.
- `Rejected(code="premise_missing")` — Stage already launched, non-unit step, carried values, nested loops, missing caller separation, or launch dimensions outside target limits.
