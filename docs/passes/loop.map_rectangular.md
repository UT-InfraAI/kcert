---
name: loop.map_rectangular
kind: pass
version: 1
category: loop
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, fp16, i32]
---

### `loop.map_rectangular` (v1)

```python
session.lower(stage, "loop.map_rectangular", *, at=None, integers=[grid_x, block_x])
```

Maps a 2D serial loop nest with readonly row setup onto a 1D GPU launch: outer rows map to blocks (`block_id.x`, stride `grid_dim.x`) and inner columns map to threads (`thread_id.x`, stride `block_dim.x`). Preserves exact bitwise caller-memory semantics (`bitwise/v1`).

**Parameters**
- **`stage`** (`str`) — ID of a serial (unlowered) stage in the session.
- **`at`** (`str | Sequence[int] | None`) — Target outer `scf.for` label or top-level instruction path `[site]`.
- **`integers`** (`list[int]`) — Exactly two positive signed 32-bit integers `[grid_x, block_x]` within target launch limits (`1 <= block_x <= 1024`, `grid_y = grid_z = block_y = block_z = 1`).

**Returns**
- `Session` with `stage` transitioned from `serial` to `lowered` (`CompleteLaunchParticipants`, `grid=(grid_x, 1, 1)`, `block=(block_x, 1, 1)`, `dynamic_smem=0`), retaining policy `exact` (`bitwise/v1`).

**Input -> Output IR**
```mlir
// Input (serial zero-based unit-step row/column loops with readonly row setup)
scf.for %i = %c0 to %rows step %c1 {
  %scale = memref.load %a[%i] : memref<Rxf32>
  %row = arith.muli %i, %pitch : index
  scf.for %j = %c0 to %pitch step %c1 {
    %k = arith.addi %row, %j : index
    %y = arith.mulf %scale, (memref.load %b[%k]) : f32
    memref.store %y, %c[%k] : memref<Nx f32>
  }
}

// Output (blocks stride rows, threads stride columns; row setup repeated per thread)
scf.for %i = %bid_x to %rows step %gdim_x {
  %scale = memref.load %a[%i] : memref<Rxf32>
  %row = arith.muli %i, %pitch : index
  scf.for %j = %tid_x to %pitch step %bdim_x { /* original element body */ }
}
```

**Notes**
- Both loops must share their zero lower-bound and unit-step constants, have no loop-carried values or results, and use a source-derived positive constant pitch with row-major element addressing `i * pitch + j`.
- Caller contract must supply an upper bound on `%rows`, initialized reads, output write permissions, and separation for any access pair containing a write.
- Each thread in a block independently executes the readonly row setup; consecutive threads access consecutive columns for coalesced global memory transactions.
- Uses symbolic complete-launch admission without enumerating threads, scaling cleanly to large grids.

**Raises**
- `Rejected(code="invalid_params")` — Wrong parameter keys or non-integer values.
- `Rejected(code="ambiguous_target" | "unknown_target")` — `at=None` matches multiple loops, or unknown label.
- `Rejected(code="premise_missing")` — Stage already launched, non-constant pitch, writable row setup, carried values/reductions, missing separation or row bound, or launch dimensions outside target limits.
