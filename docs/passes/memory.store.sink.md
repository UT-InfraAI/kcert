---
name: memory.store.sink
kind: pass
version: 1
category: memory
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, bf16, fp16, i32]
---

### `memory.store.sink` (v1)

```python
session.lower(
    stage,
    "memory.store.sink",
    at=site_path,
)
```

Moves a single `memref.store` one position to the right across an immediately following pure scalar primitive or a `memref.load` through a contract-separated caller parameter view. Preserves the `exact` numerical relation, identical SSA values, and complete final byte memory across all admitted callers.

**Parameters**
- **`stage`** (`str`) — Stage identifier of a checked serial stage (refused on launched or owned stages).
- **`at`** (`Sequence[int]`) — Decoded instruction path selecting the `memref.store` before the move (e.g. `[1]` at top level or `[2, 1]` for instruction 1 inside the `scf.for` at position 2). Existing transport nodes count by their decoded scalar expansion lengths (e.g. 22 for an FP16 packet); sites inside a transport node are rejected.
- **`integers` / `strings`** — Must be omitted or empty (`[]`).

**Returns**
- `Session` with `stage` in state `"lowered"`, policy `exact`, and the selected store swapped with its immediate successor while preserving universal serial admission.

**Input -> Output IR**
```mlir
// Input (serial stage; contract separates %b and %out)
%left  = memref.load %a[%i] : memref<8xf16>
memref.store %left, %out[%i] : memref<8xf16>    // site [1]
%right = memref.load %b[%i] : memref<8xf16>

// Output
%left  = memref.load %a[%i] : memref<8xf16>
%right = memref.load %b[%i] : memref<8xf16>
memref.store %left, %out[%i] : memref<8xf16>    // now at site [2]
```

**Notes**
- Crossing a pure scalar integer, floating-point, or GPU-identity primitive requires no allocation-separation clause; crossing a `memref.load` requires both views to be direct function parameter views with an explicit contract separation clause (`separations`, in either order). A concrete witness with disjoint buffers does not substitute for the contract clause.
- Refuses crossing another `memref.store`, a loop, a branch, a barrier, a transport node, or a derived view/cast.
- Each call shifts the store right by one decoded position; update `at` between consecutive moves, or combine multiple moves into one `sequence.schedule` pass to run universal admission once.

**Raises**
- `Rejected(code="pass_rejected")` — Stage is not serial, site does not point to a store, successor is not an admissible pure primitive or separated parameter-view load, or site falls inside a transport node.
- `Rejected(code="ambiguous_target")` / `Rejected(code="unknown_target")` — `at` omitted with multiple candidates or names an unknown label.
- `Rejected(code="unknown_stage")` — `stage` does not exist in the session.
