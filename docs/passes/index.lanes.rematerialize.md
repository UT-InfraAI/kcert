---
name: index.lanes.rematerialize
kind: pass
version: 1
category: index
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, bf16, fp16, i32]
---

### `index.lanes.rematerialize` (v1)

```python
session.lower(
    stage,
    "index.lanes.rematerialize",
    at=group_path,
    integers=[base_id, fresh_base, 8],
)
```

Inserts seven fresh `arith.constant` index literals (`1..7`) and seven fresh `arith.addi` instructions immediately before eight adjacent rank-one scalar memory operations and rebinds lanes `1..7` to the canonical fresh indices while retaining all prior definitions. Preserves the `exact` numerical relation, identical memory results/views/stored values, and complete final byte memory (with execution budget increased by 14).

**Parameters**
- **`stage`** (`str`) — Stage identifier of a checked serial stage (refused on launched stages).
- **`at`** (`Sequence[int]`) — Decoded instruction path pointing to the first of eight adjacent rank-one scalar `memref.load` or `memref.store` operations (top-level or nested inside `scf.for`). Existing transport nodes count by their decoded scalar expansion lengths; sites inside transport nodes are rejected.
- **`integers`** (`list[int]`) — Three-element list `[base_id, fresh_base, 8]`:
  - `base_id`: normalized SSA identity of the shared base index used by lane 0.
  - `fresh_base`: starting SSA identity strictly above every SSA identity in the current decoded source (including function parameters and nested region arguments); allocates 14 consecutive IDs `fresh_base .. fresh_base + 13`.
  - `8`: lane count (must be `8`).
- **`strings`** — Must be omitted or empty (`[]`).

**Returns**
- `Session` with `stage` in state `"lowered"`, policy `exact`, 14 canonical index primitives inserted at `group_path`, and lanes `1..7` rebound to `fresh_base + 7 .. fresh_base + 13`.

**Input -> Output IR**
```mlir
// Input (8 adjacent rank-one loads/stores at group_path; source computed base+1..base+7 earlier)
%v0 = memref.load %in[%base] : memref<32xf16>
%v1 = memref.load %in[%old_lane1] : memref<32xf16>   // ... lanes 2..7

// Output (14 fresh canonical index ops inserted at group_path; explicit false overflow flags)
%c1 = arith.constant 1 : index                       // IDs fresh_base .. fresh_base+6
%l1 = arith.addi %base, %c1 : index                  // IDs fresh_base+7 .. fresh_base+13
%v0 = memref.load %in[%base] : memref<32xf16>
%v1 = memref.load %in[%l1] : memref<32xf16>          // ... lanes 2..7
```

**Notes**
- **Site shift**: Inserting 14 primitives shifts every subsequent decoded path in the same body by `+14` (e.g. a second group at 85 moves to 99).
- **Multi-group ordering**: When multiple groups share outer constants, normalize **later** sites before earlier ones — the replay checker matches the most recent source definition of each constant, so rematerializing an earlier site first can shadow the constant ID used by an older addition.
- Directly produces the 22-primitive canonical group consumed by `memory.fp16.pack` at the same `group_path`; precede with `index.zero.replace` if lane 0 indexes `base + 0`.

**Raises**
- `Rejected(code="pass_rejected")` — Stage is launched, `integers` is not `[base_id, fresh_base, 8]`, `fresh_base` is not strictly above all source/parameter IDs, source prefix lacks matching completed expressions, unrelated loop/branch is in prefix, or site is inside a transport node.
- `Rejected(code="ambiguous_target")` / `Rejected(code="unknown_target")` — `at` omitted with multiple candidates or names an unknown label.
- `Rejected(code="unknown_stage")` — `stage` does not exist in the session.
