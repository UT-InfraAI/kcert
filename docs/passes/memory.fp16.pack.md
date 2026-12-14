---
name: memory.fp16.pack
kind: pass
version: 1
category: memory
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp16, bf16]
---

### `memory.fp16.pack` (v1)

```python
session.lower(
    stage,
    "memory.fp16.pack",
    at=group_path,
    integers=[8],
)
```

Replaces one canonical 22-primitive adjacent scalar `f16` or `bf16` load or store group on a static rank-one identity global view with a checked 8-lane packet node emitting a guarded 16-byte vector transfer with scalar fallback. Preserves the `exact` numerical relation bit-for-bit (including NaN payloads, signed zeros, and subnormals) and retains the exact 22-primitive decoded expansion.

**Parameters**
- **`stage`** (`str`) — Stage identifier of a checked serial stage (including sites nested inside bounded `scf.for` loops; refused on already launched stages).
- **`at`** (`Sequence[int]`) — Decoded instruction path pointing to the first primitive of the 22-instruction canonical group: 7 `arith.constant` index literals `1..7`, 7 `arith.addi` (with explicit empty overflow flags) adding each constant to a shared base index, and 8 `memref.load` or 8 `memref.store` operations of the same format (`f16` or `bf16`) in increasing lane order (`base`, `base+1`, ..., `base+7`) with consecutive fresh result IDs on the 14 index ops.
- **`integers`** (`list[int]`) — Must be `[8]` (packet width in lanes).
- **`strings`** — Must be omitted or empty (`[]`).

**Returns**
- `Session` with `stage` in state `"lowered"`, policy `exact`, unchanged decoded instruction positions (the packet counts as 22 scalar instructions), and the 22-primitive group replaced by a `NormalizedPacketDo` node.

**Input -> Output IR**
```mlir
// Input (22 consecutive primitives at group_path on memref<Nxf16> or memref<Nxbf16>)
%c1 = arith.constant 1 : index   // ... %c2 .. %c7
%i1 = arith.addi %base, %c1 : index  // ... %i2 .. %i7
%v0 = memref.load %buf[%base] : memref<Nxf16>
%v1 = memref.load %buf[%i1] : memref<Nxf16>   // ... %v2 .. %v7

// Output (guarded 16-byte transport with 8-lane scalar fallback)
// Checks 16-byte runtime address alignment; emits 16-byte load/store when aligned,
// otherwise executes the original 8 scalar accesses (caller contract may stay 2-byte aligned).
```

**Notes**
- Because a packed node retains its 22-instruction decoded expansion length, packing does **not** shift subsequent decoded paths; targeting a path inside an existing packet is rejected.
- To prepare non-canonical scalar groups before packing, collect adjacent accesses with `sequence.schedule` (or `memory.store.sink` / `memory.load.hoist`), eliminate `base + 0` with `index.zero.replace`, and synthesize the 14 canonical index ops with `index.lanes.rematerialize`.
- For non-canonical or interleaved read-only 8-lane loads (including on owned stages), use `memory.fp16.vector_load` instead.

**Raises**
- `Rejected(code="pass_rejected")` — Stage is launched, `integers != [8]`, group does not match the exact 22-primitive canonical shape (wrong view/layout/overflow flags/fresh IDs), or site lies inside an existing packet.
- `Rejected(code="ambiguous_target")` / `Rejected(code="unknown_target")` — `at` omitted with multiple candidates or names an unknown label.
- `Rejected(code="unknown_stage")` — `stage` does not exist in the session.
