---
name: sequence.readonly.swap
kind: pass
version: 1
category: sequence
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, bf16, fp16, i32]
---

### `sequence.readonly.swap` (v1)

```python
session.lower(
    stage,
    "sequence.readonly.swap",
    at=pair_path,
)
```

Exchanges two adjacent independent read-only primitives (scalar integer operations, floating-point operations, or `memref.load` operations) without altering SSA identifiers, operation attributes, or arithmetic order. Preserves the `exact` numerical relation, pointwise SSA environment agreement, and complete final byte memory at the same execution budget.

**Parameters**
- **`stage`** (`str`) — Stage identifier of a checked serial stage or a compiler-owned stage (`owned_schedule_rule` with `load_only=false`; refused on non-owned launched stages).
- **`at`** (`Sequence[int]`) — Decoded instruction path selecting the **first** instruction of the adjacent pair (e.g. `[1]` swaps positions 1 and 2; `[2, 1]` swaps inside the `scf.for` at position 2). Existing transport nodes contribute their decoded scalar expansion lengths; sites inside transport nodes are rejected.
- **`integers` / `strings`** — Must be omitted or empty (`[]`).

**Returns**
- `Session` with `stage` in state `"lowered"`, policy `exact`, and the two adjacent read-only instructions exchanged while preserving universal admission.

**Input -> Output IR**
```mlir
// Input (independent floating-point op and index calculation at pair [0])
%sq   = arith.mulf %val, %val : f16           // site [0]
%slot = arith.addi %base, %lane : index
%s    = memref.load %scales[%slot] : memref<16xf16>

// Output (%slot moved ahead so memory.load.hoist can now hoist %s across %sq)
%slot = arith.addi %base, %lane : index
%sq   = arith.mulf %val, %val : f16
%s    = memref.load %scales[%slot] : memref<16xf16>
```

**Notes**
- Unlike `memory.load.hoist`, the second instruction need not be a `memref.load`; both instructions may be any combination of scalar integer ops, floating ops, or loads.
- Requires distinct result SSA identifiers and mutual operand independence; no allocation-separation clause is needed because neither instruction writes memory.
- Cannot include a `memref.store` in the swapped pair or cross loop/branch boundaries. For multi-step schedules on serial stages, prefer `sequence.schedule` to pay universal admission once.

**Raises**
- `Rejected(code="pass_rejected")` — Either instruction is a store or unsupported op, operand dependency or duplicate result ID exists, site crosses a control boundary or lies inside a transport node, or stage is a non-owned launched stage.
- `Rejected(code="ambiguous_target")` / `Rejected(code="unknown_target")` — `at` omitted with multiple candidates or names an unknown label.
- `Rejected(code="unknown_stage")` — `stage` does not exist in the session.
