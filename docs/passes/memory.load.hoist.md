---
name: memory.load.hoist
kind: pass
version: 1
category: memory
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, bf16, fp16, i32]
---

### `memory.load.hoist` (v1)

```python
session.lower(
    stage,
    "memory.load.hoist",
    at=pair_path,
)
```

Moves a `memref.load` one position to the left across an immediately preceding independent scalar integer/floating primitive or `memref.load`. Preserves the `exact` numerical relation, identical SSA result bindings, and complete final byte memory at the same execution budget.

**Parameters**
- **`stage`** (`str`) — Stage identifier of a checked serial stage or a compiler-owned stage (`owned_schedule_rule` with `load_only=true`; refused on non-owned launched stages).
- **`at`** (`Sequence[int]`) — Decoded instruction path selecting the **first** instruction of the adjacent pair whose second instruction is a `memref.load` (e.g. `[1]` swaps positions 1 and 2; `[2, 1]` swaps inside the loop at position 2). Existing transport nodes contribute their decoded scalar expansion lengths; sites inside transport nodes are rejected.
- **`integers` / `strings`** — Must be omitted or empty (`[]`).

**Returns**
- `Session` with `stage` in state `"lowered"`, policy `exact`, and the load hoisted one position left while preserving SSA identifiers and admission.

**Input -> Output IR**
```mlir
// Input (pair at [1]: arith.mulf followed by independent memref.load)
%val   = memref.load %in[%i] : memref<8xf16>
%sq    = arith.mulf %val, %val : f16            // site [1]
%scale = memref.load %scales[%i] : memref<8xf16>

// Output
%val   = memref.load %in[%i] : memref<8xf16>
%scale = memref.load %scales[%i] : memref<8xf16>
%sq    = arith.mulf %val, %val : f16
```

**Notes**
- Requires distinct result SSA identifiers and mutual operand independence (neither instruction's operands may reference the other's result).
- Because both instructions are read-only, no allocation-separation contract clause is needed — overlapping or aliased views remain valid.
- Cannot swap with a `memref.store` or cross loop/branch boundaries; to move an index computation before hoisting its load, precede with `sequence.readonly.swap`, or batch multiple moves in `sequence.schedule` on serial stages.

**Raises**
- `Rejected(code="pass_rejected")` — Second instruction is not a `memref.load`, first instruction is not an admissible scalar arithmetic/load op, operand dependency or duplicate result ID exists, site is inside a transport node, or stage is a non-owned launched stage.
- `Rejected(code="ambiguous_target")` / `Rejected(code="unknown_target")` — `at` omitted with multiple candidates or names an unknown label.
- `Rejected(code="unknown_stage")` — `stage` does not exist in the session.
