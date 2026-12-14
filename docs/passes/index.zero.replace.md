---
name: index.zero.replace
kind: pass
version: 1
category: index
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, bf16, fp16, i32]
---

### `index.zero.replace` (v1)

```python
session.lower(
    stage,
    "index.zero.replace",
    at=memory_op_path,
    integers=[existing_base_id],
)
```

Replaces the index operand of one rank-one `memref.load` or `memref.store` from a source-derived `base + 0` SSA result directly with `base`, retaining the original constant/addition definitions, memory view, and instruction count. Preserves the `exact` numerical relation, poison semantics, and complete final byte memory at the same execution budget.

**Parameters**
- **`stage`** (`str`) — Stage identifier of a checked serial stage (refused on launched stages).
- **`at`** (`Sequence[int]`) — Decoded instruction path selecting the rank-one `memref.load` or `memref.store` (e.g. `[2]` at top level or `[2, 1]` inside a nested `scf.for`). Existing transport nodes count by their decoded scalar expansion lengths; sites inside transport nodes are rejected.
- **`integers`** (`list[int]`) — Single-element list `[existing_base_id]` (`existing_base_id >= 0`), the normalized SSA identity of `base` (not the textual MLIR name).
- **`strings`** — Must be omitted or empty (`[]`).

**Returns**
- `Session` with `stage` in state `"lowered"`, policy `exact`, unchanged instruction count and decoded paths, and the selected memory op indexing directly by `existing_base_id`.

**Input -> Output IR**
```mlir
// Input (serial stage; %offset = %base + 0 with absent/false overflow flags)
%zero   = arith.constant 0 : index
%offset = arith.addi %base, %zero : index
%val    = memref.load %input[%offset] : memref<32xf16>   // site [2]

// Output (%zero and %offset remain defined; load uses %base directly)
%zero   = arith.constant 0 : index
%offset = arith.addi %base, %zero : index
%val    = memref.load %input[%base] : memref<32xf16>
```

**Notes**
- The checker derives zero/alias facts strictly from successful source `arith.constant 0 : index` and `arith.addi %base, %zero` (zero as the **second** operand, with absent or both-false overflow flags) in the enclosing prefix; a concrete witness value cannot supply this premise. If the operands are reversed (`0 + base`), run `integer.add.swap` first.
- Supports scalar integer/floating, load, and store prefixes and descent through selected `scf.for` loops; refuses unrelated loops in the prefix and branch descent.
- Typically used to normalize lane 0 of a collected 8-lane memory group before `index.lanes.rematerialize` and `memory.fp16.pack`.

**Raises**
- `Rejected(code="pass_rejected")` — Stage is launched, site is not a rank-one `memref.load`/`memref.store` or is inside a transport node, `base + 0` fact cannot be derived from source prefix, unrelated loop/branch is encountered, or `integers`/`strings` are malformed.
- `Rejected(code="ambiguous_target")` / `Rejected(code="unknown_target")` — `at` omitted with multiple candidates or names an unknown label.
- `Rejected(code="unknown_stage")` — `stage` does not exist in the session.
