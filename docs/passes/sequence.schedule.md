---
name: sequence.schedule
kind: pass
version: 1
category: sequence
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, bf16, fp16, i32]
---

### `sequence.schedule` (v1)

```python
session.lower(
    stage,
    "sequence.schedule",
    at=body_prefix_path,
    integers=[pos_0, pos_1, ...],
    strings=[mode_0, mode_1, ...],
)
```

Executes an ordered batch of adjacent scheduling moves (`store-sink`, `load-hoist`, `readonly-swap`) inside one serial body, verifying each intermediate move against the decoded model and running universal admission once on the final module. Preserves the `exact` numerical relation, returned values, and complete final byte memory at the same execution budget, recording a single replay step.

**Parameters**
- **`stage`** (`str`) — Stage identifier of a checked serial stage (refused on launched or owned stages).
- **`at`** (`Sequence[int]`) — Common decoded path prefix identifying the target body: `[]` for top level, `[2]` for the body of the `scf.for` at position 2, `[2, 0]` for a nested loop body.
- **`integers`** (`list[int]`) — Non-empty list of nonnegative decoded instruction positions within `body_prefix_path`, each naming the first instruction of its adjacent pair **after** all preceding moves in the batch have been applied.
- **`strings`** (`list[str]`) — Mode string list of the exact same positive length as `integers`; each entry must be one of:
  - `"store-sink"` — Applies `memory.store.sink` (store followed by pure primitive or contract-separated parameter-view load).
  - `"load-hoist"` — Applies `memory.load.hoist` (independent scalar/load pair with a `memref.load` second).
  - `"readonly-swap"` — Applies `sequence.readonly.swap` (two independent scalar computations or loads).

**Returns**
- `Session` with `stage` in state `"lowered"`, policy `exact`, all moves applied atomically, candidate generation incremented once, and one schedule entry recorded.

**Input -> Output IR**
```mlir
// Input (at=[], integers=[1, 0, 2], strings=["store-sink", "load-hoist", "store-sink"])
%left  = memref.load %a[%i] : memref<8xf16>
memref.store %left, %out[%i] : memref<8xf16>
%right = memref.load %b[%i] : memref<8xf16>
%prod  = arith.mulf %left, %right : f16
memref.store %prod, %out[%i] : memref<8xf16>

// Output (single admission check; store write order preserved)
%right = memref.load %b[%i] : memref<8xf16>
%left  = memref.load %a[%i] : memref<8xf16>
%prod  = arith.mulf %left, %right : f16
memref.store %left, %out[%i] : memref<8xf16>
memref.store %prod, %out[%i] : memref<8xf16>
```

**Notes**
- Atomic: if any move in the script fails its local law (e.g. operand dependency, missing contract separation for `store-sink`, store-store swap, or site inside a transport node), the entire batch is rejected and the session is unchanged.
- Existing transport nodes contribute their decoded scalar expansion lengths when computing positions.
- Prefer `sequence.schedule` over repeated single-move calls when collecting multi-lane groups (e.g. before `index.lanes.rematerialize` and `memory.fp16.pack`), as it avoids redundant intermediate re-intake and replay overhead.

**Raises**
- `Rejected(code="pass_rejected")` — Stage is not serial, `integers`/`strings` are empty or differ in length, any mode string is unknown, any move violates its scheduling law or hits a transport node, or final admission fails.
- `Rejected(code="ambiguous_target")` / `Rejected(code="unknown_target")` — `at` omitted with multiple candidates or names an unknown label.
- `Rejected(code="unknown_stage")` — `stage` does not exist in the session.
