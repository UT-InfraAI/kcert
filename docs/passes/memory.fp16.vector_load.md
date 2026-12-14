---
name: memory.fp16.vector_load
kind: pass
version: 1
category: memory
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp16, bf16]
---

### `memory.fp16.vector_load` (v1)

```python
session.lower(
    stage,
    "memory.fp16.vector_load",
    at=[],
)
```

Replaces every straight-line run reading eight consecutive `f16` or `bf16` lanes from one rank-one identity global view (even when interleaved with pure arithmetic) with a `NormalizedFp16LoadRunMacro` that emits a single bounds- and alignment-guarded 16-byte load. Preserves the `exact` numerical relation bit-for-bit and leaves the decoded kernel unchanged.

**Parameters**
- **`stage`** (`str`) — Stage identifier of a checked serial stage or an admitted compiler-owned stage on a 64-bit index target (`Index64`).
- **`at`** (`Sequence[int]`) — Must be `[]` (whole-stage pass; omitting `at` triggers label resolution against stage operations).
- **`integers` / `strings`** — Must be omitted or empty (`[]`).

**Returns**
- `Session` with `stage` in state `"lowered"`, policy unchanged (`exact`), unchanged decoded kernel and launch, and every qualifying 8-lane load run wrapped in a `NormalizedFp16LoadRunMacro`.

**Input -> Output IR**
```mlir
// Input (straight-line run from lane 0 through lane 7; pure arith/math may interleave)
%v0 = memref.load %buf[%base] : memref<Nxf16>
// ... pure arith.*/math.* ops ...
%c1 = arith.constant 1 : index
%i1 = arith.addi %base, %c1 : index
%v1 = memref.load %buf[%i1] : memref<Nxf16>
// ... lanes 2..7 in increasing order ...

// Output (guarded 16-byte load hoisted to run start + lane extraction)
// Guard checks bounds and 16-byte address alignment:
//   aligned: one 16-byte load -> extract %v0..%v7
//   fallback: original 8 scalar memref.load ops
// Remaining interleaved arith.*/math.* ops follow unchanged.
```

**Notes**
- Qualifying run constraints: one rank-one identity global `f16` or `bf16` memref defined before the run; exactly 8 `memref.load` ops from that view in lane order `0..7`; lane 0 uses a base index defined before the run; lane `k` (`1..7`) uses `arith.addi(base, c)` with `c = arith.constant k : index`, both inside the run; only `arith.*`, `math.*`, and `memref.load` primitives with no nested regions (stores or barriers disqualify a run).
- Unlike `memory.fp16.pack`, this pass works on both serial and compiler-owned stages (e.g. after `loop.distribute_carries`, coalescing, coarsening, fusion, or packed int4 passes) and tolerates interleaved arithmetic without prior scheduling or lane rematerialization.
- Under `contract-bounds` or `contract-facts` emission, a contract-proved 16-byte-aligned buffer allows LLVM to fold away the runtime alignment guard and scalar fallback.

**Raises**
- `Rejected(code="pass_rejected")` — Target lacks 64-bit indices, parameters are non-empty, stage is an unsupported non-owned launched stage, or no qualifying 8-lane load run exists.
- `Rejected(code="ambiguous_target")` — `at` was omitted instead of `at=[]`.
- `Rejected(code="unknown_stage")` — `stage` does not exist in the session.
