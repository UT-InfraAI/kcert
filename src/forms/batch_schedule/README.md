# Checked scheduling batches

Use `sequence.schedule/v1` when several adjacent moves prepare one source body.
The pass accepts a checked serial source at stage `normalized-gpu`.
It checks every move in sequence and checks admission for the final program once.
One accepted batch increments the candidate generation once and produces one replay entry.

## Schedule a complete body

This source reads two inputs and writes the same output twice:

```mlir
%left = memref.load %a[%i] : memref<8xf16>
memref.store %left, %out[%i] : memref<8xf16>
%right = memref.load %b[%i] : memref<8xf16>
%result = arith.mulf %left, %right : f16
memref.store %result, %out[%i] : memref<8xf16>
```

The caller contract requires the output allocation to differ from both input allocations.
The two inputs can share an allocation.
Apply this batch:

```python
compiler.apply(compiler.propose(
    "sequence.schedule", [],
    integers=[1, 0, 2],
    strings=["store-sink", "load-hoist", "store-sink"],
))
```

The first move places the first store after the second load.
The second move exchanges the two loads.
The third move places the first store after the multiplication.
The final body is:

```mlir
%right = memref.load %b[%i] : memref<8xf16>
%left = memref.load %a[%i] : memref<8xf16>
%result = arith.mulf %left, %right : f16
memref.store %left, %out[%i] : memref<8xf16>
memref.store %result, %out[%i] : memref<8xf16>
```

The write order stays the same.
Every complete source execution has a candidate execution with the same returned values and final memory.
The final admission check supplies complete execution for every permitted caller.
An invalid move causes the whole batch to fail; the current candidate stays unchanged.

## Specify moves and paths

The `integers` and `strings` lists have the same positive length.
Each integer is a nonnegative position in the current decoded body.
Each string selects one law:

| Mode | Required pair | Existing shared law |
| --- | --- | --- |
| `store-sink` | Store, then pure arithmetic or a separated caller-view load | `memory.store.sink` |
| `load-hoist` | Independent arithmetic/load pair with a load second | `memory.load.hoist` |
| `readonly-swap` | Two independent scalar computations or loads | `sequence.readonly.swap` |

The `sites` list is a common path prefix.
For a loop at top-level position 2, use `sites=[2]`.
A move with integer position 1 then uses decoded path `[2, 1]`.
For another loop at position 0 inside that body, use `sites=[2, 0]`.
A flat body uses `sites=[]`.
Each position names the first instruction of its adjacent pair after all earlier moves.
Existing transport nodes contribute their scalar expansion lengths.
A site inside a transport node fails.

The pass retains the existing limits of the three scheduling laws.
It accepts supported integer and floating primitives, loads, unchanged stores, and typed serial loops.
It rejects operand dependencies, stores exchanged with stores, control crossings, missing caller separation, malformed scripts, and launched stages.
The contract supplies store/load separation for all permitted callers.
An input witness with separate buffers cannot replace that contract clause.
Read-only pairs can use overlapping allocations.

## Follow the proof

The script proposer builds each intermediate normalized module and the corresponding proposed move on the decoded model.
The checker checks each selected pair against the current model.
These steps use no intermediate decoding or admission certificate.
The batch theorem composes the existing complete-execution laws at the same execution budget.
The consumer then checks universal admission for the final module, its unchanged parameter signature, and semantic correspondence between its decoded body and the composed model.
These checked facts construct the source-refinement certificate.
A fresh replay repeats the same script from the immutable original source.

| File | Responsibility |
| --- | --- |
| [BatchScheduling.v](../../analyses/rewrite/BatchScheduling.v) | Compose store and read-only scheduling relations and complete executions |
| [Checked.v](Checked.v) | Decode script data, propose each move, check each intermediate model, and prove complete execution of the composed schedule |
| [Extension.v](Extension.v) | Perform one final intake and register the source step |
| Public tests | Mixed batches, aliases, nested loops, late refusal, packet prefixes, and replay |

A batch still checks every adjacent move.
It performs final decoding, admission, and body correspondence once, and records one public replay entry.
External parser, printer, backend, and hardware correspondence remain the compiler's documented obligations.
No kernel-specific production proof is required to use this pass.
