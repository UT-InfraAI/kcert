# FP16 and BF16 vector loads

The public pass `memory.fp16.vector_load/v1` turns every run that reads eight consecutive FP16 or BF16 lanes of one view into a single guarded sixteen-byte load.
It accepts serial checked stages and admitted owned stages, so it applies after `loop.distribute_carries`, coalescing, coarsening, fusion and `integer.pack_int4_fp32`.
Use empty site, integer and string lists:

```python
compiler.apply(compiler.propose("memory.fp16.vector_load", []))
```

## Accepted runs

A run is a straight sequence of primitives from the lane 0 load through the lane 7 load.
The lanes may be interleaved with other arithmetic, as in the registered AWQ chain, where each lane is followed by its conversion and FMA.

| Requirement | Check |
| --- | --- |
| View | One rank-one identity global FP16 or BF16 memref, defined before the run |
| Lanes | Exactly eight `memref.load` operations from that view |
| Lane 0 | Reads an index defined before the run |
| Lane k | Reads `arith.addi(index, c)` with `c = arith.constant k : index`, both inside the run |
| Effects | Only `arith.*`, `math.*` and `memref.load` primitives, with no regions |

A run that skips or reorders lanes, defines its own base index, or contains a store or barrier is not converted.
If no run qualifies, the request is rejected.

## Proof and emission

[Rewrite.v](Rewrite.v) replaces each run with a `NormalizedFp16LoadRunMacro` whose scalar expansion is the run itself.
The decoded kernel is therefore unchanged.
[Extension.v](Extension.v) certifies serial stages with the shared source-step checker.
[OwnedFp16VectorLoadRule.v](../../core/OwnedFp16VectorLoadRule.v) certifies owned stages with the decoded-step checker.

[Fp16LoadRunExecution.v](../../analyses/vector/Fp16LoadRunExecution.v) proves `fp16_load_run_reads_initial_memory`.
A run leaves memory unchanged, and lane `k` holds the scalar load at `index + k` from the memory and environment where the run began.

The printer issues the existing 16-byte load guard where the run begins.
The guard checks bounds and the actual address alignment.
If the guard holds, the printer issues one sixteen-byte load; otherwise it issues the eight scalar loads from the theorem.
It extracts the lanes into their result identifiers and prints the rest of the run without the scalar lane loads.
The [FP16 packet transport](../../../docs/FP16_PACKET_TRANSPORT.md) byte theorems relate the sixteen bytes to the eight lanes.
External printer, backend and device correspondence premises remain.

The `contract-bounds` and `contract-facts` recipes assume contract-proved pointer alignment in the native prologue.
For a sixteen-byte aligned buffer, LLVM then removes the guard and its fallback.

## Tests

- [Fp16LoadRunRegression.v](../../../test/ir/Fp16LoadRunRegression.v) evaluates accepted and refused fixtures.
- test_fp16_vector_load_source_api.py checks complete modeled outputs, fresh replay, the alignment prologue and refusals.
- `test/local/check_torque_awq_distributed_native.py --vector-load` adds the pass to the registered AWQ chain on an A100.
