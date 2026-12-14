# Checked load and SSA scheduling

Use `memory.load.hoist/v1` to move a load one position to the left.
Use `sequence.readonly.swap/v1` to exchange two independent scalar computations or loads.
Both passes operate on a checked serial source at stage `normalized-gpu`.
Their integer and string parameter lists are empty.

## Move an independent load

This body computes a square, reads a scale, and writes their product:

```mlir
%value = memref.load %input[%i] : memref<8xf16>
%square = arith.mulf %value, %value : f16
%scale = memref.load %scales[%i] : memref<8xf16>
%result = arith.mulf %square, %scale : f16
memref.store %result, %output[%i] : memref<8xf16>
```

Apply this request to the checked source:

```python
compiler.apply(compiler.propose("memory.load.hoist", [1]))
```

The site identifies the first instruction of the adjacent pair.
Here position 1 contains the square calculation; position 2 contains the load.
The resulting body is:

```mlir
%value = memref.load %input[%i] : memref<8xf16>
%scale = memref.load %scales[%i] : memref<8xf16>
%square = arith.mulf %value, %value : f16
%result = arith.mulf %square, %scale : f16
memref.store %result, %output[%i] : memref<8xf16>
```

A second request at `[0]` exchanges the two loads.
Those views can use the same allocation and can overlap.
The transformation has no allocation-separation premise because both instructions leave memory unchanged.
Ordinary input/output aliases also remain valid when the original caller contract permits them.

## Prepare an index calculation

A load must execute after the instructions that define its view and indices.
For this body:

```mlir
%square = arith.mulf %value, %value : f16
%slot = arith.addi %base, %lane : index
%scale = memref.load %scales[%slot] : memref<16xf16>
```

First exchange the square and index calculations with `sequence.readonly.swap`.
Then move the load across the square with `memory.load.hoist`.
A request to exchange `%slot` with its load fails because the load needs `%slot`.
The compiler checks this dependency from the decoded operands.
The passes retain result identifiers, operation attributes, arithmetic order within each operation, and exact modeled floating bits.

## Understand the proof

The shared checker requires distinct result identifiers.
Each instruction's operands must exclude the other instruction's result.
The supported pair consists of scalar integer operations, floating operations, or loads.
`memory.load.hoist` additionally requires the second instruction to be a load.
The remaining program and loop metadata must pass the shared correspondence checks.

A complete source execution supplies successful accesses and fresh result bindings.
The local movement theorem constructs the opposite execution order.
The final SSA environments agree at every identifier, including identifiers with no binding.
A shared environment theorem then transports the remaining execution through fresh bindings, branches, and typed loops.
The proof preserves returned values and final memory at the same execution budget.
It uses pointwise agreement without an extensionality axiom.

The consumer also checks universal admission for the candidate.
The shared serial-refinement bridge connects this complete-execution rule to cumulative refinement of the immutable source.
A concrete caller witness supplies intake data; the transformation proof applies to all admitted callers.
The external parser, printer, backend, and target correspondence obligations remain the repository's documented trust boundary.

| File | Shared responsibility |
| --- | --- |
| [EnvironmentAgreement.v](../../analyses/base/EnvironmentAgreement.v) | Transport complete execution under pointwise SSA agreement |
| [ReadonlyScheduling.v](../../analyses/readonly/ReadonlyScheduling.v) | Check operand independence and commute fresh results |
| [LoadScheduling.v](../../analyses/memory/LoadScheduling.v) | Compose swaps through suffixes and typed loops |
| [LoadSchedulingCheck.v](../../analyses/memory/LoadSchedulingCheck.v) | Check decoded paths, unchanged instructions, and loop headers |
| [Rewrite.v](Rewrite.v) | Propose the normalized AST exchange |
| [Extension.v](Extension.v) | Construct admitted source steps and register both passes |

## Select nested and transport sites

A path such as `[2, 1]` selects position 1 inside the loop at position 2.
Additional components select further nested serial loops.
Sites count decoded scalar instructions.
An existing FP16 packet contributes its 22 scalar instructions; an existing vector node contributes its scalar expansion length.
The proposer retains those transport nodes and rejects a site inside them.

Each request exchanges one adjacent pair.
The current consumer supports scalar integer/floating operations, loads, stores in unchanged regions, and typed serial loops.
It rejects stores in the exchanged pair, control-boundary crossing, sites inside packets, and launched stages.
The semantic environment theorem also covers branches and view operations; adding consumer support requires structural comparison and intake support for those sites.
Repeated requests replay the complete prior schedule.
Use [sequence.schedule](../batch_schedule/README.md) to check several moves in one request with one final intake.

## Reproduce the checks

```sh
make load-scheduling-regression
python3 test/compiler/test_load_scheduling_source_api.py
python3 study/compiler_requests/awq-dequantization/load-scheduling/reproduce.py
```

The AWQ experiment collects two scale loads with shared store, index, and load movement, then maps the unchanged source row work.
Full eight-lane grouping, canonical index normalization, mapped packet composition, and performance measurements remain follow-up work.
