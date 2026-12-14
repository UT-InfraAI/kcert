# M1 actual thread replay and scheduler commutation

Date: 2026-10-03. This document records replay and commuting laws for actual collective thread actions.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
Use the [event commutation model](EVENT_COMMUTATION_MODEL.md) for reference byte-effect laws.
Use the [operational memory model](OPERATIONAL_MEMORY_MODEL.md) for equivalent-memory suffix execution.

## Actual access replay

[OperationalReplay.v](../src/spec/machine/OperationalReplay.v) reconstructs successful typed accesses from their recorded effects.
A load can execute in another memory when allocation headers and its recorded read bytes are preserved.
The load keeps its scalar value and complete access event.
A store can execute when the allocation headers are preserved.
It keeps its encoded value and complete access event and updates the destination memory.

Scalar instructions, descriptor metadata instructions, and identity queries do not read allocation cells.
Their successful control changes can replay in another memory.
Branch entry, loop entry, yields, and returns keep the same saved control and environments when replayed.
A data load must supply its read-byte preservation proof.
These laws do not permit a changed read value.

Successful collective steps preserve allocation headers.
Replay preserves the exact next thread record and access observation.
The collective law includes barrier arrival.
It does not release a block or change publication order.

## Independent step diamond

[OperationalCommutation.v](../src/spec/machine/OperationalCommutation.v) derives a commuting diamond from two successful nonconflicting thread steps.
Backward read stability permits the second step to execute first.
Forward read stability permits the first step to execute after it.
The steps keep their next thread records and access observations.
Their final memories are pointwise equivalent.

Read/read, read/write, write/read, and write/write pairs use the same theorem.
Overlapping reads can commute.
An overlapping access pair with a write does not satisfy the nonconflict premise.
A silent step has no byte conflict.
The proof uses the actual operation checks and SSA result bindings.

## Actual scheduler actions

The indexed scheduler theorem requires two distinct participant indices and nonconflicting access events.
Each advance changes only its selected thread record.
The replacement laws preserve the other participant and commute the two thread-pool updates.
Both action orders therefore have equal final control pools, settings, capabilities, and publications, with equivalent memories.
Each action keeps its exact event list.

The contextual theorem applies inside an arbitrary successful prefix and suffix.
Its nonconflict premise refers to the actual two actions after that prefix.
The reordered schedule executes the suffix with its original events.
The two swapped event lists change position; the remaining event lists keep their order.
The suffix can include later block releases and accesses.

## Validation and remaining conditions

The checkpoint adds 26 named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [operational commutation regressions](../test/ir/OperationalCommutationRegression.v) contain 17 examples.
They check disjoint stores, independent reads, overlapping reads, silent arrivals, exact SSA values, complete communication, and conflict rejection.

The shared-memory example swaps stores before a barrier and retains the later release and cross-thread loads.
Its global outputs stay 43 and 42.
Conflicting actual stores can produce different final bytes when their order changes.
A read with changed or missing recorded bytes cannot use the replay law.

```sh
make operational-commutation-regression
make regression
python3 ci/check_assumptions.py
```

Derive complete operational phase reduction from program ownership and participation proofs.
Use the [block commutation model](BLOCK_COMMUTATION_MODEL.md) for independent release-order changes.
Complete static validation and normalized external MLIR AST correspondence.
Physical device visibility and scheduling progress still require target conformance premises.
These laws do not extend the public integer registry or implement a new optimized kernel.
