# M1 reference memory event commutation

Date: 2026-10-03. This document records memory diamonds and reference trace reordering within publication boundaries.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
Use the [ordering model](ORDERING_MODEL.md) for byte conflicts and logical order.

## Actual memory effects

[EventCommutation.v](../src/spec/machine/EventCommutation.v) proves a diamond for two successful reference memory events that do not conflict.
The second event can execute first, followed by the first event.
The resulting memory is equivalent at each allocation and byte.
Read events keep their recorded bytes and scalar values.
The proof covers read/read, read/write, write/read, and write/write pairs.

Write replay uses the original event's encoded value and a valid destination allocation.
A reverse stability law reconstructs a read before a nonconflicting write.
Forward stability and disjoint write commutation supply the other cases.
Publication events are excluded from this memory diamond.

Memory equivalence is pointwise.
The proof does not require equality of function-valued memories or a global extensionality axiom.
Equivalent initial memories permit the same reference events and yield equivalent final memories.
The transport laws apply to complete suffix traces.

## Phase reordering relation

The relation permits an adjacent memory-event swap when owners differ and their byte accesses do not conflict.
It also permits identity and composition of these swaps.
A shared-owner swap cannot change that owner's program order.
A swap cannot move a memory event past a publication.

The laws preserve the event permutation, event count, and publication sequence.
They also preserve each owner's projected accesses and block publications in order.
Reordering a successful reference trace yields a successful reference trace with equivalent final memory.
Arbitrary prefixes and suffixes keep their original events.

This relation is a reference memory foundation for phase reduction.
It does not establish that a reordered list is an executable thread schedule.
Thread control, branch decisions, loop continuations, and collective participation need operational correspondence laws.
Complete phase reduction must also account for independent blocks and their publications.

## Validation and remaining obligations

The checkpoint adds 14 named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [commutation regressions](../test/ir/EventCommutationRegression.v) contain 15 examples.
Their source trace comes from actual typed stores and a load.
They check disjoint writes, overlapping reads, private domains, stable read values, composed swaps, and final memory observations.
They reject changed owner order, a publication crossing, and a changed written byte.

```sh
make event-commutation-regression
make regression
python3 ci/check_assumptions.py
```

Connect these laws to actual thread transitions and phase ownership conditions.
Complete progress for maximal fair modeled executions with justified termination and uniform barrier premises.
Complete evaluator correspondence, memref instruction integration, static validation, and external AST correspondence.
Physical visibility still uses the selected target contract and its explicit device conformance premise.

The [operational memory model](OPERATIONAL_MEMORY_MODEL.md) preserves exact controls and traces through pointwise memory equivalence.
It also preserves enabled actions, maximal executions, local safety, uniform barrier participation, and structural variants.
The [operational commutation model](OPERATIONAL_COMMUTATION_MODEL.md) now supplies distinct nonconflicting action diamonds and contextual swaps.
Complete phase reduction and independent block publication laws remain open.
