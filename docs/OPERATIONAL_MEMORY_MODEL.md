# M1 memory equivalence through actual execution

Date: 2026-10-03. This document records memory equivalence laws for actual thread and collective execution.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
Use the [ordering model](ORDERING_MODEL.md) for pointwise byte-memory equivalence.
Use the [collective rank model](COLLECTIVE_RANK_MODEL.md) for source progress conditions.

## Memory and instruction transport

[OperationalMemory.v](../src/spec/machine/OperationalMemory.v) connects pointwise memory equivalence to actual structured transitions.
Equivalent memories have the same allocation presence, headers, and byte-cell values.
Their function expressions can differ.
The proof does not require functional extensionality.

Header equality preserves descriptor admission and store event metadata.
Full memory equivalence preserves load outcomes, including undefined outcomes.
Store outcomes either have equivalent updated memories or the same failure.
Primitive instructions keep the same environment and equivalent resulting memories after successful execution.
Cast and subview results depend on descriptor metadata and typed operands.

Structured control transitions preserve their exact next control.
Their saved environments, branch selections, loop indices, and continuations stay equal.
Every successful finite thread execution therefore has a corresponding execution from equivalent memory.
The resulting control is equal, and the resulting memory is equivalent.
The law includes scalar and memref carried values.

## Collective execution and traces

Equivalent collective states have equal settings, capabilities, thread pools, and publications, with equivalent memories.
Successful collective steps preserve the exact next thread record.
This includes barrier arrival and ordinary structured execution.
Collective release depends on the same participants and tokens and preserves memory equivalence.

A successful action from either equivalent state has a corresponding action from the other state.
Both actions produce the same access or publication events.
The complete trace law preserves the action schedule and exact event list.
Its final thread pool and publications are equal, and its final memory is equivalent.
These laws concern actual scheduler transitions.

## Safety and progress conditions

Equivalent collective states have the same validity, completion status, and enabled-action status.
Local safety transfers through equivalent memory.
Uniform barrier participation and the structural variant stay equal.
Reachable states have corresponding reachable states from equivalent initial states.
A maximal finite execution also has a corresponding maximal execution.

These laws preserve modeled source conditions when memory function expressions change.
They do not permit arbitrary byte changes.
A changed initialized byte can invalidate equivalence and change a load result.

## Validation and remaining conditions

The checkpoint adds 32 named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [operational memory regressions](../test/ir/OperationalMemoryRegression.v) contain 19 examples.
They check equivalent descriptor admission, load and store outcomes, typed continuations, complete access traces, barrier publication, and progress conditions.

The typed example contains casts, subviews, a memref carried loop value, a branch, a store, and an aliased load.
Its twelve actual transitions finish with the same control and equivalent memory.
The barrier example preserves the complete two-thread arrival, release, and return trace.
A changed initialized byte fails memory equivalence.

```sh
make operational-memory-regression
make regression
python3 ci/check_assumptions.py
```

Use the [operational commutation model](OPERATIONAL_COMMUTATION_MODEL.md) for distinct nonconflicting action diamonds and contextual swaps.
Use the memory transport law to justify suffix execution after each proved swap.
Complete block publication ordering and operational phase reduction.
Complete static validation and normalized external MLIR AST correspondence.
Physical compiler, device visibility, ABI, launch, and progress correspondence remain external obligations.
