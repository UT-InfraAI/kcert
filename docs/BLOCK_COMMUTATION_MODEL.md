# M1 independent block publications

Date: 2026-10-03. This document records actual release commutation and per-block observations.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
Use the [operational commutation model](OPERATIONAL_COMMUTATION_MODEL.md) for independent thread advances.
Use the [collective rank model](COLLECTIVE_RANK_MODEL.md) for source safety, participation, and completion conditions.

## Publication observations

[BlockCommutation.v](../src/spec/machine/BlockCommutation.v) compares publication lists separately for each block.
The comparison preserves the settings, capabilities, exact thread pool, and pointwise memory contents.
Publications from distinct blocks can change global list order.
The order within each block stays fixed.
Occurrence tokens and participant lists stay fixed too.

The event projection selects all memory and publication events for one block.
A contextual release swap preserves this complete projection for every block.
The proof does not add an order between blocks.
Physical visibility still requires the target contract and its device conformance premise.

## Actual releases and suffix execution

A release changes only threads in its selected block.
It preserves thread contexts, allocation memory, and participant owners.
Releases in distinct blocks commute as thread-pool updates.
Each release retains its original capability, block coverage, and dynamic occurrence checks.

The scheduler diamond starts with two actual successful releases from distinct blocks.
The reverse order emits the same publication for each release.
It produces equivalent block observations.
Distinct participant indices alone do not prove distinct blocks.
Two releases from the same block cannot use this theorem.

The contextual theorem permits a successful prefix and suffix around the two releases.
The suffix executes with its original event list.
It can contain later accesses, arrivals, and releases.
The resulting memories are pointwise equivalent and the resulting thread pools are equal.
Each block keeps its complete event order through the swap.

## Preserved source conditions

Equivalent block observations preserve completion, enabled actions, maximal finite execution, and reachability.
They also preserve launch validity, local safety, uniform participation, structural rank, and positive continuations.
Successful action and schedule replay uses actual typed operations.
These preservation laws do not supply a source safety or participation proof.

## Validation and remaining conditions

The checkpoint adds 31 named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [block commutation regressions](../test/ir/BlockCommutationRegression.v) contain 18 examples.
They use two blocks with two threads each and checked A100 launch limits.

The examples check release diamonds, changed global publication order, preserved per-block observations, and exact return suffixes.
They also check partial arrivals, repeated dynamic occurrences, and rejection of a second release for the same arrival.
A partial block does not prevent another ready block from releasing.
The partial block itself cannot release.

```sh
make block-commutation-regression
make regression
python3 ci/check_assumptions.py
```

Use the [operational confluence model](OPERATIONAL_CONFLUENCE_MODEL.md) for cross-block release/advance commutation and universal result comparison.
Derive complete operational phase reduction from program ownership and participation proofs.
Complete static validation and normalized external MLIR AST correspondence.
Physical device visibility and scheduling progress still require target conformance premises.
These laws do not extend the public integer registry or implement a new optimized kernel.
