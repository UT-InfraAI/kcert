# M1 complete modeled schedule equivalence

Date: 2026-10-03. This document records enabled-action diamonds and universal modeled result laws.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
Use the [block commutation model](BLOCK_COMMUTATION_MODEL.md) for per-block publication observations.
Use the [collective rank model](COLLECTIVE_RANK_MODEL.md) for derived progress.

## Source conditions

[OperationalConfluence.v](../src/spec/machine/OperationalConfluence.v) defines a certificate bound to one initial collective state.
The certificate contains five proved conditions:

- Positive structured continuations in the initial state.
- A valid modeled launch and collective state.
- Local safety at every reachable state.
- Uniform barrier participation at every reachable state.
- Nonconflicting accesses for distinct thread advances enabled at every reachable state.

The last condition is frontier independence.
A frontier is the set of thread advances enabled in the current state.
An ownership proof can supply this condition.
The condition is a program obligation, not an A100 guarantee.
A kernel-wide certificate must supply these state-bound proofs for every admitted invocation.

The progress certificate uses the syntax-derived structural rank.
Callers do not supply an arbitrary termination measure.
Safety, participation, and independence remain explicit proof premises.
The certificate does not assume a successful complete schedule or equal final results.

## Actual competing actions

[BlockAdvance.v](../src/spec/machine/BlockAdvance.v) commutes a release with an advance in another block.
The advance keeps its exact operation, next thread record, and access events.
The release keeps its occurrence token and participant list.
Both final states have equal control pools and publications with equivalent memories.
A successful prefix and suffix can surround the swap.

[OperationalFork.v](../src/spec/machine/OperationalFork.v) accounts for all competing action pairs.
Distinct enabled advances join when their access events do not conflict.
A release and an enabled advance must belong to different blocks.
Distinct block releases join under per-block publication equivalence.
Two successful release choices in one block give the same state and event.
Repeated selection of the same action gives the same outcome.

The advance proof reconstructs the second operation after the first operation.
It preserves its recorded bytes and typed values.
The proof does not substitute an event-only evaluator for actual execution.

## Complete results and progress

The confluence proof uses the proved decreasing progress variant and the actual action diamonds.
It compares complete schedules from every reachable state.
Every maximal finite schedule of an admitted initial state finishes.
All such final states have equal thread pools, pointwise equivalent memories, and the same publications within each block.

A bounded complete reference schedule exists without a supplied execution-success premise.
All maximal schedules agree with its modeled result.
Global publication list order can differ between blocks.
The theorem does not require equal global event lists for schedules with different orders.

Fair schedules can contain pauses.
Two fair paused executions eventually reach finished observations with equivalent memories and per-block publications.
Fairness is a scheduler premise.
The structural rank measures successful modeled transitions and does not measure hardware time.

## Validation and remaining conditions

The checkpoint adds 28 named results and one proof-valued progress constructor to the assumption audit.
The full audit covers 936 results without global axioms.
The [operational confluence regressions](../test/ir/OperationalConfluenceRegression.v) contain 18 examples.
A closed certificate for the two-thread barrier program proves equivalence for every maximal schedule.

Additional examples check actual independent stores, cross-block loads with exact SSA values, later barrier suffixes, and fair paused executions.
Conflicting stores fail frontier independence.
Unsafe storage fails the safety condition.
Divergent barriers fail the participation condition.
These examples do not admit a new optimized kernel.

```sh
make operational-confluence-regression
make regression
python3 ci/check_assumptions.py
```

Use the [canonical phase model](PHASE_SCHEDULE_MODEL.md) for phase construction and byte ownership.
Connect that execution to the structured reference semantics.
Complete static validation and normalized external MLIR AST correspondence.
The confluence theorem supplies universal result comparison after those source premises are proved.
Physical device visibility, compiler refinement, ABI correspondence, launch fidelity, and scheduling progress remain external conformance premises.
