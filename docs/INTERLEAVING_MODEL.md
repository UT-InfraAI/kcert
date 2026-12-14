# M1 reference thread interleaving

Date: 2026-10-03. This document records thread transitions, continuations, and finite schedules over checked physical participants.
The [launch-context model](LAUNCH_CONTEXT_MODEL.md) supplies physical coordinates and target geometry checks.
The [structured model](STRUCTURED_MODEL.md) supplies the internal regions, scalar values, and memory instructions.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.

## Scope

The model executes an explicit schedule over a finite participant set.
Each participant has a physical context, a region, an environment, and a continuation.
Each thread has its own SSA environment and uses the shared byte-memory state.
The scheduler keeps an unfinished thread at its current region position.

| Module | Responsibility |
| --- | --- |
| [ThreadStep.v](../src/spec/machine/ThreadStep.v) | Thread control states, branch and loop continuations, primitive execution, yields, and void return |
| [Interleaving.v](../src/spec/machine/Interleaving.v) | Participant initialization, owner uniqueness, schedule execution, state preservation, and completion checks |

This is a reference interleaving model.
Each successful scheduled store updates the shared state immediately.
Each scheduled load reads that state at its transition.
These rules do not establish physical GPU memory visibility or race freedom.
The model does not extend the executable integer registry.
M1 and M3 are incomplete.

## Thread transitions and continuations

A running thread contains its expected terminator, result types, current region, local environment, and continuation.
One transition executes one primitive instruction or one structured control action.
Primitive steps reuse the existing scalar, memref, and GPU identity evaluators.
They do not execute an entire nested region as one scheduler action.

A conditional transition checks the condition and enters the selected region.
Its continuation records the parent environment, result identifiers, and remaining parent region.
The selected region must yield values with the declared types.
The yield transition binds those results in the captured parent environment.
Other branch-local SSA bindings do not escape.

A loop transition checks index controls, positive step, carried types, and arity.
An active iteration checks the next signed induction value before body execution.
It binds the induction value and current carried values in a fresh iteration environment.
Its continuation records the loop body, next index, upper bound, step, and parent region.
The yield transition starts the next iteration or binds the final results in the parent environment.

Zero iterations bind the initial values without executing the body.
An unrepresentable induction update gives an undefined outcome, including the update that exits the loop.
These rules keep the existing conservative signed-index subset.
The [typed view model](TYPED_VIEW_MODEL.md) now supports scalar and memref carried values.
Unsigned loop comparison remains outside this subset.
The [pinned SCF definitions](https://raw.githubusercontent.com/llvm/llvm-project/llvmorg-22.1.8/mlir/include/mlir/Dialect/SCF/IR/SCFOps.td) specify the external operation rules.

Continuations can contain other continuations.
Thus a schedule can stop a thread inside a branch inside a loop or inside nested loops.
Each new iteration starts from the captured parent environment with its current carried values.
The same physical context applies throughout that thread's transitions.

The initial thread control expects a void return.
A return transition marks the thread finished after checking the terminator and result contract.
A finished thread has no further permitted transition.
The scheduler rejects a request to execute that thread again.

## Participant and schedule checks

Initialization checks the configured launch, each participant's coordinates, and equality with the expected launch shape.
It rejects duplicate physical owner pairs.
The settings contain target limits, launch shape, and byte-memory configuration.
Every successful transition preserves those settings and all participant contexts.

The participant list need not contain every thread in the launch geometry.
Seeds can supply different internal bodies and environments for semantic examples.
Initialization therefore does not prove full grid coverage, a common kernel body, or caller-argument correspondence.
Future kernel admission must establish those conditions and bind owned allocations to the current invocation.
Barrier participation must use a full block participant set.

A schedule is a list of participant slots.
Each slot selects one transition of that participant.
The scheduler rejects an out-of-range slot.
It changes only the selected thread state and shared memory.
Other thread states, including their SSA environments and continuations, do not change.

`run_schedule` returns a successful prefix state even when some threads are unfinished.
`execute_schedule` returns success only when every listed participant has finished.
An incomplete schedule gives exhaustion.
Schedule exhaustion does not establish deadlock, unfair device behavior, or nontermination.
Unsupported operations and undefined accesses keep their separate outcomes.

Schedules can select a thread repeatedly or leave it stopped for an arbitrary finite interval.
The current definitions do not impose fairness or prove eventual completion.
Schedule concatenation gives the same prefix state as execution of the two schedule parts in order.
This law does not permit reordering dependent transitions.

## Proof and hardware boundaries

Successful initialization gives geometry that satisfies the contract, bound contexts, and unique physical participants.
Successful schedule steps preserve that invariant.
`execute_schedule` success proves that every listed participant has finished.
The invariant does not state race freedom or hardware conformance.

The primitive correspondence theorem relates one primitive transition to the existing instruction evaluator.
Control transitions preserve byte memory.
The parent continuation preserves bindings outside the declared result identifiers.
The [thread correspondence model](THREAD_CORRESPONDENCE_MODEL.md) proves actual transition sequences for successful noncollective hierarchical evaluation.
Completed executions agree under a proved hierarchical termination condition.
The reduction example checks equal byte observations through both evaluators for its specific program.

Conflicting writers can produce different reference observations under different schedules.
A reader scheduled before initialization gives an undefined read.
These examples test the model boundary; they do not admit those programs as physical GPU kernels.
Program ownership, stable reads, and target visibility contracts must justify any optimization theorem.
Hardware compiler and driver refinement are external obligations.

## Validation and next work

The [interleaving regressions](../test/ir/InterleavingRegression.v) contain 33 examples.
They cover independent writers, thread SSA values, nested regions, carried results, memory owners, initialization, completion, and rejection cases.
The checkpoint adds twenty-two named results to the assumption audit.
The full audit covers 936 results without global axioms, including the barrier and access-event checkpoints.

```sh
make interleaving-regression
make regression
python3 ci/check_assumptions.py
```

The [barrier model](BARRIER_MODEL.md) now adds dynamic occurrences, full represented-block coverage, a common body, arrivals, waits, and release publications.
Use different conditions for program participation and target visibility guarantees.
The [access-event model](ACCESS_EVENT_MODEL.md) proves faithful access projection and SSA read bindings for successful transitions.
The [ordering model](ORDERING_MODEL.md) supplies logical order, checked byte conflicts, phase ownership, and stable reference reads.

The [visibility model](VISIBILITY_MODEL.md) gives general reference correspondence and explicit device conformance premises.
Use the [byte-trace checker](BYTE_TRACE_ADMISSION.md) with universal program conditions and legal publication origins.
Complete collective correspondence and phase reduction before using the reference model for hardware legality.
Complete static validation and external AST correspondence before registry migration.
