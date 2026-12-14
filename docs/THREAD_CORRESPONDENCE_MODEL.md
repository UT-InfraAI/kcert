# M1 structured thread correspondence

Date: 2026-10-03. This document records hierarchical evaluation, actual thread transitions, and derived progress for terminating thread execution.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
Use the [typed view model](TYPED_VIEW_MODEL.md) for scalar and memref carried values.
Use the [progress model](PROGRESS_MODEL.md) for collective certificates and fairness.

## Actual transitions and evaluation

[ThreadCorrespondence.v](../src/spec/machine/ThreadCorrespondence.v) defines finite execution through successful `step_thread` transitions.
Each transition uses the existing context, instruction, byte-memory, and continuation semantics.
The relation has no synthetic source-success transition.
A step-counted runner executes exactly that number of actual transitions.
The relation and runner describe the same successful finite executions.

Successful hierarchical region evaluation produces an actual transition sequence to its successful continuation result.
The proof covers primitives, nested branches, signed index loops, typed yields, and returns.
Primitive operations include casts, subviews, loads, stores, and GPU identity queries.
Loop body execution binds the induction value and current carried bindings in the captured parent environment.
Each yield uses the saved loop continuation to enter another iteration or return the final values.
The proof uses the existing overflow and result checks.

For a physical thread, successful void hierarchical evaluation produces finite execution to `ThreadFinished`.
The memory result is exactly equal.
A finished thread has no successful transition.
Two completed executions from the same thread control and memory have the same final memory.
This result follows from transition determinism and the finished-state rule.
It does not require functional extensionality.

## Termination and enabled prefixes

Given a successful hierarchical termination proof, completed actual execution and hierarchical evaluation have the same memory results.
The reverse implication uses that independent hierarchical termination proof.
It does not derive successful source evaluation from an arbitrary failed or unfinished schedule.
A source certificate must prove termination from the permitted inputs.
Source success must not become an input-contract condition.

Every successful prefix of a terminating thread can complete.
Its remaining transitions and executed prefix add to the complete execution's transition count.
Every unfinished successful prefix has an enabled successful transition.
These laws derive progress conditions from the terminating execution.
They do not require a second enabled-action assertion for each prefix.

Hierarchical evaluator fuel and actual transition counts are different bounds.
The proof constructs a finite transition sequence without equating those bounds.
An instruction after a nested region can require more actual transitions than its hierarchical depth.
Fuel is not a hardware time limit.

## Collective and hardware boundaries

The hierarchical evaluator rejects an executed collective barrier.
Its correspondence theorem therefore applies to successful noncollective execution.
Untaken branches can contain unsupported instructions without executing them.
Static admission must still examine every region.

The thread execution laws use one explicit memory state through that thread's transitions.
They do not establish stability under concurrent writes by another thread.
Collective execution must establish interference conditions, uniform barrier participation, release progress, and phase reduction.
The existing collective model supplies actual barrier arrivals, waits, releases, and faithful publication events.
Physical scheduling and device visibility remain separate target premises.

## Validation and next conditions

The checkpoint adds 20 named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [correspondence regressions](../test/ir/ThreadCorrespondenceRegression.v) contain 12 examples.
They derive execution and progress from a successful typed nested program.
They also check exact completed memory, remaining prefix counts, finished-thread rejection, memref return rejection, and poison control rejection.

```sh
make thread-correspondence-regression
make regression
python3 ci/check_assumptions.py
```

The [thread rank model](THREAD_RANK_MODEL.md) now supplies a syntax-derived successful transition bound.
Complete collective progress construction and operational phase reduction under proved interference and barrier conditions.
Complete static validation and normalized external AST correspondence.
The new laws do not extend the public integer registry or prove physical compiler and device refinement.
