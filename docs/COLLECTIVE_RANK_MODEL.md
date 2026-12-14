# M1 collective termination and progress construction

Date: 2026-10-03. This document records structural progress proofs over actual collective transitions.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
Use the [thread rank model](THREAD_RANK_MODEL.md) for syntax and continuation weights.
Use the [progress model](PROGRESS_MODEL.md) for maximal executions and scheduler fairness.

## Collective weight

[CollectiveRank.v](../src/spec/machine/CollectiveRank.v) gives each thread a nonnegative structural weight.
A nonwaiting thread uses its current control weight.
A waiting thread uses its saved resume weight and one unit of release credit.
The pool weight is the sum of all thread weights.
The proof uses binary integer arithmetic and a natural-number variant.

A successful ordinary step decreases its thread weight.
A barrier arrival consumes one unit of the barrier's reserved credit.
A release consumes the waiting credit of every resumed participant.
Release has a selected waiting participant, so it strictly decreases the pool weight.
The positive-step invariant applies to current controls and saved barrier resumes.
Initialization establishes this invariant, and every successful action preserves it.

Every successful trace has a structural transition bound.
Its transition count plus final variant cannot exceed the initial variant.
An infinite sequence of successful actions is impossible from a positive initial state.
These bounds do not require a source safety proof.
They do not establish that an unfinished state has a successful action.

## Enabled actions

The local safety condition requires a successful next step for every indexed, nonwaiting, unfinished thread.
It accounts for the actual context, environment, memory, and operation checks.
A program proof must establish this condition at every reachable state.
Interference can invalidate a load or change its control result.
The model does not infer safety from a finite successful schedule.

The uniform participation condition applies whenever a thread waits at a barrier.
Each block peer must have the matching occurrence and generation, or be nonwaiting and unfinished.
A finished peer or a different pending token violates this condition.
Program proofs must establish the condition at every reachable state.
It is separate from device memory visibility.

If a nonwaiting unfinished thread exists, its safety proof supplies an advance action.
Otherwise, an unfinished state has a pending wait.
Uniform participation then gives matching arrivals for every peer in that block.
Valid block coverage and capabilities supply a successful release action.
Thus these conditions give an enabled action for every unfinished state.

## Derived certificates and completion

The structural certificate constructor uses the proved pool variant and enabled-action law.
The initialization constructor also derives pool validity and positive saved loop steps from checked initialization.
Neither constructor accepts an arbitrary search-supplied variant.
The caller supplies proofs of reachable-state safety and uniform participation.

The existing progress laws apply to these certificates.
Every maximal finite execution finishes, and a complete run exists from every reachable prefix.
Every fair paused execution eventually finishes.
The target must separately justify physical progress and correspondence with modeled transitions.
No full-grid residency premise is necessary for these modeled laws.

## Validation and remaining conditions

The checkpoint adds 31 named results and two proof-valued certificate constructors to the assumption audit.
The full audit covers 936 results without global axioms.
The [collective rank regressions](../test/ir/CollectiveRankRegression.v) check an actual two-thread block barrier.
They prove all reachable-state safety and uniformity conditions for that program.
The examples also reject mismatched tokens, early thread exit, and unknown storage.

```sh
make collective-rank-regression
make regression
python3 ci/check_assumptions.py
```

Complete operational thread-state commutation and phase reduction under proved ownership and interference conditions.
Complete static validation and normalized external MLIR AST correspondence.
Connect generic program admission to these safety and participation proofs.
Compiler, ABI, launch, visibility, and physical progress conformance remain explicit external obligations.
