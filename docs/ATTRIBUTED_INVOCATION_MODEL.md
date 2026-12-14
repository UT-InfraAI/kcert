# M1 invocation execution with static attributions

Date: 2026-10-03. This document records full invocation binding and scratch retirement in the internal model.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
Use the [attribution model](STATIC_ATTRIBUTION_MODEL.md) for declared layouts and exact owner coverage.

## Initialization

[AttributedInvocation.v](../src/spec/machine/AttributedInvocation.v) connects checked caller memory, typed parameters, and static scratch to the complete launch initializer.
The supplied contexts must contain each thread of each declared block exactly once.
Each parameter receives the supplied actual value with its declared type.
The argument checker uses the caller's global allocations.
Ordinary aliased memref parameters can refer to the same allocation.

Each workgroup attribution has one reservation per block.
Each private attribution has one reservation per thread.
The complete allocation table must have fresh identities, valid canonical mappings, and separate ranges within each owner domain.
The attribution checker requires exact declaration and owner coverage.
The binder adds each owner's exact descriptor to that thread's environment and preserves all parameter bindings.

The initialization laws expose actual arguments, participants, thread states, descriptors, and complete memory coverage.
They establish internal correspondence with the supplied declarations and reservations.
External caller and MLIR function correspondence remain separate obligations.

## Execution and lifetime

The executor runs the actual collective thread transitions with the supplied finite schedule.
It requires every thread to finish without a pending barrier wait.
It then checks the resulting byte trace against the complete allocation table.
Conflicting unordered accesses, invalid byte observations, and incorrect mappings fail that check.
A short schedule gives evaluator exhaustion.
It cannot return a completed invocation.

Scratch remains live throughout the successful reference trace.
After execution and trace checks succeed, the model marks every reserved scratch allocation dead.
The retirement laws give each allocation's retained owner, base, size, and final contents.
Retirement preserves the caller's final allocation values and all completed thread states.
The returned state still contains the complete launched grid.

A target visibility witness uses the initial extended memory and the actual trace.
It does not use retired allocations as the initial read sources.
The selected A100 contract supplies one such modeled witness.
Physical device conformance is an additional premise.

## Validation and remaining obligations

The checkpoint adds 15 named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [invocation regressions](../test/ir/AttributedInvocationRegression.v) contain 16 examples.
They include private store/load execution, shared communication through a barrier, two arrival orders, and final global results.
They also check unused scratch retirement, missing and extra owners, parameter shadowing, uninitialized reads, and conflicting shared writes.

```sh
make attributed-invocation-regression
make regression
python3 ci/check_assumptions.py
```

Add resource checks and trusted target instance binding.
Complete scheduling laws, progress, phase reduction, evaluator correspondence, static validation, and external AST correspondence.
Finite schedule success does not prove success for all permitted schedules or all valid inputs.
These results do not extend the public compiler's source admission.
