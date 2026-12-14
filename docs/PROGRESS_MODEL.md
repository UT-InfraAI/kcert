# M1 maximal executions and progress certificates

Date: 2026-10-03. This document records progress laws over actual collective thread transitions.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
Use the [barrier model](BARRIER_MODEL.md) for waiting and release behavior.

## Certificate obligations

[Progress.v](../src/spec/machine/Progress.v) defines reachable states through successful actual traced actions.
Completion means that every thread has finished and no thread has a pending barrier wait.
A finished pool cannot execute another successful action.
A finite execution is maximal when its final state has no enabled successful action.

A progress certificate supplies a natural-number variant over collective states.
Every successful action from a reachable state must strictly decrease that variant.
Every reachable unfinished state must have an enabled successful action.
Both conditions require proofs.
The certificate has no unchecked flag or search-supplied invariant assertion.

A finite successful schedule does not supply a progress certificate.
Program proofs must justify termination, defined execution, and uniform barrier participation.
The enabled-action condition cannot hold for a reachable unfinished state whose only actions fail or remain blocked.
The decreasing variant cannot hold for an infinite sequence of successful transitions.
These obligations belong to source admission and legality proofs, not to the GPU architecture contract.

## Finite and paused executions

Every successful finite run has at most the initial variant's number of actual transitions.
A complete run exists from each reachable state.
Every maximal finite execution finishes.
Complete launch coverage is preserved.
No infinite sequence of successful actions can satisfy the certificate.

A paused execution can contain clock steps with no action.
Such a step keeps the state and has no events.
Its fairness condition requires a future actual transition whenever the current state is unfinished.
The variant never increases during pauses and decreases during actual transitions.
Every fair paused execution eventually finishes, including all threads and pending waits.

This fairness condition states the eventual-transition premise used by the proof.
An execution that pauses forever while unfinished violates it.
A completed execution can pause forever.
Physical scheduling progress needs an additional target premise and faithful correspondence with this modeled execution.
The model does not require full-grid residency.

## Validation and remaining obligations

The checkpoint adds 16 named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [progress regressions](../test/ir/ProgressRegression.v) contain 15 examples.
They construct a proved certificate for an actual initialized return-only kernel.
Its reachable states are characterized, and all successful actions are checked in the proof.

The examples check maximal completion, a nonmaximal unfinished prefix, a transition bound, and rejection of a constant variant.
They also check finite pauses, permanent unfinished pauses, completed pauses, complete grid preservation, and exclusion of infinite successful transitions.

```sh
make progress-regression
make regression
python3 ci/check_assumptions.py
```

The [thread correspondence model](THREAD_CORRESPONDENCE_MODEL.md) derives enabled actions for successful prefixes of terminating noncollective execution.
Derive collective certificates using interference conditions and uniform barrier laws.
Connect operational scheduling and phase reduction to the reference commutation laws.
The [typed view model](TYPED_VIEW_MODEL.md) now supplies integrated memref instructions and carried values.
Complete static validation and external AST correspondence.
These progress laws do not extend public compiler source admission or discharge physical target progress.

The [thread rank model](THREAD_RANK_MODEL.md) derives a finite transition bound from syntax and positive saved loop steps.
The [collective rank model](COLLECTIVE_RANK_MODEL.md) now derives certificates from this measure, reachable-state source safety, and uniform barrier conditions.
