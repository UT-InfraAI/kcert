# M1 faithful access events and reference traces

Date: 2026-10-03. This document records byte-access events for the current reference thread and barrier transitions.
The [barrier model](BARRIER_MODEL.md) supplies block participation, arrivals, and releases.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.

## Scope

The model records each successful load, store, and barrier release during a supplied schedule.
Memory events contain the physical owner, access mode, allocation identity, memory domain, allocation base, relative offset, storage width, value, and bytes.
Publication events contain the released block, dynamic occurrence, and participating owners.
The trace stores events in execution order.

| Module | Responsibility |
| --- | --- |
| [AccessEvents.v](../src/spec/machine/AccessEvents.v) | Typed access instrumentation, exact intervals, canonical bytes, access safety, and read/write effects |
| [Trace.v](../src/spec/machine/Trace.v) | Thread access projection, SSA read bindings, collective events, trace execution, erasure, and whole-trace memory effects |

These modules use the existing evaluators.
Instrumentation evaluates pure helpers on the same input state.
It does not perform physical memory operations.
Removing events gives exactly the original execution outcome, including failures.
The model does not extend executable source admission.

## Access and memory correspondence

A load event records the actual initialized bytes read from reference memory.
Its value is the typed decoding of those bytes with the selected byte order.
The thread proof connects this value to the new SSA binding.
A store event records the bytes encoded from the actual typed store value.
The memory proof identifies the exact allocation and cell update.

The access interval starts at allocation base plus byte offset.
Its length is the selected storage width: one, two, four, or eight bytes.
Successful events have valid ownership, permissions, alignment, allocation bounds, address bounds, canonical bytes, and a well-formed typed value.
Different descriptors that share an allocation keep the same allocation identity in their events.
Partially overlapping aliases have their actual byte intervals and widths.

Store framing proves that other allocations and bytes outside the write interval do not change.
The whole-trace theorem accounts for memory through read, write, and publication steps.
Read and publication steps keep memory unchanged.
Successful transitions without events also keep memory unchanged.
Thus silent control transitions cannot hide memory updates in this fragment.

## Schedule and publication correspondence

One successful action produces no event, one memory event, or one publication event.
Identity queries, scalar instructions, region control, and barrier arrivals are silent.
A block release produces its actual new publication event.
The existing publication list stores the newest item first; the execution trace stores publications in chronological order.

Trace erasure preserves scheduled prefix execution and successful completion checks.
An unfinished completion schedule gives exhaustion.
Undefined accesses, unsupported operations, and blocked barriers keep their original outcomes.
A failed SSA result binding does not produce a successful transition event.
The trace API returns successful traces; it does not return a partial trace attached to a failure.

The reference trace relation describes memory effects only.
It does not validate arbitrary publication records as legal barriers.
Legal publications come from the proved collective driver and its release guards.
Caller memory and invocation binding are still necessary for physical use.

## Ordering and proof boundaries

Trace position gives the observed reference execution order.
It does not establish happens-before between different threads.
For example, two conflicting writes can appear in order in a successful reference trace.
Their order does not prove race freedom or optimization legality.
Ordering checks must use thread order, synchronization, ownership, and target laws.

The checkpoint proves event fidelity for the currently implemented transitions.
Future scratch creation and additional instructions need their own correspondence proofs.
Whole-program static validation and external MLIR correspondence are open.
The [ordering model](ORDERING_MODEL.md) adds logical order, checked byte conflicts, stable reference reads, and memory equivalence.
Hardware visibility, fair progress, and phase reduction are also open.
Capability flags and a successful trace cannot replace those proofs.

## Validation and next work

The checkpoint adds 39 named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [trace regressions](../test/ir/TraceRegression.v) contain 24 examples.
They cover exact communication traces, nested barriers, byte order, allocation bases, partial aliases, SSA failures, and distinct failure outcomes.
They also show that conflicting reference writes remain observable before race checks exist.

```sh
make trace-regression
make regression
python3 ci/check_assumptions.py
```

Logical happens-before, sound byte-conflict checks, stable reference reads, and memory equivalence laws are now recorded in the ordering model.
Use those results with target visibility contracts to prove phase reduction and progress.
Complete the remaining invocation, validation, correspondence, and A100 instance gates before model completion.
