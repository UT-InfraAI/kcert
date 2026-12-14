# M1 byte ownership and canonical phase execution

Date: 2026-10-03. This document records ownership-derived source conditions and deterministic phase execution.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
Use the [operational confluence model](OPERATIONAL_CONFLUENCE_MODEL.md) for universal modeled result comparison.

## Byte ownership

[OwnershipFrontier.v](../src/spec/machine/OwnershipFrontier.v) assigns one permission to each byte address in each memory domain.
A permission permits shared reads or gives exclusive access to one physical owner.
Each enabled access must satisfy the permission at every byte in its complete interval.
The policy can change with the collective state and its barrier phase.

Overlapping reads can use shared-read permissions.
A write requires exclusive permission.
Two accesses from distinct owners cannot conflict when both satisfy the same policy.
The launch validity proof gives distinct physical owners for distinct participant indices.
Actual access events supply their physical owner identities.

The ownership constructor derives frontier independence from these conditions.
Safety and uniform participation remain separate source proofs at every reachable state.
The constructor does not turn an unsuccessful access into a successful access.
The policy uses effective byte addresses and preserves the meaning of ordinary descriptor aliases.
Physical allocation mapping and separation still use the binding and invocation contracts.

## Canonical phase scheduler

[PhaseSchedule.v](../src/spec/machine/PhaseSchedule.v) selects the first listed unfinished participant's block.
It advances the first runnable thread in that block.
If no thread in that block is runnable, it selects the unfinished participant's block release.
After the block finishes, it selects the next unfinished block.
The order follows the admitted participant list.

The selector's index laws prove membership, first-position selection, and absence of a matching participant.
Under source safety, participation, and launch validity, each selected action succeeds.
A release retains the original dynamic occurrence and full-block readiness checks.
Threads in another block do not supply arrival evidence for this block.

The executable phase runner records its actual schedule, final state, and events.
Its erasure theorem gives the same result through the ordinary collective scheduler.
The structural variant supplies enough fuel for a complete run.
The bound is symbolic and can exceed the number of actions executed.
Fuel exhaustion does not imply a hardware deadlock.

## Universal reference result

The constructed reference is complete and has a proved finite transition bound.
It agrees with every maximal schedule admitted by the same source certificate.
Agreement compares final memory contents, exact thread pools, and publications within each block.
The result uses actual typed operations and barrier transitions.

This checkpoint supplies operational phase construction and ownership-derived schedule independence.
The minimum model connects canonical execution to the checked normalized source representation.
The external parser must produce that exact representation.
Physical target visibility, progress, compiler, ABI, and launch correspondence remain explicit conformance premises.

## Validation

The checkpoint adds 17 named results and one ownership certificate constructor to the assumption audit.
The full audit covers 936 results without global axioms.
The [phase scheduler regressions](../test/ir/PhaseScheduleRegression.v) contain 17 examples.

The examples check shared reads, exclusive writes, byte boundaries, actual store events, and an ownership-derived source certificate.
They also check exact fuel limits, partial arrivals, complete blocks, mismatched occurrences, and canonical shared-memory outputs of 43 and 42.
The two-block reference finishes the first block before it executes the second block.
The closed barrier certificate compares the constructed reference against every maximal modeled schedule.

```sh
make phase-schedule-regression
make regression
python3 ci/check_assumptions.py
```

These laws do not extend the public integer registry or implement a new optimized kernel.

The [static validation model](STATIC_VALIDATION_MODEL.md) now checks internal instruction types, fresh SSA bindings, and nested region scopes.
Normalized declaration checks and selected AST correspondence now connect through the minimum model.

## Current assembly status

The [minimum A100 model](MINIMUM_A100_MODEL.md) now connects these foundations to normalized invocation, universal source families, and conditional native acceptance.
External parser, compiler, ABI, inspection, device visibility, and physical progress correspondence remain explicit premises.
Public registry and backend adapter migration remain M2 and M3 work.
