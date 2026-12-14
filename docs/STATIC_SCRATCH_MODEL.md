# M1 scratch reservation and lifetime laws

Date: 2026-10-03. This document records owned allocation reservations and explicit retirement.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
Use the [invocation model](INVOCATION_MODEL.md) for current argument and caller binding.

## Owned reservations

[StaticScratch.v](../src/spec/machine/StaticScratch.v) constructs new workgroup or private allocations from supplied reservations.
Each reservation contains an allocation identity, owner, abstract base, canonical virtual base, and byte size.
A block owns a workgroup allocation.
A block and thread own a private allocation.
The reservation representation cannot select the global memory domain.

Every constructed allocation starts live, readable, writable, and uninitialized.
A missing initial byte has no value.
The visibility theorem gives the exact block or thread ownership condition.
An allocation in another owned memory domain can use equal numeric address ranges.
Different identities in the same domain must have disjoint ranges.

The extension appends constructed scratch entries to the complete caller table.
The finite-memory checker validates the complete result.
Its identity uniqueness condition proves that every scratch identity is fresh relative to caller identities.
Exact lookup laws supply each scratch allocation and retain every caller allocation.
Range, alignment, separation, and mapping coverage checks apply to the complete extension.

## Lifetime and caller framing

The reference-trace theorem uses the existing allocation-header preservation law.
Every checked reservation remains live with the same owner, base, and size throughout a successful reference trace.
Its cell contents can change through valid stores.
This theorem applies to all successful traces from the extended memory, including an empty trace.

Retirement sets the reserved allocations to dead states and retains their byte contents and other metadata.
All later byte accesses to a retired allocation fail the live-allocation check.
The caller-framing theorem applies to every caller entry and any supplied final memory.
Fresh identities ensure that retirement leaves those caller entries unchanged.

These laws describe reservations and retirement at the selected model boundary.
The current invocation initializer does not yet create or bind static scratch attributions.
Reservations must still correspond to function declarations, typed layouts, all required owners, and resource limits.
Allocation success and physical lifetime correspondence remain external deployment obligations.

## Validation and remaining obligations

The checkpoint adds eleven named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [scratch regressions](../test/ir/StaticScratchRegression.v) contain 22 examples.
They check freshness, duplicate identities, domain overlap, pointer bounds, alignment, zero-size allocations, and uninitialized reads.
They also execute stores and loads and reject accesses from foreign owners or after retirement.
Universal examples check trace lifetime and caller framing.

```sh
make scratch-regression
make regression
python3 ci/check_assumptions.py
```

Connect static attributions to complete owned reservations and typed environments.
Add resource checks and integrate allocation and retirement with invocation execution.
Complete scheduling, progress, phase reduction, evaluator correspondence, and static validation before minimum model completion.
