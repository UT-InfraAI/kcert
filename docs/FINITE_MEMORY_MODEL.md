# M1 finite caller-memory tables

Date: 2026-10-03. This document records complete allocation tables and derived canonical mapping coverage.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
Use the [byte-trace checker](BYTE_TRACE_ADMISSION.md) for access and observation conditions.

## Allocation table

[FiniteMemory.v](../src/spec/machine/FiniteMemory.v) constructs logical byte memory from a finite allocation table.
Each entry contains an allocation identity, the allocation object, and its canonical virtual base.
A lookup returns the first entry with the requested identity.
The checker rejects all duplicate identities, including equal entries and dead entries.
With distinct identities, each listed entry has its exact lookup result.
An identity absent from the table has no allocation.

The table constructs a canonical binding for every live allocation.
It retains dead allocations in logical memory and excludes them from native bindings.
The coverage theorem applies to all live table entries, including allocations that the program does not access.
Ordinary aliased descriptors refer to one allocation entry and share its canonical binding.

The table defines the complete modeled caller memory.
Its coverage proof does not establish correspondence with an external caller or unlisted physical allocations.
An invocation contract must supply that correspondence and the argument bindings.
The table does not create scratch allocations or establish their ownership and lifetime.

## Checks and derived laws

The memory checker combines identity uniqueness with the existing canonical binding checks.
These checks establish live allocation validity, representable native ranges, alignment, and disjoint ranges within each memory domain.
Different owned memory domains can use equal numeric addresses.
Dead entries can share a numeric range with a live entry because dead allocations permit no access.

A successful memory check implies full live-allocation coverage and allocation separation.
This proof supplies the separation premise for general reference-trace visibility correspondence.
The combined finite trace checker checks the complete caller table before the byte trace.
An empty trace cannot hide an invalid live allocation or a duplicate entry.

The reference-trace admission theorem uses a checked caller table and the conflict check.
It derives combined trace admission without a separate function-valued coverage premise.
All existing trace requirements still apply.
Publication provenance, valid launch owners, scheduling laws, and universal source admission remain separate obligations.

## Validation and remaining obligations

The checkpoint adds eight named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [finite-memory regressions](../test/ir/FiniteMemoryRegression.v) contain 24 examples.
They check duplicate identities, physical and native overlap, unused allocation coverage, dead entries, address boundaries, ordinary aliases, and actual block communication.
The tests compare the new caller table with the existing fixture memory pointwise.
They require no functional-extensionality axiom.

```sh
make finite-memory-regression
make regression
python3 ci/check_assumptions.py
```

Complete full grid coverage, argument binding, static scratch allocation, and resource checks.
Keep physical caller correspondence and backend translation as explicit premises.
Complete scheduling, progress, evaluator correspondence, and static validation before minimum model completion.
