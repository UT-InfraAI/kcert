# M1 checked byte traces

Date: 2026-10-03. This document records combined byte checks for one supplied trace.
Use the [visibility model](VISIBILITY_MODEL.md) for target laws and typed observations.
Use the [canonical binding model](ADDRESS_BINDING_MODEL.md) for native addresses.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.

## Checker conditions

[TraceAdmission.v](../src/spec/machine/TraceAdmission.v) combines six checks:

- Valid canonical allocation mappings.
- Valid access metadata, scalar types, scalar ranges, full byte counts, and canonical byte values.
- Agreement of load and store values with the selected byte representation.
- Absence of unordered byte conflicts.
- Agreement of read bytes with the independent sequential byte witness.
- Resolution of a native address for each recorded memory access.

The access metadata check includes allocation existence, lifetime, domain, base, permissions, bounds, and alignment.
It checks workgroup and private ownership through the existing domain rules.
It does not verify that an owner belongs to the launch.
Publication records have no byte access or scalar value.

The access and value checkers have soundness and completeness proofs for their stated predicates.
The conflict checker remains conservative.
The combined checker has a soundness proof.
Success applies to the supplied memory, bindings, configuration, and trace.

## Derived guarantees

Every accepted trace has a constructive witness admitted by each portable visibility contract.
Every recorded access resolves a native address within pointer bounds and full access bounds, with the required alignment.
The read-value theorem connects admitted target visibility to the reconstructed scalar value.
These guarantees do not call the source evaluator to define target execution.

Every faithful reference trace with full caller mapping coverage and a successful conflict check passes the combined checker.
The proof derives allocation separation from canonical bindings and coverage.
It derives access metadata, recorded values, and the byte witness from the reference execution relation.
This theorem applies to all such trace derivations.

## Separate execution and invocation conditions

The combined checker does not give a source certificate for all inputs and schedules.
A program proof must establish its conditions for every permitted execution.
Scheduling independence, uniform barrier progress, and compiler correspondence remain separate obligations.

A publication must come from a legal collective release with the correct block, participants, and dynamic occurrence.
The byte checker does not establish that origin.
A regression supplies a raw publication record whose site has no connection to a program.
Its byte checks succeed; physical program admission still needs publication provenance.

Launch binding must establish the complete set of owners and their physical identities.
A regression supplies a global access from an owner outside the represented launch.
Global-domain byte checks accept its metadata; invocation admission must reject the owner mismatch.

Each accessed allocation needs a resolved native mapping.
Complete caller-memory coverage is a separate premise, including live allocations absent from this trace.
A regression omits an unused workgroup allocation from the mappings.
Its recorded global accesses pass, but the full caller-coverage predicate fails.

Device visibility conformance, native address translation, compiler preservation, and launch fidelity remain explicit external premises.
The checker does not inspect page tables, machine instructions, or device execution.
No new kernel enters the public registry.

## Validation and next work

The checkpoint adds 14 named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [trace admission regressions](../test/ir/TraceAdmissionRegression.v) contain 26 examples.
They include actual block communication and mixed-width execution.
They reject false bases and domains, dead allocations, permission errors, bounds and alignment errors, missing bytes, poison, false values, and unordered conflicts.
They also reject unavailable initial bytes, future or stale values, and missing or duplicate mappings.

```sh
make trace-admission-regression
make regression
python3 ci/check_assumptions.py
```

The [memory-layout model](MEMORY_LAYOUT_MODEL.md) supplies the selected A100 byte configuration.

Next, complete full invocation binding and trusted target trace admission.
Bind publication origins and owners to legal execution.
Complete scheduling, progress, evaluator correspondence, static validation, and the remaining A100 instance gates before model completion.
