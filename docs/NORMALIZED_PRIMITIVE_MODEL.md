# M1 normalized primitive MLIR correspondence

Date: 2026-10-03. This document records primitive operation decoding and its correspondence proofs.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
Use the [normalized type model](NORMALIZED_TYPE_MODEL.md) for external type data.

## Normalized declaration data

[NormalizedPrimitive.v](../src/spec/ir/NormalizedPrimitive.v) retains operation names, typed operands, typed results, attributes, region counts, and static site identities.
Its selected table contains 41 primitive operation names.
These include the 31 integer and memory names and ten additional floating-point names.
The [floating admission model](FLOATING_ADMISSION_MODEL.md) records the extended schemas and target conditions.
SCF instructions, terminators, and module declarations require subsequent correspondence layers.

Typed annotations are decoded before instruction construction.
Every operand annotation must match the visible SSA binding.
Every result annotation must match the type produced by the checked instruction.
Fresh-result checks reject repeated definitions.
Instructions with unexpected regions cause rejection.

The normalizer must retain all semantic attributes.
It must assign static site identities from actual operation positions.
The collective initializer separately checks unique barrier sites.
This normalized representation does not prove an arbitrary parser or normalizer correct.

## Names, attributes, and operands

The decoder maps each selected name to its specified instruction code.
A relational schema records that code, its attributes, operand order, result types, and internal instruction.
Successful decoding establishes that schema and relational instruction typing.
The scope theorem preserves bindings outside the declared results.

Integer literals use their bitvector interpretation at the declared width.
The literal attribute type must match the result type.
Comparisons retain the selected predicate.
Arithmetic overflow attributes use the existing declaration validator, which rejects unsupported flags.
Unknown or duplicate attributes cause rejection.

GPU identities retain their dimension and operation kind.
They reject unsupported annotations and operand lists.
Barriers retain their assigned static site and have no operands, results, or properties.

MLIR stores place the stored value before the memref operand.
The decoder maps that order to the internal store instruction's view and value fields.
Loads and dimension queries retain their source and index operands.
Casts retain the decoded destination type.

Subview attributes provide static offsets, sizes, and strides in canonical key order.
The normalizer must establish that order without changing attribute meaning.
Each dynamic entry consumes one operand from its corresponding operand segment.
The decoder rejects missing or unused dynamic operands.
The static checker then checks index types, rank, inferred constraints, and result compatibility.

## Guarantees and remaining work

The decoder's soundness theorem proves selected name membership, normalized type correspondence, exact operand typing, instruction-schema correspondence, and result typing.
It also proves that a successful primitive has no regions.
These guarantees apply to the explicit normalized declaration supplied to the checker.
They do not replace the external parsing and normalization correspondence obligation.

The normalized structured and declaration modules now check nested SCF regions and selected function or module declarations.
Source safety, barrier uniformity, ownership, and progress remain separate proof obligations.
Compiler, target visibility, ABI, launch, and device correspondence remain explicit premises.
The public integer registry keeps its existing admission path.

## Validation

The checkpoint adds 12 named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [normalized primitive regressions](../test/ir/NormalizedPrimitiveRegression.v) contain 41 examples.
They cover all 31 selected names, all identity axes, signed literal representation, store ordering, and mixed subview segments.
They also reject incompatible annotations, repeated results, unsupported attributes, extra regions, bad ranks, and malformed operand lists.

```sh
make normalized-primitive-regression
make regression
python3 ci/check_assumptions.py
```

These changes do not admit a new optimized kernel or extend the public integer registry.

## Current assembly status

The [minimum A100 model](MINIMUM_A100_MODEL.md) now connects these foundations to normalized invocation, universal source families, and conditional native acceptance.
External parser, compiler, ABI, inspection, device visibility, and physical progress correspondence remain explicit premises.
Public registry and backend adapter migration remain M2 and M3 work.
