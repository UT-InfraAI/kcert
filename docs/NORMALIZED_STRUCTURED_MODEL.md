# M1 normalized SCF regions and terminators

Date: 2026-10-04. This document records correspondence for nested structured bodies.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
Use the [normalized primitive model](NORMALIZED_PRIMITIVE_MODEL.md) for primitive instruction declarations.

## Normalized region data

[NormalizedStructured.v](../src/spec/ir/NormalizedStructured.v) retains block counts, typed block arguments, region attributes, nested instructions, and terminators.
The selected regions have one block.
Unknown instructions, unsupported attributes, and other block counts cause rejection.
Parsing and normalization must preserve this structure and all operation data.

Each region adds fresh block arguments to its parent scope.
Argument type decoding supplies the selected normalized type correspondence.
The decoder translates the complete body and checks the resulting internal region.
Successful decoding supplies both a structural correspondence and a relational typing proof.
The region arguments have valid types and unique SSA identifiers.

## Branches and loops

An `scf.if` declaration must have two regions and no additional attributes.
Its condition, results, and typed annotations use the same static checks as the internal instruction.
Both regions must have no block arguments and end with `scf.yield`.
The decoder examines both branches.

An `scf.for` declaration must have one region.
It can have no attributes or exactly one of these attributes:

- `loop_annotation` with an unroll count from 2 to 64
- `kcert.phase_staging = 1 : i32`, added only by `contraction.tf32_phase_staged`
- `kcert.row_packed = 1 : i32`, added only by `contraction.tf32_row_packed`

The decoder checks the advisory attributes and then discards them, so they have no execution semantics.
Native selection reads them to choose a printed kernel.
Each native variant has its own attribute key.
This restriction selects the default signed comparison and excludes `unsignedCmp`.
The operand order is lower bound, upper bound, step, and initial carried values.
The body arguments are the index induction variable and the declared carried values.
The body must yield the declared result types.

Fresh block arguments preserve captured outer bindings.
After either instruction, only declared results enter the outer scope.
The correspondence theorem preserves exact result identifiers and existing bindings outside those results.
Nested loops, nested branches, and memref carried values use the same rules.

## Terminators

The decoder distinguishes `func.return`, `gpu.return`, and `scf.yield`.
The surrounding function or structured instruction supplies the expected kind and result types.
A return cannot replace a yield or the other function's return kind.
Terminator operands must have the declared types.
Terminators have no results, regions, or additional attributes.

A terminator ends its represented block.
The normalized representation does not permit subsequent operations in that block.
The normalizer must reject an external structure that cannot satisfy these rules.
Function declaration checks must still restrict GPU entries to no return values and reference functions to scalar return values.

## Guarantees and remaining work

The mutual soundness theorem covers normalized regions, sequential bodies, and structured instructions.
It connects nested source declarations to exact internal instruction structure and typed SSA scopes.
Successful region decoding gives a typed body under fresh, valid block arguments.
Primitive names and attributes keep the [primitive correspondence](NORMALIZED_PRIMITIVE_MODEL.md) guarantees.

The two decoders cover the selected body instructions and their terminators.
The [declaration model](NORMALIZED_DECLARATION_MODEL.md) now checks the four module and function envelope operation names.
It also connects static attribution declarations to decoded entry arguments.
The minimum model now supplies collective source families and the complete conditional target interface.

Source safety, ownership, uniform barrier participation, and progress remain separate proof conditions.
External parsing, normalization, compiler, ABI, launch, visibility, and physical progress correspondence remain explicit premises.
The new decoder does not extend the public integer registry.

## Validation

The checkpoint adds 15 named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [normalized structured regressions](../test/ir/NormalizedStructuredRegression.v) contain 34 examples.
They check nested control flow, carried memrefs, all three terminator kinds, result scope, and typed correspondence evidence.
They reject wrong conditions, argument capture, repeated arguments, malformed yields, unsupported attributes, extra blocks, and incorrect terminators.

```sh
make normalized-structured-regression
make regression
python3 ci/check_assumptions.py
```

## Current assembly status

The [minimum A100 model](MINIMUM_A100_MODEL.md) now connects these foundations to normalized invocation, universal source families, and conditional native acceptance.
External parser, compiler, ABI, inspection, device visibility, and physical progress correspondence remain explicit premises.
Public registry and backend adapter migration remain M2 and M3 work.
