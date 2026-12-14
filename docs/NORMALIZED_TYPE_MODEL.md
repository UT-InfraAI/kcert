# M1 normalized MLIR types and identity layouts

Date: 2026-10-03. This document records selected type decoding and runtime identity-layout checks.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
Use the [static validation model](STATIC_VALIDATION_MODEL.md) for internal typing and SSA checks.

## Layout meaning

An MLIR memref without an explicit layout uses the identity layout.
Its multidimensional indices use row-major storage.
A strided layout instead uses its explicit offset and strides.
The [MLIR builtin specification](https://mlir.llvm.org/docs/Dialects/Builtin/#memreftype) defines this distinction.

Unknown static strides do not prove that a runtime descriptor has an identity layout.
For a two-dimensional identity view with extents `[M, N]`, the actual strides must be `[N, 1]`.
The modeled type now retains an explicit identity-layout requirement.
This requirement applies even when `M` and `N` are dynamic.

[RankedLayout.v](../src/spec/machine/RankedLayout.v) computes row-major strides and flattened offsets.
Its laws prove rank, positive strides under positive extents, offset bounds, and injective addresses for in-bounds indices.
Partial static inference retains each stride that the known inner extents determine.
Its soundness theorem applies to each runtime extent list that satisfies those known constraints.

## Runtime type checks

[Memref.v](../src/spec/machine/Memref.v) checks the identity requirement against actual descriptor extents and strides.
Successful casts preserve the complete descriptor and allocation identity.
They establish the declared element, space, extents, offset, strides, and identity requirement.
A cast to a known constraint can fail when the actual metadata differs.
The [MLIR cast specification](https://mlir.llvm.org/docs/Dialects/MemRef/#memrefcast-memrefcastop) describes such runtime assertions.

Padded strides fail an identity-layout assertion.
They can satisfy a compatible explicit strided type.
A cropped subview can keep its source strides and thus require a strided result type.
The check also applies to memref parameters, carried values, branch results, and function results through shared runtime typing.

The baseline retains nonnegative offsets and positive strides.
An empty identity layout with a derived zero stride falls outside that selected descriptor policy.
General strided layouts still use the declared source and backend layout conditions.
Ordinary descriptor aliases and canonical allocation mappings keep their existing meaning.

## Normalized type decoder

[NormalizedTypes.v](../src/spec/ir/NormalizedTypes.v) decodes explicit normalized MLIR type data.
It accepts the five selected signless integer widths, index, FP16, FP32, and ranked integer or floating-point memrefs in the three selected memory spaces.
Floating-point memrefs retain their format separately from storage width.
Memref elements use widths 8, 16, 32, or 64.
The decoder validates representable static constraints and exact rank.

Identity type decoding retains the identity requirement and inferred static strides.
Explicit strided type decoding retains its offset and stride constraints.
The decoder rejects signed or unsigned integer types, unsupported widths, unsupported layouts, and unsupported type forms.
Its soundness theorem supplies a relational correspondence between normalized types and internal types.
The corresponding internal type satisfies the static type validity predicate.

This checkpoint does not decode operations or module declarations.
Parsing and normalization must preserve the exact external type data.
The normalized type decoder does not prove an arbitrary MLIR parser correct.
The normalized primitive, structured, and declaration modules now supply the selected correspondence proofs.
Compiler and physical-device conformance remain explicit premises.

## Validation

The checkpoint adds 25 named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [layout and normalized type regressions](../test/ir/RankedLayoutRegression.v) contain 34 examples.
They check dense and padded dynamic layouts, runtime bindings, partial inference, cropped subviews, type decoding, and rejected type declarations.
The previous static body regressions also pass with the new layout requirement.

```sh
make ranked-layout-regression
make regression
python3 ci/check_assumptions.py
```

These changes do not extend the public integer registry or add an optimized kernel.

## Current assembly status

The [minimum A100 model](MINIMUM_A100_MODEL.md) now connects these foundations to normalized invocation, universal source families, and conditional native acceptance.
External parser, compiler, ABI, inspection, device visibility, and physical progress correspondence remain explicit premises.
Public registry and backend adapter migration remain M2 and M3 work.

The [floating admission model](FLOATING_ADMISSION_MODEL.md) records format correspondence, target separation, and scratch interpretation.
