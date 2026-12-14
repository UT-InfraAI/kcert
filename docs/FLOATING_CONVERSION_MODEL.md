# Floating-point comparisons and conversions

Date: 2026-10-05.
The initial floating-point baseline remains incomplete.
This checkpoint supplies pure comparison and conversion computations with numerical reference proofs.
Primitive dispatch, normalized admission, GPU contracts, scheduling, and conditional acceptance remain open.

## Computation scope

[FloatingConversions.v](../src/spec/ir/FloatingConversions.v) implements these operations:

| Operation | Semantics |
| --- | --- |
| Comparison | All 16 scalar MLIR predicates, including ordered and unordered predicates |
| Format conversion | FP16 and FP32 conversion with an explicit reference rounding mode |
| Integer to floating point | One rounding step from an exact signed or unsigned integer value |
| Floating point to integer | Truncation toward zero, followed by a signed or unsigned range check |

The computations reject invalid floating-point representations.
Format conversion preserves zero and infinity signs.
Arithmetic NaNs use the reference encoding.
The later target contract can permit other NaN encodings through the selected result relation.

Floating-point to integer conversion returns typed poison for NaNs, infinities, and integers outside the destination range.
The range check applies after truncation.
For example, unsigned conversion of `-0.5` returns zero, but unsigned conversion of `-1.0` returns poison.
The admitted integer widths are 1, 8, 16, 32, and 64 bits.
The operation wrapper must supply the correct signed or unsigned source interpretation for integer to floating-point conversion.

Comparison and conversion compatibility proofs permit input NaN encoding changes.
These changes cannot alter comparison results, deterministic format conversion results, or integer conversion poison.
Selection and storage must still preserve actual selected bits.

## Numerical proofs

[FloatingConversionBridge.v](../src/spec/numerics/FloatingConversionBridge.v) proves correspondence with the pinned Flocq definitions.
The proofs cover both formats and all five reference rounding modes.
Finite comparisons agree with real-number ordering.
Finite integer conversion agrees with real-number truncation toward zero.
Format conversion and integer conversion to floating point agree with Flocq normalization and rounding.

These proofs do not establish physical GPU conformance.
Reference mode support does not imply target mode support.
The shared computations and their validity, totality, poison, and compatibility proofs have zero global axioms.
The numerical bridge uses only the four existing reviewed mathematical foundations.
The checkpoint adds no global GPU or compiler assumption.

## MLIR specification boundary

The reference follows the pinned MLIR 22.1.8 operation schemas and LLVM conversion semantics.
`arith.extf` requires a wider destination format.
`arith.truncf` requires a narrower destination format and can specify a rounding mode.
`arith.sitofp` and `arith.uitofp` use the backend default rounding mode.
`arith.fptosi` and `arith.fptoui` truncate toward zero.
LLVM assigns poison when the integer result cannot fit.
See the [LLVM conversion specification](https://llvm.org/docs/LangRef.html#conversion-operations) and [MLIR arithmetic operations](https://mlir.llvm.org/docs/Dialects/ArithOps/).
The normalized admission layer must enforce these schemas and reject unsupported attributes.

## Validation

The strict audit retains all 1,304 previous entries and adds all 22 constants from the new shared module.
It now checks 1,326 results without global axioms.
The numerical audit adds all 11 constants from the new numerical module.
It checks 72 constants: 23 closed entries and 49 entries with exact reviewed mathematical dependencies.

[FloatingConversionRegression.v](../test/ir/FloatingConversionRegression.v) contains 47 assertions.
Four assertions each check all 16 comparison predicates for equal, less, greater, and unordered operands.
Other assertions check signed zeros, infinities, subnormals, rounding ties, overflow, invalid representations, and integer conversion boundaries.

Run the focused check:

```sh
make floating-conversion-regression
```

Connect these computations to the shared instruction schemas next.
The [roadmap](COMPILER_REFERENCE.md) retains the complete initial baseline gate.
