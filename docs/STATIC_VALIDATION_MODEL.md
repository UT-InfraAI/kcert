# M1 static validation of internal structured IR

Date: 2026-10-03. This document records static type and SSA checks for the selected internal language.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
Use the [compiler contract](COMPILER_CONTRACT.md) for the selected MLIR fragment.

## Types and SSA bindings

[StaticTypes.v](../src/spec/ir/StaticTypes.v) supplies decidable scalar and memref type equality.
Memref constraints use one offset, ranked extents, element strides, storage width, and memory space.
Known offsets and extents must be nonnegative and representable by the selected index contract.
Known strides must be positive and representable.
The number of extents and strides must match.
A dynamic constraint does not assert a known value.

Identity types also retain the row-major requirement and its canonical partial static strides.
The [normalized type model](NORMALIZED_TYPE_MODEL.md) supplies selected external type correspondence.

The static environment maps each visible SSA identifier to one type.
Fresh bindings reject repeated identifiers and preserve previous bindings.
Operand checks require exact types and arity.
The soundness laws give relational typing evidence from successful checks.
The laws also prove unique results and scope preservation.

## Instruction schemas

[StaticOperations.v](../src/spec/ir/StaticOperations.v) checks scalar, memory, view, identity, and barrier instructions.
Scalar schemas use the existing validated operation declarations for all 21 arithmetic names.
Loads and stores require one index operand per memref dimension.
Stores require the memref element type.
Dimension queries require an index operand and produce an index result.

Casts preserve element width, memory space, and rank.
Known source and destination layout constraints must agree.
Rank-preserving subviews check mixed index operands, lengths, nonnegative static offsets and sizes, and positive static steps.
Static layout inference checks known destination offsets, extents, and strides.
Dynamic operands must have index type.

GPU identity schemas produce index values and reject operands and unsupported properties.
Barrier schemas have no operands, results, or properties.
All three identity axes are represented.
These checks do not assert hardware conformance or uniform barrier participation.

## Nested regions and function bodies

[StaticStructured.v](../src/spec/ir/StaticStructured.v) checks each instruction in sequence.
An operand must be visible before its use.
An instruction adds only its declared results to the outer environment.
Existing bindings cannot change.
Region-local results cannot enter an outer scope through an undeclared result.

An `scf.if` condition must have type `i1`.
Both branches must yield the declared result types.
Each branch uses the same outer environment.
The checker examines both branches regardless of runtime branch selection.

An `scf.for` uses index bounds, step, and induction type.
Its initial values, carried arguments, yields, and results must have the declared types and arity.
The induction variable and carried arguments must be fresh in the body scope.
After the loop, only declared results enter the outer scope.
Function-body validation checks fresh parameters, parameter types, return types, and the final return terminator.

## Limits and remaining work

Static typing does not prove initialized reads, memory bounds, defined arithmetic, or absence of poison.
It also does not prove positive runtime loop steps, collective safety, ownership, or barrier uniformity.
The [canonical phase model](PHASE_SCHEDULE_MODEL.md) uses separate source proofs for those execution conditions.

This checkpoint checks internal bodies.
Normalized MLIR correspondence must still map external operations, types, attributes, regions, symbols, and function declarations to these checked bodies.
Module symbols and function attributes remain part of that work.
The public integer registry still uses its existing admission path.
Compiler, ABI, allocation, launch, and physical-device correspondence remain explicit premises.

## Validation

The checkpoint adds 40 named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [static regressions](../test/ir/StaticValidationRegression.v) contain 45 examples.
They cover all scalar schema families, memory types, cast constraints, subview inference, nested scope, and carried memrefs.
They also reject invalid branches, forward references, duplicate bindings, wrong terminators, and incompatible index contracts.

```sh
make static-validation-regression
make regression
python3 ci/check_assumptions.py
```
