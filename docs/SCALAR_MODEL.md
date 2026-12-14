# M1 scalar model

This document records the first M1 implementation.
The [compiler contract](COMPILER_CONTRACT.md) specifies the minimum language.
The [operation ledger](COMPILER_REFERENCE.md) records current and planned support.
The [style guide](DOCUMENTATION_STYLE.md) specifies prose rules and technical terms.

## Implemented scope

The scalar model gives checked declarations and evaluation for 21 selected arithmetic operation names.
It uses signless `i1`, `i8`, `i16`, `i32`, and `i64` types.
The caller selects 32-bit or 64-bit index interpretation.
Index values use modular arithmetic with that width.
The model has no GPU-name condition.

This implementation does not extend the executable integer registry.
It does not decode the legacy AST or external MLIR.
The [byte-memory foundation](BYTE_MEMORY_MODEL.md) supplies checked byte accesses and runtime memref descriptors.
The [structured interpreter](STRUCTURED_MODEL.md) connects scalar and byte-memory semantics through an internal representation.
The [launch-context model](LAUNCH_CONTEXT_MODEL.md) supplies physical identity queries with target geometry checks.

The [barrier model](BARRIER_MODEL.md) supplies collective reference execution.
Static validation, hardware visibility, full target instances, and registry migration are unfinished.
M1 is not complete.

| Module | Responsibility |
| --- | --- |
| [Scalar.v](../src/spec/ir/Scalar.v) | Types, canonical bitvectors, signed interpretation, typed poison, and normalization laws |
| [ScalarOps.v](../src/spec/ir/ScalarOps.v) | Operation signatures, permitted properties, constant payloads, and validation soundness |
| [ScalarSemantics.v](../src/spec/ir/ScalarSemantics.v) | Operand binding, arithmetic evaluation, defined-result checks, and result typing |
| [ExecutionOutcome.v](../src/spec/ir/ExecutionOutcome.v) | Returned, unsupported, exhausted, undefined, and blocked execution outcomes |

## Values and declarations

`Bits t z` has type `t` and a canonical unsigned bit pattern `z`.
Its well-formedness condition is `0 <= z < 2^width`.
`make_bits` gives the modular representation of a mathematical integer.
`signed_bits` interprets the same pattern as a two's-complement signed value.
`Poison t` keeps its scalar type.

Each scalar declaration has an opcode, operand types, one result type, and semantic properties.
The representation has no regions or additional results.
An external decoder must establish those structural conditions and preserve the specified semantic properties.
Constant payloads contain canonical integer-attribute bits.
The validator rejects out-of-range payloads instead of silently changing them.

`validate_scalar_operation` verifies these conditions:

- Binary operands have the same type as their result.
- Comparisons have matching operands and an `i1` result.
- Extensions increase integer width, and truncation decreases integer width.
- Index casts connect an integer type and `index`.
- Selection has an `i1` condition and matching value and result types.
- The declaration uses permitted properties and a valid constant payload.

Absent overflow flags and one explicit `none` flag are permitted on applicable operations.
Duplicate flags, nonzero overflow flags, `exact`, and unknown properties cause rejection.
Unknown scalar opcodes cause rejection.
Malformed runtime types, arities, and noncanonical values give an unsupported outcome.
They do not become MLIR undefined behavior.

## Evaluation and admission

Addition, subtraction, and multiplication return modular results.
Division and remainder use the operation's signed or unsigned interpretation.
Signed division truncates toward zero.
Signed remainder keeps the dividend's sign when its result is nonzero.
Bitwise operations act on the canonical patterns.

Shift counts use unsigned interpretation.
A count equal to or greater than the value width produces typed poison.
Signed right shift uses sign fill; unsigned right shift uses zero fill.
Extensions and index casts use signed or unsigned interpretation as specified by their opcode.
Truncation keeps the low result bits.

Selection ignores an unselected poison value.
A poison condition produces a poison result.
Poison values propagate through the other supported arithmetic operations.
A known zero divisor gives undefined behavior, including with a poison dividend.
Minimum-signed-value division by minus one also gives undefined behavior.

`scalar_defined_check` accepts only a checked operation with a defined bitvector result.
It also rejects minimum-signed-value remainder by minus one during initial admission.
The remainder evaluator returns zero for that case.
The additional restriction does not classify the operation as MLIR undefined behavior.
It stays until backend compatibility evidence permits broader admission.

A successful local check does not establish a whole-program certificate.
In particular, selection can safely ignore a poison operand.
Whole-program admission must still establish the baseline condition on executed poison-producing operations.
Exhaustion and blocking have distinct constructors.
The scalar layer does not supply structured execution or barrier scheduling.
Deadlock and divergence remain execution properties.

## Proofs and validation

The foundation proves bitvector bounds, normalization idempotence, modular addition, and preservation of bits through signed interpretation.
Checker soundness gives operation shape, property conditions, literal validity, and runtime operand validity.
Successful evaluation gives a result with the declared type and a well-formed value.
The defined-result checker implies successful bitvector evaluation with checked inputs.
Addition and multiplication have commutativity laws.

The compatibility lemmas connect normalized and signed values to legacy `wrap_int` and `signed_wrap` for each selected integer width.
They do not prove whole-program compatibility or index migration.
The existing integer certificates continue to use their current evaluator.

The [formal regressions](../test/ir/ScalarRegression.v) contain 31 examples.
They include all ten comparison predicates, high-bit values, index-width changes, overflow, shifts, casts, poison, and malformed declarations.
The examples also distinguish remainder semantics from conservative admission.
Use the pinned proof tools on the existing test host.

```sh
make scalar-regression
make regression
python3 ci/check_assumptions.py
```

`make regression` includes the scalar examples and existing source, target, and parallel regressions.
The assumption audit includes sixteen new scalar results.
Proof closure does not remove explicit theorem premises or prove external compiler refinement.

The byte-memory foundation now supplies allocation identities, typed byte accesses, initialization, alignment, and alias-preserving runtime memref descriptors.
The structured interpreter now connects these values and outcomes to internal regions with carried values and results.
Physical GPU context now uses those foundations.
The [reference interleaving model](INTERLEAVING_MODEL.md) keeps thread SSA values and continuations across finite schedules.
Hardware visibility proofs and static validation are open.
