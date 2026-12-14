# Shared floating-point operations

Date: 2026-10-05.
The [execution baseline](FLOATING_EXECUTION_MODEL.md) completes the initial conditional scalar model.
This checkpoint connects checked FP16 and FP32 scalar operations to the existing structured and resumable thread executors.

## Operation schemas

[FloatingOps.v](../src/spec/ir/FloatingOps.v) defines these internal scalar operations:

| Operation | Result | Conditions |
| --- | --- | --- |
| Constant | Floating-point value | Valid raw representation |
| Addition and multiplication | Floating-point value | Matching formats and an explicit reference rounding mode |
| FMA | Floating-point value | Three matching formats and one final rounding step |
| Square root | Floating-point value | One matching format; public A100 support is strict FP32 nearest-even |
| Comparison | Signless i1 | Matching formats and one of the 16 comparison predicates |
| Extension | FP32 | FP16 operand |
| Truncation | FP16 | FP32 operand and an explicit reference rounding mode |
| Integer to floating point | FP16 or FP32 | Declared integer width, signedness, and rounding mode |
| Floating point to integer | Declared integer width | Truncation toward zero and the selected signed or unsigned range |
| Selection | Selected floating-point value | i1 condition and matching result formats |

The evaluator checks operation schemas, operand bindings, and returned values.
Incorrect arity, format, width, or raw representation causes rejection.
Poison retains its result type.
Arithmetic and conversion operations propagate operand poison.
An invalid floating-point to integer conversion returns integer poison.

Selection returns the actual chosen binding.
Poison in the unselected operand does not affect the result.
A poison condition returns floating-point poison.
Selection does not change a chosen NaN sign or payload.

## Shared execution

[StructuredIR.v](../src/spec/ir/StructuredIR.v) dispatches `FloatingInstruction` through `eval_floating`.
The existing thread executor delegates primitive dispatch to this function.
The extension adds no separate region interpreter or thread machine.
Static operation validation checks declared operands, result types, and SSA scope.

Successful dispatch binds one fresh result and leaves byte memory unchanged.
The result theorem identifies the actual operands, computed value, result binding, and checked result type.
The frame theorem preserves every other SSA binding.
A universal FMA theorem connects valid raw operands and the pure computation result to checked operation execution.

The existing progress variant assigns one primitive step to a floating instruction.
Floating scalar computation produces no memory access event.
The established memory transport, replay, scheduling, and integer refinement proofs compile with the new dispatch.
These proofs concern the deterministic reference executor.

## Permitted numerical outcomes

The separate operation outcome relation permits arithmetic NaN variation.
It includes format conversions as numerical operations.
Constants, comparisons, integer conversion results, and selection retain their specified exact outcomes.
The relation preserves checked result typing.
It has symmetric and transitive binding composition laws.
Each successful reference computation supplies a permitted outcome witness.

The reference executor still selects its fixed arithmetic NaN encoding.
The outcome relation does not itself add numerical choices to execution.
The next integration must connect these choices to the shared machine, typed output observation, and conditional acceptance.
Non-output framing must remain exact.
GPU mode support and external instruction refinement remain separate obligations.

## Validation

The checkpoint adds 27 constants to the strict audit.
All new constants have zero global axioms.
The current strict audit checks 1,430 results.
The numerical audit retains all 72 entries and their exact dependency sets.

[FloatingOperationRegression.v](../test/ir/FloatingOperationRegression.v) contains 45 assertions.
They cover both formats, each operation schema, poison, signed integer interpretation, invalid operands, and shared FMA execution.
They also check permitted arithmetic NaNs and rejection of NaN changes during selection.
These assertions do not establish physical GPU conformance.

Run the focused check:

```sh
make floating-operation-regression
```

The [memref model](FLOATING_MEMREF_MODEL.md) connects floating-point views to shared memory instructions and actual access events.
The [execution baseline](FLOATING_EXECUTION_MODEL.md) supplies permitted result choices, universal source families, and conditional acceptance.
The [roadmap](COMPILER_REFERENCE.md) retains the complete initial baseline gate.

The [floating admission model](FLOATING_ADMISSION_MODEL.md) now connects normalized types, instructions, scratch interpretation, and A100 program checks.
