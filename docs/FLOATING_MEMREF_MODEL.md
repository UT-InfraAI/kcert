# Shared floating-point memref execution

Date: 2026-10-05. FP16 and FP32 memrefs now use the existing structured and resumable thread executors.
The [execution baseline](FLOATING_EXECUTION_MODEL.md) completes normalized admission, target capabilities, numerical choices, and conditional acceptance.

## Bindings and memory instructions

[RuntimeBinding.v](../src/spec/ir/RuntimeBinding.v) adds `FloatingMemrefType` and `FloatingMemrefBinding`.
Each binding retains its floating-point format and the existing memref descriptor.
The descriptor supplies allocation identity, memory space, offset, extents, strides, and storage width.
The format supplies interpretation.
Equal byte sizes do not permit integer and floating-point type substitution.

[RuntimeTypes.v](../src/spec/ir/RuntimeTypes.v) checks carried bindings.
[StaticTypes.v](../src/spec/ir/StaticTypes.v) checks that a declared format agrees with its storage width.
[StaticOperations.v](../src/spec/ir/StaticOperations.v) adds floating-point schemas for existing memory and view instructions.
A load produces the declared floating-point format.
A store requires a value with that format.
A cast or subview retains the source format.

[RuntimeMemory.v](../src/spec/ir/RuntimeMemory.v) connects these bindings to existing memref and byte operations.
[StructuredIR.v](../src/spec/ir/StructuredIR.v) uses these adapters for load, store, dimension, cast, and subview execution.
The adapters reuse allocation bounds, alignment, ownership, liveness, and canonical mapping checks.
They also reuse fresh SSA binding and dynamic index resolution.

Successful floating-point loads preserve all actual bits.
Successful stores preserve signed zeros, subnormal representations, and NaN sign and payload bits.
Poison storage remains excluded from the baseline.
A format mismatch, storage-width mismatch, or invalid raw representation fails its applicable check.
A subview keeps allocation identity and memory space while changing its layout.

## Caller arguments

[KernelArguments.v](../src/spec/machine/KernelArguments.v) accepts valid, defined FP16 and FP32 scalar arguments.
It accepts floating-point memref arguments only with live global allocations and admitted descriptors.
A common helper supplies the existing global memref checks for both integer and floating-point views.
The checker rejects floating-point poison arguments.
Integer parameter types still reject floating-point scalar values.

This caller check does not select a GPU numerical capability.
The normalized declaration decoder still selects the existing integer types.
The sealed public registry retains its integer problem and four variants.
The [admission model](FLOATING_ADMISSION_MODEL.md) checks a separate floating-point target capability.

## Access events and reconstruction

[Trace.v](../src/spec/machine/Trace.v) records actual floating-point loads and stores through the shared byte events.
An event retains exact bytes and their scalar bit container.
The source binding supplies floating-point interpretation.
[RuntimeTypedEvents.v](../src/spec/machine/RuntimeTypedEvents.v) proves that this interpretation agrees with each successful floating-point access.
Its witnesses establish valid raw bits, storage width, bit-container equality, and event-value consistency.

These witnesses satisfy the existing typed read reconstruction conditions in [TypedAccess.v](../src/spec/machine/TypedAccess.v).
The selected visibility contract and conflict conditions remain necessary.
No rule permits arbitrary interpretation of recorded bytes.
Loads, stores, and view operations do not use the arithmetic NaN result relation.
They preserve actual bits exactly.

The shared replay, memory-equivalence, and commutation proofs compile with these adapters.
The integer compatibility laws give exact correspondence with previous integer loads and stores.
The universal serial and parallel integer source proofs retain their result specifications.

## Validation and remaining work

[FloatingMemrefRegression.v](../test/ir/FloatingMemrefRegression.v) contains 59 checks.
Forty-eight checks execute cast, subview, store, load, dimension, and return operations.
They cover both formats and byte orders, including signed zeros, subnormals, infinities, and distinct NaNs.
Other checks verify caller admission, poison exclusion, type distinctions, invalid bits, and rejected reinterpretation.
The strict audit now checks 1,430 constants without global axioms.
The numerical audit retains 72 constants and their exact dependency sets.

Run the focused regression:

```sh
make floating-memref-regression
```

The [execution baseline](FLOATING_EXECUTION_MODEL.md) connects permitted arithmetic NaNs to shared execution and conditional acceptance.
Typed output observations and source-family proofs keep non-output framing exact.
Public floating-point registry integration remains separate work.

The [floating admission model](FLOATING_ADMISSION_MODEL.md) now connects normalized types, instructions, scratch interpretation, and A100 program checks.
