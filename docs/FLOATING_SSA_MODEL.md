# Floating-point SSA transport

Date: 2026-10-05. This checkpoint adds FP16 and FP32 values to the shared SSA environment and structured control flow.
The selected normalized and native fragment remains `gpu-core-int/v1`.
Floating-point instruction admission remains open.

## Values and type checks

[FloatingValue.v](../src/spec/ir/FloatingValue.v) supplies `FloatBits` and `FloatPoison` values with an explicit floating-point format.
A bit value must satisfy the format's raw representation bounds.
The value retains signed zero and all NaN sign and payload bits.
Poison has a format and can pass through typed SSA results.
The baseline excludes poison storage.

[RuntimeBinding.v](../src/spec/ir/RuntimeBinding.v) adds `FloatingType` and `FloatingBinding` to the existing shared runtime types and bindings.
[RuntimeTypes.v](../src/spec/ir/RuntimeTypes.v) checks the format and value validity.
An integer value cannot satisfy a floating-point type check.
A floating-point value cannot satisfy an integer type check.
Equal storage sizes do not change these conditions.

## Shared control flow

The existing region interpreter carries floating-point values through `scf.for`, `scf.if`, yield, and return.
The existing static checker checks carried types, both branch result types, SSA freshness, and region scopes.
The existing thread controller saves these values in branch and loop continuations.
Loop and branch controls retain their integer type requirements.
Floating-point data does not become a loop bound or branch condition.

The universal proofs establish these properties:

- Successful floating-point loop and branch results retain their format and validity.
- An identity loop preserves its exact carried values and memory.
- A sufficient fuel bound and representable index updates give total identity-loop execution.
- Returning a valid floating-point SSA binding preserves its exact value and memory.
- Load bindings are fresh and preserve all other SSA bindings.

The identity-loop theorem applies to every valid FP16 and FP32 raw representation.
Its step, fuel, and index-range premises remain necessary.
The generic scheduling and thread correspondence proofs compile with the extended binding type.
This checkpoint does not specialize floating-point arithmetic to those scheduling proofs.

## Typed storage adapters

[FloatingSSA.v](../src/spec/machine/FloatingSSA.v) connects the [typed memory interfaces](TYPED_MEMORY_MODEL.md) to the shared SSA environment.
Its load adapter binds the exact typed load bits to a fresh floating-point SSA identifier.
Its store adapter uses the bound format and bits in the actual checked typed store.
Successful stores retain the selected view interpretation and preserve other allocations.
The load/store correspondence theorem retains the exact loaded bits at the store interface.

These runtime adapters reuse the existing allocation, descriptor, index, bounds, alignment, ownership, and lifetime checks.
They do not add an instruction constructor or a second region interpreter.
The [shared memref model](FLOATING_MEMREF_MODEL.md) now connects floating-point views to the existing memory and view instructions.
The [shared operation model](FLOATING_OPERATION_MODEL.md) now executes floating-point scalar primitives.

## Admission and proof foundations

The existing normalized type decoder cannot produce `FloatingType`.
The caller-argument checker now accepts valid, defined floating-point scalars and admitted global floating-point views.
Integer parameter types reject floating-point scalar values.
The normalized decoder still excludes floating-point types.
The sealed integer registry therefore retains its selected instruction scope.

All 23 new named results enter the strict zero-axiom audit.
The mathematical foundation policy for the numerical reference does not change.
The extended shared control, storage adapters, and integer proofs import no Flocq arithmetic module.

## Validation

[FloatingSSARegression.v](../test/ir/FloatingSSARegression.v) contains 70 formal examples.
Forty examples execute a typed store, SSA load, three loop iterations, branch yield, function return, SSA store, and typed reload.
They cover special FP16 and FP32 representations in both byte orders.
Other examples check poison transport, invalid bits, format mismatches, failed stores, SSA freshness, restored scopes, and thread continuations.
They also check invalid controls, loop exhaustion, index overflow, both static branch results, and checked caller admission.
A symbolic example checks exact return for every valid raw representation.

Run the focused regression:

```sh
make floating-ssa-regression
python3 ci/check_assumptions.py
```

## Remaining work

Add checked normalized declarations for the implemented floating-point instructions and views.
Retain floating-point interpretation in scratch declarations.
State supported numerical modes and result relations in each GPU contract.
Complete scheduling and conditional acceptance integration for the selected floating-point capability.
The [roadmap](COMPILER_REFERENCE.md) gives the initial scalar baseline completion gate.
