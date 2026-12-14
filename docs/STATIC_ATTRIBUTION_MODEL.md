# M1 typed static attributions

Date: 2026-10-03. This document records declared scratch layouts, exact owner coverage, and per-thread descriptor binding.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
Use the [scratch foundation](STATIC_SCRATCH_MODEL.md) for fresh allocation identities and lifetime laws.

## Declared layouts and allocation size

[StaticAttributions.v](../src/spec/machine/StaticAttributions.v) records each attribution's SSA identity, memory kind, integer element type, offset, extents, and strides.
The declaration selects workgroup or private memory.
All shape and layout fields are static integers.
The descriptor keeps the declared element type, offset, extents, and strides and uses its matched reservation's allocation identity.

The allocated element count is the product of the static extents.
The byte size is that count multiplied by the integer element size.
The checker requires an exactly matching reservation size and a representable nonnegative element count.
It also requires valid canonical allocation metadata and a descriptor whose byte span fits the allocation.
A strided layout cannot increase the allocated array size.

This size rule follows the pinned [GPU function lowering](https://raw.githubusercontent.com/llvm/llvm-project/llvmorg-22.1.8/mlir/lib/Conversion/GPUCommon/GPUOpsLowering.cpp).
That implementation creates workgroup arrays and private allocations from the static element count, then creates memref descriptors.
The [GPU function verifier](https://raw.githubusercontent.com/llvm/llvm-project/llvmorg-22.1.8/mlir/lib/Dialect/GPU/IR/GPUDialect.cpp) checks declared attribution memory kinds.
These source references do not prove external AST or backend correspondence.

A dense transposed layout can fit the allocated array.
A layout with holes or a nonzero offset must satisfy the same allocation bound.
Rank-zero attributions contain one element.
A zero extent gives a zero-size allocation with no accessible bytes.
Negative extents, zero strides, incorrect ranks, and incompatible memory kinds fail the checks.

## Exact owner coverage

Each attribution instance links a declared SSA identity to an owned reservation.
Its key contains the declaration identity and memory domain.
The checker rejects duplicate declaration identities and duplicate instance keys.
A workgroup instance belongs to one block and can supply every thread in that block.
A private instance belongs to one block and thread.

The coverage checker requires a matching instance for each declaration and supplied owner.
It also requires every instance to have an owner represented in that owner list.
These conditions reject missing private reservations and extra block or thread reservations.
The exactness theorem gives the matched declared layout and expected domain for every successful lookup.
The complete launch initializer must still establish that the supplied owners cover the declared grid.

Each instance check validates one reservation.
The complete scratch extension must separately establish freshness and separation across all reservations and caller entries.
Neither check replaces the other.
Resource limits remain separate conditions.

## Per-thread descriptor binding

The binder looks up the appropriate instance for each declared attribution and owner.
It adds the exact memref descriptor under the declared SSA identity.
A missing reservation or an identity that is already bound causes rejection.
Binding laws preserve every existing caller argument.
They also give each attribution's exact descriptor when declaration identities are distinct.

The binder does not create scalar values for uninitialized memory.
Actual loads and stores still use the shared byte-memory checks.
Owner-specific private descriptors refer to different allocations.
Threads in one block use the same workgroup instance.

## Validation and remaining obligations

The checkpoint adds 21 named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [attribution regressions](../test/ir/StaticAttributionRegression.v) contain 30 examples.
They check declared sizes, invalid layouts, transposed layouts, zero-size arrays, rank-zero arrays, and index bounds.
They also check duplicate keys, missing and extra owners, exact bindings, argument framing, and actual private stores and loads.

```sh
make attribution-regression
make regression
python3 ci/check_assumptions.py
```

The [attributed invocation model](ATTRIBUTED_INVOCATION_MODEL.md) connects these environments and reservations to complete execution and retirement.
Add resource checks and external attribution correspondence.
Complete scheduling, progress, phase reduction, evaluator correspondence, and static validation before minimum model completion.
