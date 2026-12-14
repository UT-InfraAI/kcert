# M1 byte-memory foundation

This document records byte accesses and runtime memref descriptors for the minimum integer language.
The [compiler contract](COMPILER_CONTRACT.md) specifies the planned language and target obligations.
The [scalar model](SCALAR_MODEL.md) supplies typed integer values and distinct execution outcomes.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.

## Scope and target parameters

The memory configuration supplies byte order, address width for each domain, and alignment for each storage width.
The proofs use these parameters without a GPU-name condition.
Storage widths are `i8`, `i16`, `i32`, and `i64`, with access sizes of one, two, four, and eight bytes.
The model excludes `i1`, index, floating-point, and poison storage.

Global storage has a global address domain.
Workgroup storage has a block owner.
Private storage has a block and thread owner.
The byte-access context supplies binary natural owner identities.
The [launch-context model](LAUNCH_CONTEXT_MODEL.md) derives these identities from physical block and thread coordinates.
The byte-memory module does not implement a scheduler.

| Module | Responsibility |
| --- | --- |
| [ByteEncoding.v](../src/spec/machine/ByteEncoding.v) | Byte order, integer encoding, byte validity, and representation round trips |
| [ByteMemory.v](../src/spec/machine/ByteMemory.v) | Allocation identity, byte contents, bounds, permissions, visibility, initialized reads, typed stores, and framing |
| [Memref.v](../src/spec/machine/Memref.v) | Ranked descriptors, element strides, dimension queries, runtime casts, subviews, and typed access |

The modules supply runtime helpers for `memref.load`, `memref.store`, `memref.dim`, `memref.subview`, and `memref.cast`.
They do not decode external MLIR or validate all static operation type rules.
In particular, the cast helper verifies target constraints; static source-to-target cast compatibility remains open.
The executable integer registry continues to use its current evaluator.
M1 is incomplete.

## Allocation and access conditions

Each allocation has an identity, address domain, base, byte size, liveness flag, permissions, and byte contents.
A missing byte has no initialized value.
An allocation can therefore describe uninitialized scratch storage before a store.
Allocation and deallocation instructions are not implemented.

A typed access must satisfy these conditions:

- The allocation exists and has representable metadata.
- The allocation is live.
- The access context can use its address domain.
- The allocation permits the selected read or write.
- The full byte interval fits the allocation.
- The absolute address satisfies the configured alignment.

Address calculations use mathematical integers with explicit range checks.
They do not wrap at the address width.
The configuration can use different global, workgroup, and private address widths.
Configuration data alone does not prove device conformance.
M3 must supply and bind the applicable target contracts.

An initialized read returns only canonical bytes from the complete access interval.
A missing initialized byte gives an undefined outcome in this model.
Baseline admission rejects that read; this condition does not establish a physical hardware undefined-behavior rule.
Malformed byte state and poison storage give unsupported outcomes.
Poison storage is excluded without a change to MLIR poison semantics.

Distinct allocation identities must denote disjoint live objects in the same address domain.
`allocations_disjoint` records this caller-state premise.
The model has no executable global checker for that premise.
Caller memory binding and the future source certificate must establish it before hardware refinement or physical framing.
Aliased pointers must share an allocation identity.

## Descriptors and alias behavior

A descriptor gives allocation identity, element width, memory space, element offset, extents, and element strides.
Extents and offsets are nonnegative.
Strides are positive.
Metadata and linearized element indices must fit the nonnegative signed index range.
This is a conservative admission condition with the selected 32-bit or 64-bit index width.

The access offset is:

```text
element_bytes * (element_offset + sum(index[k] * element_stride[k]))
```

Descriptor admission verifies rank, metadata, memory space, and the full layout footprint against the allocation.
Each access also verifies its index bounds and complete typed byte interval.
Rank-zero descriptors give scalar accesses.
An empty view has no valid element access.
The runtime descriptor representation supports explicit positive strides; an identity-layout decoder remains future work.

A rank-preserving subview keeps allocation identity, element width, and memory space.
It changes the element offset, extents, and strides with checked parameters.
The address theorem relates the subview index to its projected parent index.
A write through the subview is therefore visible through an aliased parent access.
Rank reduction and nonpositive subview steps are unsupported.

The cast helper verifies static extent, offset, and stride assertions against runtime metadata.
Successful casts return the same descriptor.
They cannot create a new allocation, change the element width, or change memory space.
Dynamic-to-static assertion failures give undefined outcomes.
Static MLIR type compatibility and property validation remain open obligations for the future operation decoder.

The [pinned MemRef definitions](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/mlir/include/mlir/Dialect/MemRef/IR/MemRefOps.td) specify dimension, cast, and subview rules.
An AST decoder must prove correspondence between those definitions and these runtime helpers.

## Laws and validation

Encoding and decoding preserve each canonical integer for both byte orders and all four storage widths.
Accepted byte accesses imply the stated bounds, permissions, visibility, and alignment conditions.
Successful loads return initialized canonical bytes and a value with the declared type.
Successful stores have checked scalar inputs and valid byte accesses.

The store/load law has read and write permission premises for the same access.
It applies even when the original bytes were uninitialized.
Byte framing preserves addresses excluded from the written interval.
The disjoint-read law also preserves an uninitialized-read outcome.
Writes preserve other allocation entries in the modeled map.

The [memory regressions](../test/ir/MemoryRegression.v) contain 31 examples.
They cover byte order, partial initialization, partial overlap, alignment, address overflow, ownership, layouts, subview aliasing, and cast assertions.
The existing scalar and integer certificate regressions remain part of the required suite.

```sh
make memory-regression
make regression
python3 ci/check_assumptions.py
```

The new laws do not prove race freedom, barrier visibility, scheduling progress, or compiler refinement.
The [structured interpreter](STRUCTURED_MODEL.md) now connects scalar values and byte memory to internal loops, branches, and function returns.
The launch-context model supplies physical owner identities.
The [reference interleaving model](INTERLEAVING_MODEL.md) adds scheduled thread transitions with shared byte-memory stores that update memory immediately.
Hardware visibility, race-freedom proofs, static MLIR validation, and registry migration are open.
