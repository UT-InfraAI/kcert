# M1 normalized module and function declarations

Date: 2026-10-04. This document records checked declaration correspondence.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
Use the [structured model](NORMALIZED_STRUCTURED_MODEL.md) for nested bodies and terminators.

## Function declarations

[NormalizedDeclarations.v](../src/spec/ir/NormalizedDeclarations.v) checks `func.func` and `gpu.func` declarations.
Reference functions can return selected scalar values.
GPU entries require `gpu.kernel` and return no values.
Other GPU functions remain outside this fragment.

Each function has one represented body region.
Its body uses an empty parent environment.
This rule prohibits capture from the surrounding module.
The entry arguments must equal the signature and scratch arguments in type, identity, and order.
The checks reject operands, operation results, empty symbols, unknown fields, and unsupported attributes.

The decoder checks caller parameters against the invocation interface.
Scalar parameters use selected scalar types.
Memref parameters use global memory.
Successful decoding gives the normalized body correspondence, relational typing, and unique entry arguments.

## Static scratch arguments

The decoder checks workgroup arguments before private arguments.
Each scratch argument must have a selected memref type in its declared memory space.
Its offset, extents, and strides must be static.
The declaration correspondence preserves these values, element widths, argument identities, and attribution kinds.
Identity layouts keep their canonical stride requirements.

The resulting declarations use the existing [static attribution model](STATIC_ATTRIBUTION_MODEL.md).
Reservation sizes, descriptor bounds, ownership, coverage, and resources still require invocation checks.
A successfully decoded declaration alone does not allocate scratch memory or prove these conditions.
Dynamic scratch types, scalar scratch types, and incorrect memory spaces cause rejection.

The [MLIR GPU specification](https://mlir.llvm.org/docs/Dialects/GPU/) specifies the entry argument order.
The pinned operation definitions and the existing wrapper use `gpu.kernel` for kernel entries.
The parser and normalizer must preserve the signature, attribution counts, and argument order.
They must also preserve all unsupported fields for rejection.

## Function attributes

The selected visibility values are `public`, `private`, and `nested`.
Unknown visibility values and duplicate attributes cause rejection.
Known block and grid sizes must contain three positive signed-i32 dimensions.
The decoder preserves both size assertions.
Invocation assembly must compare these assertions with the actual launch shape.

GPU entries use `known_block_size` and `known_grid_size`.
Reference functions use `gpu.known_block_size` and `gpu.known_grid_size`.
The [pinned GPU definitions](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/mlir/include/mlir/Dialect/GPU/IR/GPUOps.td) specify these names and dimension conditions.
Known cluster sizes and other attributes remain unsupported.

## Modules and symbols

The decoder checks `builtin.module` and `gpu.module` headers.
Each module has one block and one region, without block arguments, operands, or operation results.
Unknown module fields cause rejection.
The decoder checks every represented child declaration.
Unknown child operations cause rejection.

A builtin module can contain reference functions and GPU modules.
A GPU module can contain selected GPU entries.
Symbol names must be unique within each module's symbol table.
Different GPU modules can contain equal function names.
A complete invocation must select the function through its module scope.

GPU modules require nonempty names.
Builtin module names are optional.
An anonymous builtin module cannot declare symbol visibility.
The optional `gpu.container_module` marker belongs to the builtin module.
Target attributes remain part of the external backend contract until their own checked declaration rules exist.

## Guarantees and remaining work

The decoder covers the four remaining module and function operation names.
Together with the body decoders, it supplies declaration correspondence for all 40 selected names.
This coverage applies to the normalized representation and its documented restrictions.
It does not prove external parsing or enable the public integer registry for these operations.

The minimum model binds the selected symbol, decoded signature, body, attributions, launch assertions, and target request.
Universal source admission covers every input and initial state that the source contract permits.
Ownership, safety, uniform barriers, and progress remain source proof conditions.
Compiler, ABI, launch, hardware visibility, and physical progress correspondence remain explicit external premises.

## Validation

The checkpoint adds 31 named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [declaration regressions](../test/ir/NormalizedDeclarationsRegression.v) contain 58 examples.
They check typed declarations, scratch metadata, launch assertions, visibility, complete modules, and separate symbol scopes.
They reject malformed signatures, capture, duplicate symbols, unsupported attributes, incorrect parents, and invalid scratch types.

```sh
make normalized-declaration-regression
make regression
python3 ci/check_assumptions.py
```

## Current assembly status

The [minimum A100 model](MINIMUM_A100_MODEL.md) now connects these foundations to normalized invocation, universal source families, and conditional native acceptance.
External parser, compiler, ABI, inspection, device visibility, and physical progress correspondence remain explicit premises.
Public registry and backend adapter migration remain M2 and M3 work.
