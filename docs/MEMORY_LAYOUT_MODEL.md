# M1 index and memory representation

Date: 2026-10-03. This document records portable layout data and the selected A100 backend instance.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
Use the [byte-trace checker](BYTE_TRACE_ADMISSION.md) for access and observation conditions.

## Portable layout

[MemoryLayout.v](../src/spec/target/MemoryLayout.v) separates the scalar index width from pointer widths in global, workgroup, and private memory.
It also records byte order and alignment for the four supported integer storage widths.
The layout constructs the shared byte-memory configuration.
Workgroup and private pointer widths are uniform across their owners.

The layout checker requires positive alignment for every supported storage width.
Its soundness and completeness theorem applies to that configuration predicate.
A layout contract contains the configuration and its validity proof.
This proof does not establish hardware or compiler conformance.

The integer round-trip theorem applies to each permitted byte order and storage width.
It uses the selected scalar index configuration to state value validity.
Pointer capacity is positive for each selected domain width.
It gives the range of representable pointer values, not available device memory or guaranteed allocations.

## Selected A100 backend layout

The [A100 instance](../src/spec/profiles/a100_v0/MemoryLayout.v) supplies these settings:

| Setting | Selected value |
| --- | --- |
| Scalar index | 64 bits |
| Byte order | Little endian |
| Global pointer | 64 bits |
| Workgroup pointer | 64 bits |
| Private pointer | 64 bits |
| Integer access alignment | 1, 2, 4, and 8 bytes for i8, i16, i32, and i64 |

Index64 agrees with the existing A100 launch instance.
Each supported integer value has an encode/decode round trip.
The configuration agrees pointwise with the existing reference fixtures.
The proofs need no functional-extensionality axiom.

These widths specify the selected backend representation.
They do not specify native instruction register widths or memory-controller address codes.
Workgroup and private address representations remain backend conditions.
A different backend recipe can require a different layout instance and representation relation.

The [NVVM data layout specification](https://docs.nvidia.com/cuda/archive/12.3.2/nvvm-ir-spec/index.html#data-layout) records little-endian storage and the 64-bit pointer layout.
The selected LLVM backend uses the [NVPTX configuration](https://raw.githubusercontent.com/llvm/llvm-project/llvmorg-22.1.8/llvm/lib/Target/NVPTX/NVPTXTargetMachine.cpp).
Its `nvptx-short-ptr` option permits a different representation for selected memory spaces and is disabled by default.
The current A100 instance does not enable that option.
Backend receipts must eventually bind this layout to the actual conversion and compiler settings.

## Validation and remaining obligations

The checkpoint adds 13 named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [layout regressions](../test/ir/MemoryLayoutRegression.v) contain 19 examples.
They check alignment errors, byte order, index truncation, separate pointer widths, canonical mappings, and 32-bit address boundaries.
An alternate layout demonstrates that portable proofs permit different index and memory representations.
It is a specification example, without a physical GPU conformance claim.

```sh
make memory-layout-regression
make regression
python3 ci/check_assumptions.py
```

Complete invocation binding, scratch allocation, and resource checks for the selected layout.
Connect backend receipts to representation and translation premises.
Complete scheduling, progress, evaluator correspondence, and static validation before minimum model completion.
