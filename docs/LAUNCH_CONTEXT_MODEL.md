# M1 physical launch context

Date: 2026-10-03. This document records launch geometry, physical thread context, and GPU identity operations.
The [compiler contract](COMPILER_CONTRACT.md) gives the planned target interfaces.
The [structured model](STRUCTURED_MODEL.md) supplies scalar region execution and the internal instruction representation.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.

## Scope and contract data

The shared launch contract supplies index width, grid ceilings, block ceilings, and a thread limit for each block.
Its checker rejects malformed limits and invalid geometry.
A valid launch has positive dimensions on each axis and satisfies the configured axis and thread-product limits.
The configured axis ceilings must fit the nonnegative signed index range.
The proofs use contract data without a GPU-name condition.

| Module | Responsibility |
| --- | --- |
| [Target Launch.v](../src/spec/target/Launch.v) | Contract data, geometry checks, equality checks, representability, and checker soundness |
| [LaunchContext.v](../src/spec/machine/LaunchContext.v) | Coordinate checks, launch binding, owner identities, GPU identity schemas, exact values, and bounds |
| [A100 Launch.v](../src/spec/profiles/a100_v0/Launch.v) | A100 geometry data and modeled instance proofs |
| [StructuredIR.v](../src/spec/ir/StructuredIR.v) | Context propagation, identity instructions, derived memory owners, and void physical thread entry |

The [A100 instance](../src/spec/profiles/a100_v0/Launch.v) uses these values:

| Parameter | Value |
| --- | ---: |
| Index width | 64 bits |
| Grid x/y/z ceilings | 2,147,483,647 / 65,535 / 65,535 |
| Block x/y/z ceilings | 1,024 / 1,024 / 64 |
| Threads per block | 1,024 |

The [CUDA 12.3.2 technical table](https://docs.nvidia.com/cuda/archive/12.3.2/cuda-c-programming-guide/index.html#features-and-technical-specifications) gives the geometry ceilings for compute capability 8.0.
The 64-bit index selection is a model and backend configuration; it is not a native register-width claim.
The instance proof establishes consistency of the modeled limits.
It does not prove that a physical device or driver conforms to the contract.

This contract covers geometry only.
Shared-memory capacity, scratch attribution, register policy, ABI, backend settings, and receipts remain additional obligations.
The legacy plan checker and public integer registry keep their current interfaces.
The new checker does not implement a trusted target registry or the complete resource contract.
M1 and M3 remain incomplete.

## Coordinates and memory owners

A launch context contains the launch shape, block coordinates, and thread coordinates.
Each coordinate must be nonnegative and less than its corresponding dimension.
The physical thread entry also verifies equality with the expected launch shape.
A stale or different shape gives an unsupported outcome before thread execution.
Invalid limits give an unsupported outcome; invalid geometry or coordinates give an undefined outcome in this model.

Owner identities use this mathematical linearization:

```text
x + dimension_x * (y + dimension_y * z)
```

For valid coordinates, this value is nonnegative and less than the dimension product.
The linearization is injective in a fixed shape.
The block owner uses grid dimensions and block coordinates.
The private thread owner uses block dimensions and thread coordinates, together with the block owner.
Thus distinct physical blocks or threads cannot acquire the same owner pair in that launch.

Owner identities use binary natural numbers.
Large coordinate values therefore do not create unary owner values in evaluator memory.
The interpreter calculates an owner only when a memory access uses it.
The owner representation is a modeled identity; runtime ABI correspondence remains open.

Workgroup and private accesses use the owners derived from physical coordinates.
They do not use independent caller-supplied owner numbers in physical execution.
Owner identities are local to one launch.
Scratch creation, invocation binding, and lifetime checks must prevent reuse of stale owned allocations across launches.
Those allocation operations are not implemented in this checkpoint.

## GPU identity operations and execution

The model implements runtime schemas for `gpu.thread_id`, `gpu.block_id`, `gpu.block_dim`, and `gpu.grid_dim`.
Each schema has one index result, no operands, and an x, y, or z dimension.
Each value comes from the checked launch context.
Successful queries return the exact coordinate or dimension, without index wrapping.
The result is canonical and has the configured index width.

The selected subset excludes `upper_bound` and unknown semantic properties.
The operation checker rejects those properties, wrong result types, nonempty operand schemas, and extra runtime operands.
Execution and target index widths must match.
The [pinned GPU operation definitions](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/mlir/include/mlir/Dialect/GPU/IR/GPUOps.td) specify the corresponding identity rules.
Static validation and the future decoder must also account for enclosing function annotations and external operation correspondence.

The internal interpreter passes the same physical context into loops and conditional regions.
Scalar and memory instructions use the existing shared semantics.
Logical execution rejects a GPU identity instruction without physical context.
Physical thread entry requires a void return and a valid bound context.
It executes one thread, without a grid scheduler or concurrent execution theorem.

The mathematical global index along one axis is:

```text
block_coordinate * block_dimension + thread_coordinate
```

The coordinate law bounds this integer by `grid_dimension * block_dimension`.
It does not prove that a bitvector index expression equals that integer.
A regression has valid 32-bit index geometry while the global-index expression wraps.
Optimization legality must include the applicable arithmetic and address representability premises.
This law does not add a `gpu.global_id` operation.

## Evidence and next work

The checkpoint adds thirty named declarations and audits all thirty.
The full assumption audit covers 936 results, including the reference interleaving, barrier, and access-event checkpoints.
The [launch regressions](../test/ir/LaunchRegression.v) contain 31 examples.
They cover all twelve identity queries, geometry limits, coordinate limits, launch binding, index widths, owned memory, and large grids.
An abstract restricted contract rejects a launch that the A100 contract accepts.
This is a contract-interface example, without a claim of compatibility with a second physical GPU.

```sh
make launch-regression
make regression
python3 ci/check_assumptions.py
```

The [reference interleaving model](INTERLEAVING_MODEL.md) now keeps SSA states and nested continuations across finite schedules.
The [barrier model](BARRIER_MODEL.md) now supplies dynamic occurrences, full represented-block participation, arrivals, and release publications.
Hardware memory visibility, full evaluator correspondence, and fair scheduling are open.

The [access-event model](ACCESS_EVENT_MODEL.md) connects actual accesses to reference transitions.
The [ordering model](ORDERING_MODEL.md) supplies logical order and stable reference reads.
The [visibility laws](VISIBILITY_MODEL.md) and [byte-trace checker](BYTE_TRACE_ADMISSION.md) are now recorded.

Next, complete invocation coverage, trusted target admission, and scheduling laws.
Keep program participation conditions distinct from hardware guarantees.
Complete static validation and AST correspondence before registry migration.
The machine-model work does not discharge external compiler or driver refinement.
