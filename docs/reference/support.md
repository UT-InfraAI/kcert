# Supported features and limits

This page lists what the KCert compiler accepts today: source constructs, types, memory, arithmetic, transformations and GPU targets.
Use it to decide whether a kernel can go through KCert, and what to change if it cannot.

!!! info "Authoritative capabilities"
    The compiler's own queries are authoritative: `admission_capabilities()` lists the admission rules of your build, and `compiler.description["registry"]` lists its passes.

**Legend**

| Mark | Meaning |
| --- | --- |
| ✅ Supported | Public source intake accepts it, with proofs |
| 🟡 Partial | Accepted in a restricted form, or only through specific passes |
| ⏳ Planned | Named as future work in the project plan |
| ❌ Not supported | Outside the current model; refused |

A refused construct is refused at intake or at the pass request, with a diagnostic.
KCert never accepts a program that it cannot prove.

## Program structure

| Feature | Status | Notes |
| --- | --- | --- |
| One GPU container module, one GPU module, one kernel function | ✅ | The source envelope |
| Initial launch of one block and one thread | ✅ | Source kernels are serial. Mapping passes produce the parallel launch |
| Instruction sequences | ✅ | |
| Nested bounded serial `scf.for` | ✅ | Including dynamic lower bounds with a positive constant step |
| Loop-carried scalars (`iter_args`) | ✅ | Ordered lists of integer, index, FP16, BF16 and FP32 carries |
| Readonly `scf.if` with one scalar result | ✅ | Both branches complete and typed; may contain readonly loops |
| Stores inside conditional branches (`scf.if`) | ✅ | Void `scf.if` (with explicit `else` or single-branch) admits `memref.store` in serial intake and emission |
| Barriers and scratch declarations in source | ⏳ | The model has them; source intake does not yet. Passes generate them |
| Kernel return values | ❌ | Kernels return no values |
| Unstructured control flow (`cf` dialect) | ❌ | |

## Types and memory

| Feature | Status | Notes |
| --- | --- | --- |
| Integer and index scalar parameters | ✅ | Checked against the contract |
| Floating-point scalar parameters (`f32`, `f16`, `bf16`) | ✅ | Admitted as typed floating scalar arguments, lowered, and marshaled in launch ABI |
| Memrefs of `i8`, `i16`, `i32`, `i64`, `f16`, `bf16`, `f32` | ✅ | Static, rank-one, identity layout |
| Multi-dimensional memrefs | 🟡 | Write the kernel over flat rank-one views with explicit index arithmetic |
| Strided or non-identity layouts | ⏳ | |
| Memref loop carries | ⏳ | |
| BF16 | ✅ | Scalar add, multiply and FMA, exact widening to FP32, and round-to-nearest-even narrowing from FP32 on A100 and GH200 |
| Index width | ✅ | 64-bit target index semantics; `index.narrow_readonly` narrows proved-small arithmetic to 32 bits |
| Aliasing between arguments | ✅ | Allowed when the contract permits it; separation is stated in the contract |
| Uninitialized output buffers | ✅ | Readable views must be fully initialized; writable views may start uninitialized |
| Dense caller allocations | 🟡 | Up to 1 MiB in modeled execution. Larger capacities use compact byte sources |
| Atomics | ❌ | Not in the model |
| Inter-block synchronization | 🟡 | Not in the general model; available only to specific kernels under a stated grid-barrier device premise |

## Integer operations

| Operations | Status | Notes |
| --- | --- | --- |
| `arith.constant`, `addi`, `subi`, `muli` | ✅ | Modular arithmetic; overflow flags must be empty |
| `andi`, `ori`, `xori` | ✅ | |
| `cmpi` | ✅ | Signed and unsigned predicates |
| `extsi`, `extui`, `trunci`, `index_cast`, `index_castui` | ✅ | Checked width conversions |
| `select` | ✅ | |
| `shli`, `shrsi`, `shrui` | 🟡 | Constant shift amount below the bit width, or a proved bounded amount |
| `divui`, `remui` | 🟡 | Positive constant divisor on a nonnegative bounded index |
| Other division and remainder forms | ⏳ | |

## Floating-point operations

Scalar FP16, BF16 and FP32 arithmetic uses round-to-nearest-even.
Fast-math flags must be absent or `fastmath<none>`; other flags and explicit rounding-mode attributes are refused.
See [math functions](../guides/math-functions.md) and [low precision](../guides/low-precision.md).

| Operation | FP32 | FP16 | Notes |
| --- | --- | --- | --- |
| Loads, stores, raw constants | ✅ | ✅ | Exact bits, including NaN payloads and signed zeros |
| `addf`, `mulf` | ✅ | ✅ | |
| `subf` | ✅ | ✅ | |
| `divf` | ✅ | ❌ | Strict, or declared approximate `fp32-div-approx/v1` |
| `math.fma` | ✅ | ✅ | |
| `math.sqrt` | ✅ | ❌ | Strict |
| `math.exp` | 🟡 | ❌ | Only with a declared profile: software `fp32-exp-software/v2` or approximate `fp32-exp-approx/v1` |
| `math.log`, `math.log1p` | 🟡 | ❌ | Only with declared approximate profiles, with proved relative error bounds |
| `math.erf` | 🟡 | ❌ | Only with the declared `fp32-erf-approx/v1` profile |
| Hardware `ex2.approx`, `rcp.approx`, `lg2.approx` | 🟡 | ❌ | Declared hardware profiles, under a measured device premise |
| `cmpf` (OLE, OGT, UNO), `select` | ✅ | ✅ | |
| Integer to float (`sitofp`, `uitofp`) | ✅ | ✅ | |
| FP16 ↔ FP32 conversion | ✅ | ✅ | |
| Float to integer (`fptosi`, `fptoui`) | 🟡 | 🟡 | Checked semantics proved in the IR spec (`FloatingConversions.v`); source intake pending |
| Unannotated `math.exp`, `math.log`, `math.erf` | ❌ | ❌ | Refused; add a declared profile |
| Vector dialect operations in source | ⏳ | ⏳ | Arbitrary vector MLIR intake is future work. Passes generate vector transport |

## Transformations

| Capability | Status | Passes |
| --- | --- | --- |
| Elementwise parallelization and vectorization | ✅ | `loop.parallelize`, `loop.vectorize` |
| Row and rectangular mapping | ✅ | `loop.map_rectangular`, `loop.output-group` |
| Reductions with source order kept (exact) | ✅ | `loop.map_output_folds` family, `loop.warp_fold_tree`, `floating.ordered_shared_tree` |
| Reductions with reordering (numerical) | 🟡 | `parallel-half-dot-fp16`, `floating.reassociate_fma_carries`; require a numerical policy |
| Workgroup coarsening, coalescing and fusion | ✅ | `gpu.*`, `loop.fuse_*` |
| FP32 GEMM and convolution on CUDA cores | ✅ | `contraction.ordered_fp32_*`, exact |
| TF32 tensor cores | 🟡 | `contraction.tf32_*`; under a numerical policy and measured device premises |
| FP16 tensor-core MMA | 🟡 | Explicit opt-in A100 profile `a100-mma-fp16/v1` only |
| Multi-kernel pipelines | ✅ | `SourcePipeline`, 1 to 16 sessions. See [pass pipelines](../guides/pipelines.md) |

The [pass catalogue](passes.md) lists every pass and its input requirements.

## GPU targets

| Target | Profile | Status | Notes |
| --- | --- | --- | --- |
| NVIDIA A100 (`sm_80`) | `a100@v0` | ✅ | The default profile. Limits and device premises measured on an A100 80GB PCIe |
| NVIDIA H100 (`sm_90a`) | `h100@v0` | 🟡 | Device premises measured on an H100. Launch and shared-memory limits are from NVIDIA's tables and not yet checked on the device |
| NVIDIA GH200 (`sm_90a`) | `h100@v0` | 🟡 | Runs under the Hopper profile |
| Other NVIDIA GPUs | — | ⏳ | A new GPU needs a profile instance, resource policy, backend recipe and native validation |
| Non-NVIDIA GPUs | — | ❌ | The backend uses the pinned NVIDIA toolchain |

Some arithmetic budgets, such as the FP16 MMA output budget, are stated for the A100 only.
See [targets](../guides/targets.md).

## Correctness scope

| Item | Status | Notes |
| --- | --- | --- |
| Source admission for every permitted caller | ✅ | Total admission is the public guarantee |
| Conditional refinement on a partial input domain | ⏳ | A separate future interface |
| Correspondence of emitted MLIR, LLVM, `ptxas` and the driver with the model | ❌ | Trusted, not proved. Native checks test it |
| Fast-path tile machines: shared-memory staging, barriers, asynchronous copies | ❌ | Printer details outside the proofs. Native tests are the only check |
| Relation between a hand-written source and a PyTorch model | ❌ | Not proved; checked by comparison in benchmarks |

The [trust boundary](../concepts/trust-boundary.md) explains each item.

## Further reading

- [Python API and CLI](api.md)
- [Pass catalogue](passes.md)
- [Compiler reference (maintainer manual)](https://github.com/ut-infraai/kcert/blob/main/docs/COMPILER_REFERENCE.md): the exact accepted syntax.
- [Minimum A100 model](https://github.com/ut-infraai/kcert/blob/main/docs/MINIMUM_A100_MODEL.md): the capabilities of the machine model.
- [Target profiles (maintainer manual)](https://github.com/ut-infraai/kcert/blob/main/docs/TARGET_PROFILES.md)
