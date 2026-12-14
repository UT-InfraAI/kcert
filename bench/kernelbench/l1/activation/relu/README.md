# KernelBench ReLU

Date: 2026-10-07.

## Current result (2026-10-26, #390)

The copy-speed study meets the target. It applies registered `loop.parallelize [393216, 1024]` and width-four `loop.vectorize` to the serial source at the original capacity. In matched graph-captured scopes it measures 7.589 ms against 7.651 ms for `torch.compile` and 7.667 ms for eager, which is 1.008× faster. It is 1.013× faster than eager in uncaptured calls. Both evaluator trials agree, and outputs are bit-identical to eager `torch.relu`. The sections below are historical.

This package contains KernelBench Level 1 problem 19, a generic compiler workflow, and two historical optimization workflows.
The [serial baseline](serial/README.md) uses shared source admission and transformation proofs.
The first workflow used handwritten CUDA.
The historical compiler workflow uses fixed kernel configurations and exact emitted GPU MLIR.

The fixed-family compiler client and its guide were retired in #177.
Read COMPILER_RESULTS.md for the compiler result and saved emitted modules.
Read RESULTS.md for the historical CUDA experiment.

## Current generic compiler workflow

The input MLIR defines kernel behavior.
The caller contract specifies permitted inputs and memory conditions.
The registered `loop.parallelize/v1` pass maps the serial loop to a checked grid-stride launch.
Its shared admission and refinement proofs apply to each accepted proposal.
Kernel optimization supplies launch parameters and checked source facts.
It requires no additional ReLU theorem.

Read the external agent guide for the public interface.
The previous launch search records measurements under the former checker budget.
The feedback-driven assignment uses complete-launch admission without participant enumeration during preparation.
Keep historical measurements separate from measurements made with the current compiler.

The feedback-driven report records nine launches selected from measured results.
The selected `3145728 × 256` launch takes 8.275 ms on the original full workload.
The remeasured `108 × 256` launch takes 34.331 ms.
Scalar CUDA at the selected launch takes 8.295 ms under the same protocol.
This search adds no transformation or kernel proof.

## Fixed compiler contract

The compiler accepts the original contiguous FP32 tensor shape, `4096 × 393216`.
It contains 1,610,612,736 elements.
The input and output each occupy 6,442,450,944 bytes.
The unchanged upstream generator uses `torch.rand`.
The [problem record](problem.json) binds the source revision, hashes, and contract.
The upstream source and MIT license retain their original bytes.

The operation is `ordered x <= +0 ? +0 : x`.
Both zero signs produce positive zero.
Negative numerical values produce positive zero.
Positive subnormals and positive infinity remain unchanged.
All NaN encodings retain their sign, signaling bit, and payload.
Input bytes and output bytes outside the active interval remain exact.
The input and output use aligned, disjoint address ranges and one canonical mapping per allocation.

## Historical fixed-family compiler and proofs

| Files | Responsibility |
| --- | --- |
| `Specification.v`, `Plans.v` | Independent scalar result, comparison laws, and index ownership laws |
| `Program.v`, `Model.v`, `Normalized.v` | Nine source configurations, runtime storage contract, and normalized GPU modules |
| `Initialization.v`, `Execution.v`, `ScalarExecution.v` | Universal input admission and exact load, store, and index execution |
| `Control.v`, `AccessShape.v`, `Collective.v` | Thread stages, actual byte events, safety, progress, and interleaving certificates |
| `Observation.v`, `Result.v`, `Family.v` | Independent byte result, frame preservation, complete source families, and canonical refinement |
| `Numerical.v`, `Acceptance.v` | Exact numerical executions and conditional native acceptance |
| `Emission.v`, `emit/NormalizedPrinter.v` | Complete GPU module emission from the normalized source |
| `runtime/backend/mlir_nvvm.py` | Pinned MLIR/NVVM/PTXAS build and artifact receipts |

The baseline uses 256 threads per block and one element per thread.
Six registered forms select 128, 256, or 512 threads and 1, 4, or 8 elements per thread.
All nine configurations use this index:

```text
index = block * (threads * items) + lane + item * threads
```

Each configuration covers the original tensor exactly.
The source unrolls item operations and requires no loop or tail guard.
Accepted rewrites preserve exact caller results across arbitrary maximal modeled executions.
The runtime checks actual pointer addresses, output extents, inspected resources, and device identity before launch.

The checked passes, candidate registry, sealed client, and full-shape search for these configurations were retired in #177.
The Rocq source and acceptance proofs above remain part of `make proof`.

Native acceptance retains external conformance premises.
Build validation and finite A100 comparisons do not prove the external compiler or physical device correct.

## Validation and experiment

Build the public compiler and run its regressions:

```sh
make public-regression
python3 -m unittest discover -s test/local -v
```

Use the [current generic compiler workflow](#current-generic-compiler-workflow) for new searches.
Keep generated binaries, receipts, and timing samples under `outputs/kernelbench_relu/<run-id>/`.
These files are excluded from Git.
Search uses a preallocated output.
The original PyTorch comparison includes output allocation for both operations.
Proof checks and compilation occur outside timing.

## Historical CUDA workflow

`source.mlir` is the earlier handwritten reference.
It is separate from the normalized modules emitted by the public compiler.
`optimizations/relu.cu`, `optimizations/model.py`, and `optimizations/selected.json` belong to the earlier CUDA experiment.
That experiment accepts smaller positive element counts and searches 22 configurations.
Its adapter does not call the sealed compiler.
Its scalar and indexing laws remain useful, but its timings do not measure the compiler workflow.

To repeat that separate experiment, use:

```sh
python -m runtime.search.kernelbench_relu \
  --replay bench/problems/kernelbench_relu/optimizations/selected.json \
  --output outputs/kernelbench_relu/cuda-replay
```
