# Why verified kernels

This page explains the problem that KCert solves and what its guarantee means.
It compares KCert with compilers and search tools that check their output against a tolerance on test inputs.

## The problem: a fast kernel can be silently wrong

Hand-tuned, autotuned and machine-generated kernels change a program in ways that are easy to get wrong:

- **Tails and edges.** A vectorized loop that skips or overruns the last partial group.
- **Inactive memory.** A kernel that writes bytes past the active count, or into the padding of an allocation.
- **Races.** Two threads that write the same byte, or a read before the barrier that publishes it.
- **Launch mistakes.** A grid that does not cover every work item, or exceeds a device resource limit.
- **Numerics.** A reordered reduction, a fused multiply-add, or a tensor-core path that changes rounding.

A test catches these errors only if a test input exercises them.
A random test at one problem shape can pass while a different count, alignment or input value breaks the kernel.
A tolerance check such as `allclose(atol=1e-4, rtol=1e-4)` also accepts some wrong kernels, for example a kernel that leaves the tail of the output unwritten when the old contents are close enough.

## What testing-based tools check

Compilers such as Triton and `torch.compile`, and kernel search systems, usually establish correctness by:

1. running the candidate on some inputs;
2. comparing the outputs against a reference within a tolerance.

This is useful evidence, but it covers only the inputs that ran.
It does not say what happens for other shapes, counts, alignments, aliasing or values.
It also does not separate a legitimate rounding difference from a real bug that happens to be small.

## What KCert checks

KCert starts from a different question: *for every caller that the contract permits, does the candidate behave as the source does?*

| | Testing-based compiler | KCert |
| --- | --- | --- |
| Reference | A reference implementation run on test inputs | The source MLIR program itself, with a formal semantics |
| Input domain | The inputs that were run | Every caller that the [caller contract](concepts/contracts.md) permits |
| Memory | Active outputs, usually | Every caller-visible byte: active outputs, inactive outputs, allocation tails and inputs |
| Concurrency | Not checked, or checked by a race detector on one run | Proved: every permitted thread interleaving gives the same result |
| Numerics | A tolerance against the reference | Bit-exact, or a proved error bound that the result states |
| Evidence | Test logs | A Rocq proof for each pass, checked by an extracted checker, plus a replay record |

## The guarantee in plain words

When KCert accepts a candidate, these statements hold in the model:

1. **The source is safe.** For every permitted caller, the source runs to completion without out-of-bounds or misaligned accesses, uninitialized reads or races.
2. **Each pass preserves behavior.** Each accepted pass produces a new program with the same parameters.
   Its complete observations refine the observations of the program before it, for the same caller contract.
3. **The chain composes.** Because each step refines the step before it, the final candidate refines the original source.
4. **The candidate is complete.** Every permitted caller has a complete execution of the candidate.
   Refinement cannot hold vacuously because the candidate never finishes.
5. **The build is bound.** The replay record and the build receipt bind the exact source, contract, compiler build, emitted text, tool hashes and binary bytes.

For arithmetic, the default is exact: IEEE results with round-to-nearest-even and no fast-math flags.
A pass that changes rounding, for example a tensor-core contraction, must supply a proved error bound, and the result carries that bound as its label.

## What the guarantee does not cover

The proofs are about a model.
KCert states openly where the model meets the real world:

- **Device instructions.** Named hypotheses describe the behavior of instructions such as tensor-core MMA.
  Theorems that use them state them as premises, and device measurements support them.
- **Printed MLIR.** No theorem gives the meaning of the printed MLIR text.
- **External tools.** The parser, LLVM, `ptxas`, the CUDA driver and the device are trusted.
- **Python glue.** The source converter, launch glue, native comparators and certificate arithmetic are checked by tests, not by proofs.
- **The PyTorch model.** For KernelBench, the proofs relate the kernel to its hand-written MLIR source, not to the original PyTorch model.

The development declares no axioms of its own.
Numerical results use at most four standard axioms from the Rocq real-number library and Flocq.
The [trust boundary](concepts/trust-boundary.md) lists what is proved, what is checked and what is assumed, with the known gaps.

## Is it fast?

Yes, for the problems in its current scope.
On an A100, KCert kernels win or reach parity on every KernelBench Level 1 and Level 2 problem against the faster of eager PyTorch and `torch.compile`.
[KernelBench results](project/results.md) gives the rules and the full records.

## Further reading

- [Background](concepts/background.md): MLIR, memory, GPU execution and proof certificates.
- [Admission and refinement](concepts/admission.md): the formal statements behind the guarantee.
- [Compiler contract](https://github.com/ut-infraai/kcert/blob/main/docs/COMPILER_CONTRACT.md): the public obligations in full.
- [Quickstart](get-started/quickstart.md): see the guarantee at work on a small kernel.
