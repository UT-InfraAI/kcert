# Benchmarking methodology

This page describes how KCert measures an accepted candidate and how the project labels its KernelBench results.
Use it to read the published results, or to measure your own kernels in the same way.

A benchmark answers a performance question only.
The formal passes establish modeled legality.
Native comparisons test the recorded device execution.
Timing samples measure speed.

## Fix the comparison problem

Before you compare candidates, record these items and keep them fixed:

- the original source, caller contract and numerical requirements;
- the shapes, active counts and input data;
- the target profile and device;
- the comparison oracle.

For every candidate, record the compiler build identity, the pass schedule, the launch, the emitted bytes and the binary receipt.
Use the same timing scope for every implementation that you compare.

## Separate the phases

| Phase | What to record |
| --- | --- |
| Engineering | Admission-rule or pass development and proof work |
| Compiler requests | Intake, queries, premise checks, schedule reconstruction and replay |
| Build | Lowering, binary generation, inspection and resource checks |
| Correctness | Model probes, native comparisons, edge cases, guards and full-workload checks |
| Resident setup | Device allocation, input transfer, reference preparation and function loading |
| Measurement | Warmups and repeated samples in a stated scope |

Compiler requests and large correctness checks can take much longer than the kernel.
They do not describe kernel latency, so report them separately.

## Timing scopes

| Scope | What is timed |
| --- | --- |
| Device events | CUDA events around resident launches |
| Queued events | Events around a queue of launches |
| CUDA graphs | Events around a captured graph replay |
| Synchronized host | Host call through launch submission and context synchronization |

Build, setup, transfers and correctness checks are outside the samples.
For a small kernel, launch overhead can dominate any scope.
Record warmup count, repetitions, order, stream, device conditions and raw samples.
If a library operation allocates its output inside the timed call, say so.

## Correctness before timing

Every timed run is checked first.
For small callers, the native comparison covers complete input and output allocations, inactive regions, allocation tails and guard bytes.
Cover these cases:

- zero elements, one element, full groups, incomplete groups and the maximum count;
- numerical edge values, such as signed zeros, subnormals, infinities and NaNs;
- actual pointer alignment residues.

For large buffers, a comparator states its coverage: an observation window checks selected byte ranges, and a complete comparator reads every byte that the claim needs.

### The proven relation decides

When a kernel has a proved relation to its source, that relation decides the result:

- for an **exact** plan, every output must equal the source words bit for bit;
- for a **budget** plan, every output must lie inside the declared output budget of the source chain.

A violation is fatal.
The KernelBench comparison against PyTorch eager, `allclose(atol=1e-4, rtol=1e-4)`, still runs and is reported next to it.
PyTorch eager numerics depend on which library kernel it selects, and that changes between GPUs.
A result that passes only its proven relation is reported as a proven-budget pass, with its eager violation count.

### Accept once, then time

Validate each new combination of compiler, pins, target, workload, harness code and torch version once.
Use small edge cases and a full-shape check.
Then reuse the accepted binary for timing sweeps, without rebuilding or repeating the CPU oracles.
The `--full-checks` option of the runners repeats the complete checks.

## KernelBench conventions

The published results use these conventions.

- **Revision.** KernelBench at commit
  [`423217d9`](https://github.com/ScalingIntelligence/KernelBench/tree/423217d9fda91e0c2d67e4a43bf62f96f6d104f1),
  at the original problem shapes.
- **Correctness.** Every KCert output must pass the pinned evaluator check, `allclose(atol=1e-4, rtol=1e-4)` against eager, on each timed input.
  An accepted build can skip this comparison only when the proved error bound of the problem is inside that tolerance.
- **TF32 correctness.** A result in a TF32-on cell must match TF32 eager with `allclose(atol=1e-2, rtol=1e-2)`.
  Otherwise its error against an FP64 reference must be no worse than the error of TF32 eager.
- **Seeds.** Each result is timed with two input seeds where the record has two.
- **Ratio.** Baseline time divided by KCert time, using medians.

### Labels

| Label | Rule |
| --- | --- |
| Win | Above 1.0x in every seed and every timing scope |
| Parity | At or above 0.95x in every seed and scope, but not a win |
| Below | Any other result |

### Correctness labels

| Label | Meaning |
| --- | --- |
| Exact | Every output word equals the source or PyTorch Model word |
| Certified to the evaluator's tolerance | A proved bound lies inside `1e-4 + 1e-4 * abs(exact)` |
| Certified to a proved bound (N x the tolerance) | A proved bound is N times the tolerance; the measured error is given beside it |

A first-order error estimate that is not a Rocq theorem never gets a "certified" label.

!!! note "What the proofs relate"
    The proofs relate the generated kernel to its hand-written MLIR source.
    The correspondence between that source and the PyTorch Model, and the weight binding, are not proved.
    The native comparison against PyTorch tests that correspondence on the timed inputs.

### Evaluation matrix

Results are scored per GPU in four cells:

| | PyTorch default | TF32 on |
| --- | --- | --- |
| **eager** | cell 1 | cell 2 |
| **`torch.compile`** | cell 3 | cell 4 |

- **PyTorch default** means `torch.backends.cuda.matmul.allow_tf32 = False` and `torch.backends.cudnn.allow_tf32 = True`.
- **TF32 on** means both flags are `True`.
- Each cell compares against one torch mode under one TF32 setting.
  A KCert result is scored only against torch with the same TF32 setting, and a TF32 result is never scored against an FP32 baseline.
- In the PyTorch-default cells, only results whose arithmetic class fits the PyTorch default are eligible.
  For example, every GEMM must be FP32.
- In a cell, a problem takes the label of its best eligible result.
- The headline A100 Level 1 and Level 2 records use the faster of eager and warmed `torch.compile(fullgraph=True)` as the baseline.

[KernelBench results](../project/results.md) links to the current tables.

## Report template

```text
Workload and source revision:
Caller contract and numerical requirements:
Compiler build and tool identities:
Device identity and conditions:
Pass schedule and launch:
Replay record and binary receipt:
Native comparison coverage and callers:
Warmups, repetitions, stream, and sample order:
CUDA-event results:
Synchronized-host results:
Engineering, request, build, comparison, and setup costs:
Selected candidate and confirmation:
Remaining capabilities and external premises:
```

Keep summarized results in the kernel package under `bench/problems/<kernel>/`.
Keep generated receipts, logs and raw samples under `outputs/<experiment>/`.

## Further reading

- [Bring your own kernel](../get-started/your-kernel.md)
- [Numerical correctness](../concepts/numerics.md)
- Maintainer guides:
  [benchmark guide](https://github.com/ut-infraai/kcert/blob/main/docs/BENCHMARK_GUIDE.md),
  [experimental benchmarking](https://github.com/ut-infraai/kcert/blob/main/docs/EXPERIMENTAL_BENCHMARKING.md) and
  [KernelBench results](https://github.com/ut-infraai/kcert/blob/main/docs/KERNELBENCH_RESULTS.md).
