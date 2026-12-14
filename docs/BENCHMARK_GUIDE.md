# Benchmark guide: measure an accepted candidate

A benchmark measures a receipt-bound binary on a defined workload and device.
Formal passes establish modeled legality.
Native comparisons test recorded external executions.
Timing samples answer the separate performance question.

Use the [user guide](REPOSITORY_USER_GUIDE.md) to build and compare your first candidate.
The [ReLU report](../bench/problems/kernelbench_relu/optimizations/vectorize/REPORT.md) provides a completed large-workload example.

For a missing transformation, use the separate [experimental path](EXPERIMENTAL_BENCHMARKING.md).
Apply existing verified passes first, then edit and benchmark the resulting MLIR directly.
Use the measured gain to select new shared proof work.
Experimental records identify the candidate as unverified and retain its diff and baseline.

## Fix the comparison problem

Record original source, contract, numerical requirements, shapes, active count, input data, target, and comparison oracle.
Keep these inputs fixed across candidate comparisons.
Record compiler build identity, exact pass schedule, launch, emitted bytes, and binary receipt for every candidate.

Use the same timing scope for competing implementations.
Compare compiler and CUDA kernels at the same launch when studying code generation.
Report library operations according to their actual allocation and execution behavior.

## Choose candidates from feedback

State a concrete hypothesis before proposing a candidate.
For example, grouped transport may reduce memory-instruction overhead at a fixed launch.
Apply `loop.vectorize` through the compiler, inspect PTX/SASS, and measure the accepted binary.
Then choose another launch or retain the candidate based on the result.

Use a small set of informed trials.
Record rejected proposals, resource limits, instruction differences, raw samples, and subsequent decisions.
The [ReLU decision log](../bench/problems/kernelbench_relu/optimizations/vectorize/DECISIONS.md) records four launch trials and their reasoning.
An exhaustive programmatic sweep is optional and has no correctness advantage over checked informed proposals.

## Separate experiment phases

| Phase | What to record |
| --- | --- |
| Engineering | Admission-rule or pass development and proof work |
| Compiler requests | Intake, queries, premise checking, schedule reconstruction, and replay time |
| Build | Lowering, binary generation, inspection, and loaded resource checks |
| Correctness | Model probes, native comparisons, edge cases, guards, and complete workload checks |
| Resident setup | Device allocation, input transfer, reference preparation, and function loading |
| Measurement | Warmups and repeated operation samples under a stated scope |

Compiler requests currently reconstruct source admission and the schedule.
Large comparisons can spend substantial time transferring bytes and computing a CPU oracle.
Neither duration describes the candidate's resident kernel latency.
Report them separately so another experiment can reproduce the cost.

## State the timing scope

The source benchmark runner records two latency definitions:

| Measurement | Scope |
| --- | --- |
| `device_event_ms` | CUDA events surrounding one launch on the default stream |
| `synchronized_host_ms` | Host call through launch submission and context synchronization |

Build, setup, transfers, and correctness comparisons happen outside those samples.
Event measurements can include host enqueue gaps between recorded operations.
Host measurements include submission and synchronization costs.
A small kernel can be dominated by launch-related overhead under either recorded scope.

The [resident benchmark runner](../runtime/launch/resident_benchmark.py) also compares library and independent CUDA operations.
State whether a library operation allocates its output inside the measured call.
Record warmup count, repetitions, order, stream, device conditions, and raw samples.
The runner derives static FP32 and `int64` buffer types and capacities from the
admitted source parameters. Returned library outputs must have the source's
element type and active element count. Active comparison boundaries use that
type's byte width, so an `int64` result includes its complete eight-byte cells.
Other source buffer types require an explicit adapter extension. The
[typed resident regression](../test/differential/test_typed_resident.py) checks
FP32 pointwise addition and mixed FP32-input/`int64`-output argmax, including
returned outputs, inactive bytes and allocation tails.

## Decide correctness by the proven relation

The TF32 convolution runners follow `proven-budget/v1` ([bench/common/correctness.py](../bench/common/correctness.py)).

The proven relation decides whether a run passes:
- for budget plans, every output must lie inside the declared output budget of the TF32 source chain;
- for exact plans, every output must equal the source words bitwise.

The runner checks this relation first, and any violation is fatal.

The KernelBench `allclose(atol=rtol=1e-4)` comparison against torch eager still runs. Each validation entry stores:
- `correctness_policy`;
- `eager_allclose_passed`;
- `eager_allclose_informational`;
- the violation counts.

A failed eager comparison is reported, but it does not reject the run.

The reason: torch eager's numerics depend on the kernel cuDNN selects, which changes with the GPU.
- On the H100 PCIe, eager with TF32 allowed ran FP32 kernels for the 3D convolutions (KernelBench L1-060, L1-066).
- It ran TF32 for the strict-FP32 Winograd problem (L1-071).
- It rounded TF32 differently from the A100 for the pointwise convolution (L1-087).

The KCert outputs were inside their proven bounds in every case.
A result that passes only the proven relation is not a KernelBench pass at `1e-4`, so report it as a proven-budget pass, and state the eager violation count next to it.

`KCERT_CORRECTNESS_POLICY=eager-allclose` restores the earlier protocol, where a failed eager comparison is fatal. Use it to reproduce records taken before this policy.
A runner that skips the proven check keeps the eager comparison as its gate whatever the policy. One example is the NHWC runner with `--skip-checks`.
Runners outside the TF32 convolution family keep the eager comparison as their gate.

Level 2 follows the same rule:
- The shared runner [kernelbench_l2_common/experiment.py](../bench/problems/kernelbench_l2_common/experiment.py) and the TF32 runners of L2-001, L2-031, and L2-032 apply it with `--full-checks`.
  - Every checked allocation is first compared, fatally, with its independent oracle of the source chain, bitwise or within its declared budget.
  - The shared runner treats the relation as proven only when the operator output is one of the checked allocations.
- The trusted-base acceptance path checks no source relation, so its eager comparison stays the gate.
  - It skips that comparison only when the proved bound of the active target profile (`KCERT_PROFILE`) is at most the evaluator tolerance.
  - The bounds are in [proved_bounds.json](../bench/problems/kernelbench_l2_common/proved_bounds.json), with one table per profile.
  - A problem without a value, or a profile without a table, is uncertified, so the comparison runs.
  - [derive_bounds.py](../bench/problems/kernelbench_l2_common/derive_bounds.py) derives the `h100@v0` table from the compiler's `h100@v0` descriptions.
- The extra training-state comparisons with eager in the L2-011/L2-019, L2-061/L2-077, and L2-067/L2-073 oracles stay fatal.
- The [GEMM family runner](../bench/problems/kernelbench_l2_gemm/run.py) is exact and keeps its eager gate.

## Native comparison coverage

For small callers, compare complete input and output allocations, inactive regions, tails, and guards.
Cover zero, one element, full groups, incomplete groups, and maximum count.
Check relevant numerical edge values and actual pointer alignment residues.
The runnable [integer](examples/quickstart.py) and [FP32](examples/fp32.py) scripts provide starting cases.

For large compact buffers, use a native comparator with explicit coverage.
An observation window checks selected byte intervals.
A complete comparator reads every byte required by its stated workload claim.
Report those scopes separately.

A final candidate should have full-workload confirmation appropriate to the claim.
Retain the exact binary, original caller data, comparator implementation, device identity, and result.
Finite comparison evidence leaves external universal correspondence premises in the acceptance statement.

## Avoid expensive model probes

Admission computes bounded execution evidence symbolically.
`execute` and `execute_original` perform concrete interpreted work with evaluator limits.
Use them for small executable examples and finite semantic checks.
Use native execution and an independent comparator for benchmark-scale workloads.
Increasing `request_timeout` cannot remove evaluator limits.

## Recorded ReLU study

The completed vector study used 1,610,612,736 FP32 elements and approximately 6.44 GB per main buffer.
Its complete checks reset and read both buffers and calculated a CPU bit oracle.
The runner used synchronous 1 MiB transfers and repeated host-buffer construction.

Recorded stages took 751.54 seconds.
Correctness comparisons accounted for approximately 598 seconds; measurements accounted for approximately seventeen seconds.
These figures exclude pass development and unrecorded agent deliberation.
The [report](../bench/problems/kernelbench_relu/optimizations/vectorize/REPORT.md) retains exact candidate measurements and validation records.

The selected candidate's historical latency applies to that workload, device, toolchain, and timing scope.
A new workload needs its own measured comparison.
The study demonstrates reusable compiler-driven transformations and exposes harness costs to improve.

## Accept-once validation for timing runs

Validate each new `(compiler, pins, target, workload, harness)` build once on small edge/tail cases and a full-shape check, then reuse the accepted artifact for timing sweeps without repeating CPU bit-oracles or synchronous 1 MiB transfers on every run.
Keep `--full-checks` as an opt-in flag when re-verifying full oracles, partial/zero activity, guards, or post-timing comparisons.
Always report the eager `allclose` result alongside the proven-relation verdict.

## Report template

Use these fields in an experiment report:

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

Store summarized results in the workload package.
Store generated receipts, logs, and raw samples under `outputs/<experiment>/`.
