# Level 2 phase staging follow-up

Apply the registered `contraction.tf32_phase_staged [323]` mapping to #2, #38,
#91 and #100 at their original dimensions. The #38 adapter exposes the same
request between the average-pool producer and the existing spatial softmax.
All eight original-size runs use the immutable compiler from the initial
[#506 validation](../README.md).

| L2 | Seed | Prior KDSL ms | Staged KDSL ms | Event speedup | Graph speedup | Bound / tolerance | Exact-real error / tolerance |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2 | 20261026 | 11.7180 | 10.5047 | 0.7384× | 0.7275× | 40.550× | 2.9543× |
| 2 | 20261154 | 11.7940 | 10.5912 | 0.7363× | 0.7250× | 39.731× | 3.0785× |
| 38 | 20261026 | 7.7169 | 7.2315 | 0.7949× | 0.7805× | 0.00043013× | 0.00001492× |
| 38 | 20261154 | 7.8080 | 7.2586 | 0.7926× | 0.7805× | 0.00043372× | 0.00001516× |
| 91 | 20261026 | 18.4315 | 18.6378 | 0.2378× | 0.2219× | 0.27537× | 0.005428× |
| 91 | 20261154 | 18.7377 | 18.6563 | 0.2271× | 0.2207× | 0.28178× | 0.005090× |
| 100 | 20261026 | 52.0080 | 56.4378 | 0.2679× | 0.2637× | 18.846× | 0.9098× |
| 100 | 20261154 | 51.9300 | 56.0568 | 0.2726× | 0.2664× | 18.512× | 0.8989× |

The previous KDSL times use the confirmed schedules in the
[transposed-convolution package](../../../../bench/kernelbench/l2/l2_tconv/README.md#faster-phase-grids-november-3)
and [softmax package](../../../../bench/kernelbench/l2/l2_softmax_tf32/README.md#original-shape-confirmations).
The staged comparisons use the faster pinned eager or warmed compiled PyTorch
baseline for each seed and timing scope. All four remain below baseline.
#2 and #38 reduce complete pipeline latency by about 10% and 6–7%, respectively.
#91 stays near its previous latency. The old mapping remains the faster choice
for #100.

Every original run checks all stages, full, partial and zero activity, inputs,
guards, inactive words, eager comparison, poisoned graph replay and outputs
after timing. #38 and #91 are certified to evaluator tolerance. #2 and #100
are certified to their existing proved bounds, which are wider than that
tolerance. All eager comparisons pass.

## Matched contraction sweeps

The sweeps compare the old grid 431 against staged grids 215, 323 and 431 on
identical original-capacity inputs and weights at seed 20261026. All contraction
words match the old mapping in the direct, poisoned graph and post-timing
comparisons. These are contraction-only development timings.

| L2 | Old 431 events / graph ms | Staged 215 | Staged 323 | Staged 431 |
|---|---:|---:|---:|---:|
| 91 | 14.590 / 14.602 | 14.740 / 14.766 | 14.448 / 14.466 | 14.513 / 14.522 |
| 100 | 45.225 / 45.690 | 49.845 / 50.336 | 49.957 / 50.315 | 49.273 / 49.834 |

The staged kernel reduces register use from 229 to 163 on #91 and from 232 to
167 on #100. At matched grid 431 it is about 0.5% faster on #91 and 9% slower on
#100. The timing results support keeping the opt-in mapping selection.

[Original records](evidence/original-runs.json), [matched sweep summaries](evidence/matched-grid-runs.json)
and the [manifest](evidence/manifest.json) record the measurements, build
and replay summaries, and compiler source identity (the 10.8 MB raw dump archive
is omitted from the public repository). The same
50 local Level 2 tests pass with the new #38 runner option.

## Reproduce

Use the pinned KernelBench inputs and compiler from #506, the campaign A100,
and the shared timing lock. For #2 and #100 run
`bench/problems/kernelbench_l2_tconv/experiment.py` with
`--phase-staged --conv-grid 323 --graph-timing`. For #38 and #91 run
`bench/problems/kernelbench_l2_softmax_tf32/experiment.py` with
`--phase-staged --grid 323 --graph-timing`. For #38 also pass
`--pool-block 256 --finish-block 512 --finish-grid 65535`. Supply `--problem`,
`--upstream`, `--output` and seeds `20261026` and `20261154`.

For the contraction comparison, run
`study/compiler_requests/tf32-phase-staging/tune.py` with `--problem 91` or
`--problem 100`, `--old-grid 431`, `--seed 20261026`, and the pinned upstream,
compiler and output paths.
