# KernelBench L2 #8: Conv3d, divide, MaxPool3d, global average, bias, channel sum

This package tracks [#485](https://github.com/ut-infraai/kcert/issues/485) (class A1) in the [KernelBench Level 2 campaign](https://github.com/ut-infraai/kcert/issues/479).

- Pinned model ([`8_Conv3d_Divide_Max_GlobalAvgPool_BiasAdd_Sum.py`](https://github.com/ScalingIntelligence/KernelBench/blob/423217d9fda91e0c2d67e4a43bf62f96f6d104f1/KernelBench/level2/8_Conv3d_Divide_Max_GlobalAvgPool_BiasAdd_Sum.py)): `sum_c(mean(maxpool2(conv(x) / 2)) + bias)`.
- `nn.Conv3d(8, 16, 3)` with default bias `b0`, on `torch.rand` `[128, 8, 16, 64, 64]`. The output is `[128, 1, 1, 1]`.
- The survey classed it A1 because the eager convolution is cuDNN TF32. Here the convolution is **exact FP32**, which passes the pinned check against the TF32 eager output: the seed-42 probe gave 0.08× the tolerance, and the runs below give 0 violations. So the only approximation in the chain is FP32 rounding, and the bound against the exact real chain is proved.

**Status: win, certified to a proved bound (3.0× the tolerance).**

| Seed | KDSL | Eager | `torch.compile` | KDSL / faster | allclose vs eager | Proved bound / tolerance | Measured error / tolerance (vs exact) |
|---|---:|---:|---:|---:|---|---:|---:|
| 20261026 | 3.813 | 4.784 | 4.944 | 1.254 | 0 violations (max diff 1.8e-5) | 3.02 | 0.0037 |
| 20261154 | 3.814 | 4.781 | 4.940 | 1.253 | 0 violations (max diff 1.7e-5) | 3.02 | 0.0032 |

These are device-event medians in ms, from 2 rounds × 20 interleaved repetitions in one fresh process per seed. Eager is the faster baseline, and compile passes `allclose` against eager. Stage medians: conv 3.41, pool 0.33, the three sums 0.13 in total.

## Source pipeline

[workload.py](workload.py) builds one exact `SourcePipeline` of five registered stages, using the [kernelbench_l2_common](../common/README.md) generators:

| Stage | Source | Schedule |
|---|---|---|
| conv | strict FP32 direct Conv3d without bias (L1 generator) | `contraction.ordered_fp32_conv`, tile `[16, 64, 16, 16, 64, 2, 1]` (from a screen) |
| pool | 2×2×2 max (from −inf, PyTorch's NaN rule) of `(y + b0) / 2` | `loop.unroll_hint 8`, `loop.map_output_folds_tiled` |
| partial | per channel and pooled column, the sum from +0 over the 7 × 31 pooled words | `loop.map_output_folds_tiled [rows, 32, 1]` |
| mean | the sum from +0 of the 31 partials, `/ 6727`, `+ bias` | `loop.map_output_folds` |
| sum | the sum from +0 over the 16 channels | `loop.map_output_folds` |

- The mean is split into two folds because a single 6727-term fold per row ran at 0.13 ms with one thread per row.
- **Shared changes.** None: no compiler, pass or printer file changed.

## Numerical policy and certificate

[ChainPolicy.v](../../../../src/policies/kernelbench_l2_8/ChainPolicy.v), `l2_conv8_chain_error`, composes:
- `policy_fma_chain_error` for every conv word: the ordered FMA chain of 216 terms, `γ_216 Σ|wx| + 216(1+u)^216 2^-150`;
- `policy_transport_add_word` and `policy_transport_divide` for the lane `(c + b0) / 2`;
- `policy_transport_max_fold` for the window;
- `policy_transport_sum` for each of the three sums;
- `policy_transport_divide` and `policy_transport_add_word` for `/ 6727` and the bias.

Any common envelopes per column, per channel and over the channels compose. The certificate in experiment.py takes their maxima from the computed words and checks every output against the bound in FP64. The exact chain uses the FP64 convolution of the caller words, with a `1e-12 Σ|w||x|` slack.

- The bound reaches 3.0× the tolerance. It is dominated by the worst-case sum terms, `γ_n Σ|y|`.
- The measured error is 0.003–0.004× the tolerance.
- The link from each stage source to its word function is checked bitwise at every output: every intermediate allocation is checked against independent device traces.

## Checks

- **Original shape** (experiment.py via `kernelbench_l2_common/experiment.py`), one fresh process per seed:
  - intake, schedules, fresh replay and receipt-bound cubins;
  - at full, one-image and zero activity, and again after timing: `y` (the L1 strict chain oracle), `m`, `p`, `a` and `out` (torch FP32 traces in source order) bitwise;
  - inactive words, inputs, parameters and 4096-byte guards unchanged;
  - the pinned allclose against eager.

  Evidence: `evidence/original-seed{20261026,20261154}.json.gz`.
- **Small modeled checks** (run.py): uniform, large-offset and special (NaN, inf, −0) families at full, one-image and zero activity. In each, the candidate pipeline equals the ordered original sources and the integer-rational conv oracle followed by the CPU traces. The record replays in a fresh process. Evidence: evidence/small-checks.json.
- **Sanitizers.** compute-sanitizer memcheck, racecheck and synccheck (`--launch-timeout 0`) on the 2-image pipeline at full, one-image and zero activity report 0 errors (evidence/sanitizer.txt).

## Reproduce

```sh
CUDA_VISIBLE_DEVICES=1 $PY -I -B bench/problems/kernelbench_l2_8/experiment.py --upstream UPSTREAM_DIR --seed 20261026 --output OUT
CUDA_VISIBLE_DEVICES= $PY -I -B bench/problems/kernelbench_l2_8/run.py --output OUT/checks
```
