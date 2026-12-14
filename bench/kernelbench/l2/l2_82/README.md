# KernelBench L2 #82: Conv2d, tanh, scale, bias, MaxPool2d

This package tracks [#485](https://github.com/ut-infraai/kcert/issues/485) (class A1) in the [KernelBench Level 2 campaign](https://github.com/ut-infraai/kcert/issues/479). The approximate stage is tanh (the declared exponential) after an exact convolution, followed by piecewise-linear operations.

- Pinned model ([`82_Conv2d_Tanh_Scaling_BiasAdd_Max.py`](https://github.com/ScalingIntelligence/KernelBench/blob/423217d9fda91e0c2d67e4a43bf62f96f6d104f1/KernelBench/level2/82_Conv2d_Tanh_Scaling_BiasAdd_Max.py)): `maxpool4(tanh(conv(x)) * 2 + bias)`.
- `nn.Conv2d(8, 64, 3)` on `torch.rand` `[128, 8, 256, 256]`. The output is `[128, 64, 63, 63]`.
- The eager convolution is FP32 (small input-channel count). Compile's convolution is TF32, and its output **fails** `allclose` against eager; it still counts as the baseline (#479).

**Status: parity (within 1.2%), certified to the evaluator's tolerance** (bound 0.32× the tolerance).
The 2026-11-12 audit added CUDA-graph timing: 1.006–1.019× on events and 0.965–0.972× on graphs against `torch.compile`, so #82 stays at parity.

| Seed | KDSL | Eager | `torch.compile` | KDSL / faster | allclose vs eager | Proved bound / tolerance | Measured error / tolerance (vs exact) |
|---|---:|---:|---:|---:|---|---:|---:|
| 20261026 | 7.468 | 23.392 | 7.474 | 1.001 | 0 violations (max diff 1.1e-6) | 0.320 | 0.0086 |
| 20261154 | 7.540 | 23.463 | 7.452 | 0.988 | 0 violations (max diff 1.0e-6) | 0.321 | 0.0084 |

These are device-event medians in ms, from 2 rounds × 20 interleaved repetitions in one fresh process per seed. Stage medians: conv 6.01–6.07, pool 1.48.
- **The ceiling.** The exact FP32 convolution takes 80% of the pipeline, and the pool reads the 2.1 GB conv output at memory bandwidth. Compile's own convolution is TF32, which this problem's FP32 reference rules out for KDSL.

## Source pipeline

[workload.py](workload.py) builds one exact `SourcePipeline` of two registered stages:

| Stage | Source | Schedule |
|---|---|---|
| conv | strict FP32 direct Conv2d without bias | `contraction.ordered_fp32_conv`, tile `[64, 64, 2, 16, 64, 2, 1]` |
| pool | the 4×4 window max fold of the conv words (from −inf, PyTorch's NaN rule), then `tanh(m + b0) · 2 + b` with the stable tanh | `loop.unroll_hint 16`, `loop.map_output_folds_tiled` |

- **The stable tanh** is in `kernelbench_l2_common/sources.py` (additive). It computes:
  - `t = −2|x|` (`x·2` for `x < 0`, else `x·−2`);
  - `e = exp(t)` with the declared `fp32-exp-approx/v1`;
  - `q = (1 − e)/(1 + e)`;
  - `q·−1` for `x < 0`.

  The exponential's argument is never positive.
- **Max first.** `g(v) = tanh(v + b0)·2 + b` is nondecreasing, so `max_l g(y_l) = g(max_l y_l)` in the reals. The source evaluates `g` once per window instead of 16 times. The Model's chain is the reference of the bound.
- **Shared changes.** None: no compiler, pass or printer file changed.

## Numerical policy and certificate

[ChainPolicy.v](../../../../src/policies/kernelbench_l2_82/ChainPolicy.v):
- `l2_max_fold_monotone` and `l2_tanh_nondecreasing` (by `policy_nondecreasing_derivative`): the exact chain `max_l (tanh(conv_l + b0)·2 + b)` equals `tanh(max_l conv_l + b0)·2 + b`.
- `l2_tanh_word_error`: the tanh word is within `2.5e-6 + u|x| + 2^-150` of `tanh x`. The proof uses:
  - `policy_exp_nonpositive`;
  - one rounding per strict operation, including the subtraction transport `l2_subtract_relative` of the GELU module;
  - the 1/2-Lipschitz dependence of `(1 − e^t)/(1 + e^t)` on the rounded argument (`policy_tanh_lipschitz`).
- `l2_conv82_chain_error` composes:
  - `policy_fma_chain_error` (the 16 window words);
  - `policy_transport_max_fold`;
  - `policy_transport_add_word`;
  - the tanh transport (`policy_activation_transport` with Lipschitz 1);
  - `policy_transport_scale`;
  - `policy_transport_add_word`.

experiment.py evaluates the bound per output in FP64 from the computed words, against the Model's exact chain (FP64 convolution of the caller words, FP64 tanh).
- The bound is 0.32× the tolerance: **certified to the evaluator's tolerance**.
- The measured error is 0.009× the tolerance.

## Checks

- **Original shape.** One fresh process per seed, via `kernelbench_l2_common/experiment.py`:
  - intake, schedules, fresh replay and receipt-bound cubins;
  - at full, `OC + 1` rows and zero activity, and after timing: `y` (L1 strict chain oracle) and `out` (torch FP32 trace with the device trace of the declared exponential, checked first on 8052 fixture cases) bitwise;
  - inactive words, inputs, parameters and guards unchanged;
  - the pinned allclose against eager.

  Evidence: `evidence/original-seed{20261026,20261154}.json.gz`.
- **Small modeled checks** (run.py): uniform, wide and special (NaN, inf, −0) families at full, partial and zero activity. In each, the candidate equals the ordered original sources and the integer-rational conv oracle followed by the CPU trace. The record replays in a fresh process. Evidence: evidence/small-checks.json.
- **Sanitizers.** compute-sanitizer memcheck, racecheck and synccheck on the 2-image pipeline at full, partial and zero activity report 0 errors (evidence/sanitizer.txt).
