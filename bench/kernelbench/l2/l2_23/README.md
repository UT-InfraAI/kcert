# KernelBench L2 #23: Conv3d → GroupNorm → mean over (C, D, H, W)

Part of [#481](https://github.com/ut-infraai/kcert/issues/481) (tracker [#479](https://github.com/ut-infraai/kcert/issues/479)). Method, checks and calibration are in the [shared README](../common/README.md).

**Pinned problem.** `23_Conv3d_GroupNorm_Mean.py` at KernelBench `423217d9`, SHA-256 `96771164…10fb`.
- `Conv3d(3, 24, 3)` (with bias) on `torch.rand` `[128, 3, 24, 32, 32]` gives `[128, 24, 22, 30, 30]`.
- Then `GroupNorm(8, 24)` and the mean over every dim but the batch. The output is `[128]`.

**Pinned reference.** The eager and compiled convs run TF32.

**Status: win, certified to the evaluator's tolerance.** 1.69× / 1.58× over the faster baseline (compile). Every stage is exact against its source. The rigorous normalization bound of #490 (`PolicyNormalization.v`, `PolicyMoments.v`) puts every output within 0.196× / 0.200× of the tolerance against the exact operator (the first-order estimate below was 0.24×).

| seed | KDSL (ms) | eager | compile | ratio | conv / moments / nsum1 / 6 small |
|---|---|---|---|---|---|
| 20261026 | **1.272** | 2.539 | 2.144 | 1.69× | 0.768 / 0.180 / 0.265 / 0.19 |
| 20261027 | **1.272** | 2.515 | 2.011 | 1.58× | 0.767 / 0.180 / 0.266 / 0.19 |

Compile's median moved between the two seeds (2.14 / 2.01 ms); the survey measured 1.96 / 2.05 ms.

## Pipeline

| Stage | Source | Registered schedule |
|---|---|---|
| conv | strict FP32 direct conv without bias | `contraction.ordered_fp32_conv [24, 64, 24, 24, 64, 2, 1]` |
| shift | per slice `(b, group)`: the mean (from +0, `/ 90`) of `z = y + conv_bias[c]` over the row `(d, h) = (11, 15)` of its 3 channels | narrow, unroll 8, `loop.map_output_folds [1024, 32]` |
| moments | per slice, owners `(channel, d, w)`: from +0 over the 30 rows `h`, `d = z − k`, `+= d`, `+= d·d` | narrow, unroll 8, tiled `[1024, 128, 16]` |
| combine | per slice, owners `w`: the fold over the 66 `(channel, d)` rows | narrow, unroll 16, tiled `[1024, 32, 1]` |
| stats | per slice: the fold over `w` (30); `mean = k + m1`, `denom = √(var + eps)`; D = 59400 | narrow, unroll 16, `loop.map_output_folds [1024, 32]` |
| nsum1 | per row `b·24+c` and position `(h, w)`: `Σ_d` from +0 of `(((y + conv_bias) − mean) / denom) · weight + bias` | tiled `[3072, 128, 8]` |
| nsum2, nsum3 | `Σ_h` per `(b, c, w)`; then `Σ_c` per `(b, w)` | tiled `[3072, 32, 1]`, `[128, 32, 1]` |
| mean | per batch: `Σ_w`, then `/ 475200` | unroll 16, `loop.map_output_folds [128, 32]` |

## Checks (both seeds)

- **Words.** Every `y` word is bitwise equal to the strict conv chain. Every shift, partial, statistic, sum and output is bitwise equal to its torch FP32 trace.
- **Callers.** The full caller, a consistent prefix (25 conv rows, one slice, its 3 channel rows in both sums, no batch mean), and zero activity.
- **Bound.** Every output is within the bound against the exact GroupNorm followed by the exact mean, computed in FP64:
  - the bound is `mean_i(|w| E_n(|y_i|) + u|w y_i| + u|w y_i + b|) + γ_106 mean|w y + b| + u|out|`;
  - `E_n` is the L1 GroupNorm first-order term with `L' = 126 + 2`, and `κ ≤ 0.18`;
  - the largest bound is 0.24× the tolerance.
- **Agreement with the TF32 eager output.** 0 pinned-allclose violations; the largest difference is 4.7e-8.
  - The output is a mean of normalized values, about 1e-8, so any accurate computation passes. That is why an exact FP32 conv agrees with the TF32 reference here.

Small modeled callers, sanitizers (0 errors) and records are in evidence/.

## Calibration

The survey modelled 1.42 ms (1.38×); measured 1.27 ms.
