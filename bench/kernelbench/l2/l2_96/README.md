# KernelBench L2 #96: ConvTranspose3d → ×0.5 → MaxPool3d → global average → clamp(0, 1)

Part of [#481](https://github.com/ut-infraai/kcert/issues/481) (tracker [#479](https://github.com/ut-infraai/kcert/issues/479)). Method, checks and calibration are in the [shared README](../common/README.md).

**Pinned problem.** `96_ConvTranspose3d_Multiply_Max_GlobalAvgPool_Clamp.py` at KernelBench `423217d9`, SHA-256 `164edd01…a2e6`.
- `ConvTranspose3d(3, 16, 3, stride=2, padding=1)` (with bias) on `torch.rand` `[128, 3, 16, 32, 32]`.
- Then `× 0.5` (a Python float), `MaxPool3d(2)`, `AdaptiveAvgPool3d(1)` and `clamp(0, 1)`. The output is `[128, 16, 1, 1, 1]`.

The eager conv is cuDNN's FP32 dgrad engine; compile runs the same conv.

**Status: win, exact.** 8.65× / 8.62× over the faster baseline (compile). The mean's summation bound uses at most 2.2% of the tolerance.

| seed | KDSL (ms) | eager | compile | ratio | conv / pool / partial / mean |
|---|---|---|---|---|---|
| 20261026 | **2.385** | 21.37 | 20.62 | 8.65× | 1.609 / 0.694 / 0.093 / 0.027 |
| 20261027 | **2.389** | 21.35 | 20.59 | 8.62× | 1.614 / 0.695 / 0.092 / 0.027 |

## Pipeline

| Stage | Source | Registered schedule | Launch, registers |
|---|---|---|---|
| conv | as #50 | `contraction.ordered_fp32_conv [8, 32, 16, 512, 63488]` | 63488 × 512, 44 |
| pool | PyTorch's max (from −inf, NaN kept, depth/height/width order) over 2×2×2 of `(y + conv_bias[c]) · 0.5` | `loop.unroll_hint 8`, `loop.map_output_folds_tiled [2048, 256, 57]` static | 116736 × 256, 25 |
| partial | per row and pooled column `w`: `Σ` from +0 of the 465 pooled values in (depth, height) order | `loop.unroll_hint 16`, `loop.map_output_folds [2048, 32]` | 2048 × 32, 50 |
| mean | per row: `Σ` from +0 of the 31 partials, `/ 14415`, `clamp(0, 1)` (NaN passes) | `loop.unroll_hint 16`, `loop.map_output_folds [2048, 32]` | 2048 × 32, 42 |

## Checks (both seeds)

- **Words.** Every `y`, `pooled`, `partial` and output word is bitwise equal to its oracle (the strict conv chain, then torch FP32 traces of each source) at 2048, 17 and 0 active rows.
- **Summation bound.** Every output satisfies `|out − mean| ≤ γ_496 mean|v| + u|mean|` against the exact mean of the pooled words. The bound is at most 0.022× the tolerance, and the measured error at most 2.3e-4× of it.
- **Agreement with eager.** 0 pinned-allclose violations; the largest difference is 3.0e-8. PyTorch reduces the mean in another order.
- **Memory.** Inputs, parameters, inactive words and guards are unchanged.

Small modeled callers, sanitizers (0 errors) and records are in evidence/, from run.py and experiment.py.

## Calibration

The survey modelled 1.35 ms (15.3×). The difference is the conv (1.61 ms against 0.61 ms modelled). Pool and mean take 0.81 ms (0.74 ms modelled).
