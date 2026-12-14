# KernelBench L2 #50: ConvTranspose3d → ×scale1 → AvgPool3d → +bias → ×scale2

Part of [#481](https://github.com/ut-infraai/kcert/issues/481) (tracker [#479](https://github.com/ut-infraai/kcert/issues/479)). Method, checks and calibration are in the [shared README](../common/README.md).

**Pinned problem.** `50_ConvTranspose3d_Scaling_AvgPool_BiasAdd_Scaling.py` at KernelBench `423217d9`, SHA-256 `c094d915…3765`.
- `ConvTranspose3d(3, 16, 3, stride=2, padding=1)` (with bias) on `torch.rand` `[128, 3, 16, 32, 32]`.
- Then `× scale1` (a parameter, 0.5), `AvgPool3d(2)`, `+ bias[16,1,1,1]` and `× scale2` (a parameter, 1.0).
- The output is `[128, 16, 15, 31, 31]`.

The eager conv is cuDNN's FP32 `convolveNd_dgrad_float_engine` (17.7 ms of the 21.9 ms forward). Compile runs the same conv.

**Status: win, exact.** 8.63× / 8.60× over the faster baseline (compile).

| seed | KDSL (ms) | eager | compile | ratio | stage times: conv / pool |
|---|---|---|---|---|---|
| 20261026 | **2.310** | 21.89 | 19.94 | 8.63× | 1.620 / 0.703 |
| 20261027 | **2.309** | 21.85 | 19.86 | 8.60× | 1.620 / 0.703 |

## Pipeline

[workload.py](workload.py) builds one exact `SourcePipeline` of two stages:

| Stage | Source | Registered schedule | Launch, registers |
|---|---|---|---|
| conv | strict FP32 gather form of the transposed conv without bias (one group, grouped prefix) | `contraction.ordered_fp32_conv [8, 32, 16, 512, 63488]` (phase kernel, #453) | 63488 × 512, 44 regs |
| pool | per row `b·16+c` and pooled position: `Σ_{2×2×2, from +0} ((y + conv_bias[c]) · scale1)`, then `/ 8`, `+ bias[c]`, `· scale2` | `loop.unroll_hint 8` on the window fold, `loop.map_output_folds_tiled [2048, 256, 57]` static | 116736 × 256, 31 regs |

The scales are read from one-word views of the module's parameters.

## Checks (both seeds)

- **Words.** Every one of the 251,983,872 `y` words is bitwise equal to the strict source chain, and every one of the 29,521,920 outputs is bitwise equal to the FP32 trace of the pool source. This holds at 2048, 17 and 0 active rows.
- **Agreement with eager.** 0 pinned-allclose violations. 97.9% of the outputs are bitwise equal to eager; the largest difference is 2.4e-7.
- **Memory.** Inputs, parameters, inactive words and guards are unchanged.
- **Other evidence.**
  - small modeled callers: checks.json.gz, from run.py;
  - compute-sanitizer: sanitizer.json, 0 errors in memcheck, racecheck and synccheck;
  - development screens: screens.json.

Records: original-seed20261026.json.gz, original-seed20261027.json.gz, summary.json, construction.json.

## Calibration

The survey modelled 1.27 ms (15.5×). Its modelled conv was the store-bound time of the 1 GB output, 0.61 ms; the registered phase kernel takes 1.62 ms. The screened phase launches are in screens.json.
