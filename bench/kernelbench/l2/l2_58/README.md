# KernelBench L2 #58: ConvTranspose3d, LogSumExp, HardSwish, Subtract, Clamp

Part of [#498](https://github.com/ut-infraai/kcert/issues/498) (Level 2 tracker [#479](https://github.com/ut-infraai/kcert/issues/479)).
The channel-logsumexp stage, the proved bounds and the batch's results are in
[kernelbench_l2_lse_conv](../l2_lse_conv/README.md).

**Status: win (7.71× the faster baseline, `torch.compile`), certified to the evaluator's tolerance.** The proved bound
`l2l58_chain_error` is at most 0.034× the tolerance at every output; the measured error against the FP64 Model is
0.0011× the tolerance.

**Model.** The pinned `58_ConvTranspose3d_LogSumExp_HardSwish_Subtract_Clamp.py` (SHA-256 `d89693a52be9080c…`)
computes `clamp(e * sigmoid(e + 3) / 6 - bias, -1, 1)` with `e = logsumexp(ConvTranspose3d(3, 16, 3, stride 2,
padding 1)(x), dim=1)`, on `torch.rand` `[128, 3, 16, 32, 32]`. The output is `[128, 1, 31, 63, 63]`. The eager
convolution is FP32 (cuDNN, 3 input channels).

| Seed | KDSL | eager | compile | KDSL / faster | allclose vs eager | Proved bound / tolerance (max; median) | Measured error / tolerance |
|---|---:|---:|---:|---:|---|---:|---:|
| 20261026 | 2.434 | 24.206 | 18.766 | 7.71 | 0 violations (max diff 1.8e-7) | 0.034; 0.029 | 0.0011 |
| 20261154 | 2.433 | 24.203 | 18.750 | 7.71 | 0 violations (max diff 1.8e-7) | 0.034; 0.029 | 0.0011 |

Device-event medians in ms, 2 rounds × 20 interleaved samples after 5 warm-ups, one fresh process per seed. Stage
medians: conv 1.63, lse 0.83.

## Pipeline

One exact `SourcePipeline` of two registered stages ([workload.py](workload.py)):

| Stage | Source | Schedule |
|---|---|---|
| `conv` | the strict FP32 gather form of the transposed convolution without its bias (the #50 / #96 conv) | `contraction.ordered_fp32_conv`, phase launch `[8, 32, 16, 512, tiles]` |
| `lse` | per batch and position: `v_c = y_c + conv_bias[c]`; the ordered max, the ordered sum from +0 of `exp(v - max)` (declared `fp32-exp-approx/v1`), `log(sum) + max` (declared `fp32-log-approx/v1`); then `q = e + 3`, the stable sigmoid `s(q)` of #485, `(s * e) / 6`, `- bias[0]`, `clamp(-1, 1)` | `loop.map_output_folds_tiled [128, 256, 481]` static |

## Checks

- **Original shape** (experiment.py, the shared runner `kernelbench_l2_common/experiment.py`):
  construction with public intake, the registered schedules, fresh-process replay and a receipt-bound build; on GPU 1
  from poisoned workspace and output, at full, partial (17 conv rows, 1 batch) and zero activity: every `y` word
  bitwise equal to the strict conv chain, every output bitwise equal to the torch FP32 trace of the lse source
  (kernelbench_l2_lse_conv/trace.py), inactive words, inputs, parameters and 4096-byte guards unchanged, the pinned
  `allclose` against eager; the certificate at full activity; the same checks after timing.
- **Small modeled checks** (run.py): original-shape admission and pipeline checks; at `[2, 3, 2, 3, 3]`
  with 4 output channels, uniform, wide and NaN/infinity families at full and partial activity, the candidate
  pipeline equals the ordered original sources and the integer-rational conv oracle plus the trace; fresh replay.
- **Sanitizers**: memcheck, racecheck and synccheck, 0 errors and 0 hazards (`evidence/sanitizer.json`).

Evidence: evidence/.
