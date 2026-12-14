# KernelBench L2 #72: ConvTranspose3d → BatchNorm3d (training) → AvgPool3d → AvgPool3d

Part of [#481](https://github.com/ut-infraai/kcert/issues/481) (tracker [#479](https://github.com/ut-infraai/kcert/issues/479)). Method, checks and calibration are in the [shared README](../common/README.md).

**Pinned problem.** `72_ConvTranspose3d_BatchNorm_AvgPool_AvgPool.py` at KernelBench `423217d9`, SHA-256 `cc65e3be…8ea6`.
- `ConvTranspose3d(3, 16, 3, stride=2, padding=1)` (with bias) on `torch.rand` `[64, 3, 32, 32, 32]` gives `[64, 16, 63, 63, 63]`.
- Then `BatchNorm3d(16)` in training mode (batch statistics; eps 1e-5, momentum 0.1, running statistics updated), and two `AvgPool3d(2)`.
- The output is `[64, 16, 15, 15, 15]`.

The eager conv is cuDNN's FP32 dgrad engine; compile runs the same conv.

**Status: win, certified to the evaluator's tolerance.** 6.57× / 6.55× over the faster baseline (compile). Every stage is exact against its source. The rigorous normalization bound of #490 (`PolicyNormalization.v`, `PolicyMoments.v`) puts every output within 0.965× / 0.878× of the tolerance (#484's seeds) against the exact operator; the first-order estimate below was 0.79× / 0.72×. The measured error is 3.1e-3× of the tolerance.

| seed | KDSL (ms) | eager | compile | ratio | conv / moments / 3 small / pool1 / pool2 |
|---|---|---|---|---|---|
| 20261026 | **3.334** | 36.53 | 21.90 | 6.57× | 1.693 / 0.714 / 0.12 / 0.796 / 0.099 |
| 20261027 | **3.327** | 36.46 | 21.78 | 6.55× | 1.692 / 0.715 / 0.12 / 0.796 / 0.099 |

## Pipeline

The source algorithm is the shifted-data moments of the L1 BatchNorm study (#306). The shift `k_c` is channel `c`'s first `z = y + conv_bias[c]`.

| Stage | Source | Registered schedule |
|---|---|---|
| conv | as #50, at this shape | `contraction.ordered_fp32_conv [8, 32, 16, 512, 64512]` |
| moments | per channel, owners `(b, d, w)`: from +0 over the 63 rows `h`, `d = z − k_c`, carries `+= d`, `+= d·d` | `index.narrow_readonly 32`, `loop.unroll_hint 8`, `loop.map_output_folds_tiled [16, 256, 993]` |
| combine1 | per channel, owners `(b, w)`: the fold over `d` (63) | narrow, unroll 16, tiled `[16, 64, 63]` |
| combine2 | per channel, owners `w`: the fold over `b` (64) | narrow, unroll 16, tiled `[16, 64, 1]` |
| stats | per channel: the fold over `w` (63); `m1 = u1/D`, `var = max(u2/D − m1², +0)`, `mean = k + m1`, `denom = √(var + eps)`, running mean and unbiased running variance; D = 16,003,008 | narrow, unroll 16, `loop.map_output_folds [16, 32]` |
| pool1 | per row and pooled position: `Σ_{2×2×2} ((((y + conv_bias) − mean) / denom) · weight + bias)`, `/ 8` | unroll 8, tiled `[1024, 256, 117]` |
| pool2 | `Σ_{2×2×2} p1 / 8` | unroll 8, tiled `[1024, 256, 14]` |

## Checks (both seeds)

- **Words.** Bitwise against their oracles: every `y` word (the strict conv chain), every partial, the statistics, both new running statistics, `p1` and the output (torch FP32 traces of each source).
- **Callers.** The full caller, the conv alone on 17 rows with every later stage at zero activity, and zero activity.
  For any channel prefix, the caller must publish those channels in every batch before computing training statistics.
  Every pooled row also needs its convolution row and its channel's statistics. The check applies before launch and
  during replay. The sample count and the count minus one must both be exactly representable in FP32.
- **Bound.** Every output is within the bound against the exact BatchNorm followed by the exact averages, computed in FP64:
  - the bound is `|w| E_n(A) + u|w|A + u(|w|A + |b|) + 2γ_7(|w|A + |b|)`, with `A` the window's exact mean |y|;
  - `E_n` is the L1 first-order term with `L' = 253 + 2`, `κ ≤ 1.31` and `|μ|/S ≤ 0.85`;
  - the largest bound is 0.79× / 0.72× the tolerance, and the largest measured error 3.1e-3× of it.
- **Agreement with eager.** 0 pinned-allclose violations; the largest difference is 6.6e-7.

Small modeled callers (three families, CPU torch traces), sanitizers (0 errors) and records are in evidence/.

## Calibration

The survey modelled 3.19 ms (6.8×). The conv is 1.08 ms slower than modelled, and the statistics and pools are 0.9 ms faster.
