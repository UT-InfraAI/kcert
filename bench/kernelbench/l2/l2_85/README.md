# KernelBench L2 #85: Conv2d → GroupNorm → ×scale → MaxPool2d(4) → clamp(0, 1)

Part of [#481](https://github.com/ut-infraai/kcert/issues/481) (tracker [#479](https://github.com/ut-infraai/kcert/issues/479)). Method, checks and calibration are in the [shared README](../common/README.md).

**Pinned problem.** `85_Conv2d_GroupNorm_Scale_MaxPool_Clamp.py` at KernelBench `423217d9`, SHA-256 `ba63b5b1…fff3`.
- `Conv2d(8, 64, 3)` (with bias) on `torch.rand` `[128, 8, 128, 128]` gives `[128, 64, 126, 126]`.
- Then `GroupNorm(16, 64)`, `× scale[64,1,1]`, `MaxPool2d(4)` and `clamp(0, 1)`. The output is `[128, 64, 31, 31]`.

**Pinned reference.** Eager runs an FP32 conv. Compile picks a TF32 conv, and its own output fails the pinned allclose against eager. It still counts as the baseline (#479).

**Status: win.** 1.20× / 1.21× over the faster baseline (compile). Every stage is exact against its source. The output is within the first-order GroupNorm bound, at most 0.20× the tolerance.
**Certification: not certified.** That bound is the written L1 first-order GroupNorm bound evaluated on the pinned
data; it is not a Rocq theorem, so this win carries neither "certified" label. The normalization lemmas of #490
(which certified #23 and #72 in #492) could now certify it; that composition has not been done.

| seed | KDSL (ms) | eager | compile | ratio | conv / shift / moments / 2 small / pool |
|---|---|---|---|---|---|
| 20261026 | **2.357** | 5.634 | 2.827 | 1.20× | 1.526 / 0.096 / 0.350 / 0.057 / 0.388 |
| 20261027 | **2.348** | 5.645 | 2.838 | 1.21× | 1.518 / 0.096 / 0.352 / 0.058 / 0.388 |

## Pipeline

| Stage | Source | Registered schedule |
|---|---|---|
| conv | strict FP32 direct conv without bias | `contraction.ordered_fp32_conv [64, 64, 2, 16, 64, 2, 1]` (100 regs; the fastest screened tile) |
| shift | per slice `(b, group)`: the mean (from +0, `/ 504`) of `z = y + conv_bias[c]` over the middle row `h = 63` of its 4 channels | narrow, unroll 8, `loop.map_output_folds [2048, 32]` |
| moments | per slice, owners `(channel, w)`: from +0 over the 126 rows `h`, `d = z − k`, `+= d`, `+= d·d` | narrow, unroll 8, tiled `[2048, 128, 4]` |
| combine | per slice, owners `w`: the fold over the 4 channels | narrow, tiled `[2048, 128, 1]` |
| stats | per slice: the fold over `w` (126); `mean = k + m1`, `denom = √(var + eps)`; D = 63504 | narrow, unroll 16, `loop.map_output_folds [2048, 32]` |
| pool | per row and pooled position: PyTorch's max over 4×4 of `((((y + conv_bias) − mean) / denom) · weight + bias) · scale`, then `clamp(0, 1)` | unroll 16, tiled `[8192, 256, 4]` |

**Why a sampled shift.** With the L1 shift (the slice's first element), `κ` reached 12.3 on these multimodal conv outputs. The first-order bound then exceeded the tolerance (1.85×) on some outputs, although the measured error stayed at 2.5% of it. The middle-row mean gives `κ ≤ 0.013`.

## Checks (both seeds)

- **Words.** Bitwise against their oracles: every `y` word (the strict conv chain), every shift, partial and statistic, and every output (torch FP32 traces).
- **Callers.** The full caller, the conv alone on 65 rows, and zero activity.
- **Bound.** Every output is within the bound computed in FP64:
  - per element, the L1 GroupNorm first-order bound with `L' = 256 + 2` plus the affine and scale roundings;
  - through the max, the largest such bound among the elements that can reach the maximum; the clamp is 1-Lipschitz, and exact beyond the bound;
  - the largest bound is 0.198× the tolerance, and the largest measured error 2.0e-3× of it.
- **Agreement with eager.** 0 pinned-allclose violations; the largest difference is 2.4e-6.

Small modeled callers, sanitizers (0 errors), screens and records are in evidence/.

## Calibration

The survey modelled 2.84 ms (0.985×, parity). The conv matches the model (1.52 ms against 1.59 ms). The statistics and pool take 0.83 ms against 1.25 ms modelled.
