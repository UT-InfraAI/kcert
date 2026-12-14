# KernelBench L2 #24: Conv3d → min over depth → softmax over channels

Part of [#481](https://github.com/ut-infraai/kcert/issues/481) (tracker [#479](https://github.com/ut-infraai/kcert/issues/479)). Method, checks and calibration are in the [shared README](../common/README.md).

**Pinned problem.** `24_Conv3d_Min_Softmax.py` at KernelBench `423217d9`, SHA-256 `1aad5ff8…a19a`.
- `Conv3d(3, 24, 3)` (with bias) on `torch.rand` `[128, 3, 24, 32, 32]` gives `[128, 24, 22, 30, 30]`.
- Then `torch.min(dim=2)` and `softmax(dim=1)`. The output is `[128, 24, 30, 30]`.

**Pinned reference.** The eager and compiled convs run TF32.

**Status: win.** 1.90× / 1.84× over the faster baseline (compile). The conv and the minimum are exact against their sources. The softmax is within its bound against the exact softmax, at most 0.0035× the tolerance.
**Certification: not certified.** That softmax bound is a written first-order bound evaluated on the pinned data; it is
not a Rocq theorem, so this win carries neither "certified" label. The softmax lemmas of #493 could now certify it;
that composition has not been done.

| seed | KDSL (ms) | eager | compile | ratio | conv / min / softmax |
|---|---|---|---|---|---|
| 20261026 | **0.977** | 2.003 | 1.857 | 1.90× | 0.779 / 0.186 / 0.045 |
| 20261027 | **0.976** | 1.990 | 1.797 | 1.84× | 0.780 / 0.184 / 0.044 |

## Pipeline

| Stage | Source | Registered schedule |
|---|---|---|
| conv | strict FP32 direct conv without bias | `contraction.ordered_fp32_conv [24, 64, 24, 24, 64, 2, 1]` (188 regs; the fastest screened tile) |
| min | per row `b·24+c` and position `(h, w)`: torch.min over the 22 depth planes of `y + conv_bias[c]`, from +inf with the first NaN kept (L1 #60 selection) | `loop.map_output_folds_tiled [3072, 128, 8]` static |
| softmax | per batch and position, over the 24 channels at pitch 900: the ordered NaN-propagating max (L1 #365), `Σ` from +0 of `exp(m − max)`, then `exp(m_c − max) / Σ` stored at every channel (24 stores per owner) | `loop.map_output_folds_tiled [128, 128, 8]` static |

The exponential is `math.exp {kcert.arithmetic = "fp32-exp-approx/v1"}` (#343).

## Checks (both seeds)

- **Words.** Bitwise against their oracles:
  - every `y` word against the strict conv chain;
  - every `m` word against the min selection;
  - every output against the softmax source, with the exponential graph traced on the device and checked against `fp32_approx_fixtures.exp_trace` on its 8052 fixture cases.
- **Callers.** The full caller, a consistent prefix (25 rows of the conv and the minimum, one batch of the softmax), and zero activity.
- **Bound.** Every output satisfies `|Y − y| ≤ 4e-6 y + 3e-8` against the FP64 softmax of the minimum's words; the bound is at most 0.0035× the tolerance.
- **Agreement with the TF32 eager output.** 0 pinned-allclose violations; the largest difference is 3.2e-5.
  - That difference is the TF32 rounding of eager's conv, and the agreement is measured. The survey's probe (fp32-vs-pinned-probe.json) found at most 0.26× the tolerance at seed 42.

Small modeled callers (uniform, wide weights with exponent arguments below −87, NaN/±inf), sanitizers (0 errors), screens and records are in evidence/.

## Calibration

The survey modelled 1.01 ms (1.71×); measured 0.98 ms.
