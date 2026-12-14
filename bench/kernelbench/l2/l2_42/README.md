# KernelBench L2 #42: ConvTranspose2d, GlobalAvgPool, BiasAdd, LogSumExp, Sum, Multiply

Part of [#498](https://github.com/ut-infraai/kcert/issues/498) (Level 2 tracker [#479](https://github.com/ut-infraai/kcert/issues/479)).
The channel-logsumexp stage, the proved bounds and the batch's results are in
[kernelbench_l2_lse_conv](../l2_lse_conv/README.md).

**Status: win (14.4× the faster baseline, `torch.compile`), certified to the evaluator's tolerance, through a proved
real-number identity.** The pipeline does not evaluate the transposed convolution: it computes its global mean by
the identity `l2l42_mean_identity`. The proved bound `l2l42_chain_error` is at most 0.74× the tolerance; the measured
error against the FP64 Model (the direct FP64 transposed convolution) is 0.0011× the tolerance.

**Model.** The pinned `42_ConvTranspose2d_GlobalAvgPool_BiasAdd_LogSumExp_Sum_Multiply.py` (SHA-256
`0eeb1e46e5bacfed…`) computes `10 * sum(logsumexp(mean_{h,w}(ConvTranspose2d(64, 128, 3)(x)) + bias, dim=1))` on
`torch.rand` `[16, 64, 512, 512]`; the transposed output is `[16, 128, 514, 514]` (618 GFLOP). The output is `[16, 1]`.
The eager convolution is TF32.

| Seed | KDSL | eager | compile | KDSL / faster | allclose vs eager | Proved bound / tolerance | Measured error / tolerance |
|---|---:|---:|---:|---:|---|---:|---:|
| 20261026 | 0.736 | 14.695 | 10.562 | 14.35 | 0 violations (max diff 2.3e-5) | 0.742 | 9.6e-4 |
| 20261154 | 0.736 | 14.745 | 10.618 | 14.42 | 0 violations (max diff 2.3e-5) | 0.741 | 1.1e-3 |

Device-event medians in ms, 2 rounds × 20 interleaved samples, one fresh process per seed. Stage medians: partial
0.67 (one read of the 1 GiB input), total 0.04, taps 0.03, mean 0.03, lse 0.03.

## The identity

The transposed convolution has stride 1 and no padding, so each input word reaches each of the 9 taps exactly once
inside the 514 × 514 output. In the reals, the global mean of output channel `oc` is

`conv_bias[oc] + (1/514²) Σ_ic (Σ_taps W[ic, oc, tap]) · (Σ_{h,w} x[b, ic, h, w])`.

[ChainPolicy.v](../../../../src/policies/kernelbench_l2_lse_conv/ChainPolicy.v) proves it for any channel count, plane size `n` and kernel
size `k` (`l2l42_mean_identity`, from `l2l42_tap_sum`: the sum over the `n + k - 1` outputs of one tap's shifted
input is the input's sum), and `l2l42_exact_model` restates the chain's exact value in the Model's terms. The
certificate also evaluates the Model directly (FP64 `conv_transpose2d` of the caller words, then the mean): it is
within 7e-15 of the identity form on both seeds.

## Pipeline

One exact `SourcePipeline` of five registered stages ([workload.py](workload.py)):

| Stage | Computation | Schedule |
|---|---|---|
| `partial` | per plane `(b, ic)` and column `w`: the FP32 sum from +0 over the 512 rows | `loop.unroll_hint 8`, `loop.map_output_folds [1024, 512]` |
| `total` | per plane: the sum from +0 of its 512 partials | `loop.unroll_hint 16`, `loop.map_output_folds [1024, 32]` |
| `taps` | per `(ic, oc)`: the sum from +0 of the 9 weight words | `loop.map_output_folds [8192, 32]` |
| `mean` | per `(b, oc)`: the sum from +0 over `ic` of `S · W` (`mulf`, `addf`), `/ 264196`, `+ conv_bias`, `+ bias` | `loop.map_output_folds [16, 128]` |
| `lse` | per batch: the channel logsumexp of the 128 words (`reductions.channel_lse`), `* 10` | `loop.map_output_folds_tiled [16, 32, 1]` static |

## Checks

- **Original shape** (experiment.py): construction, fresh replay and receipt-bound build; on GPU 1
  at full, partial (one batch) and zero activity, every word of every stage bitwise equal to the torch FP32 trace
  (workload.trace), inactive words, inputs, parameters and guards unchanged, the pinned `allclose` against eager; the
  certificate; the same checks after timing.
- **Small modeled checks** (run.py): admission at the original shape; at `[2, 3, 4, 4]` with 4 output
  channels, three value families, the candidate pipeline equals the ordered sources and the trace; fresh replay.
- **CPU identity check** (`test/local/test_l2_lse_conv_packages.py`): the identity on three small FP64 geometries.
- **Sanitizers**: 0 errors and 0 hazards (`evidence/sanitizer.json`).

Evidence: evidence/.
