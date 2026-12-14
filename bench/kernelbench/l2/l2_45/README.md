# KernelBench L2 #45: Gemm Sigmoid LogSumExp

Part of [#489](https://github.com/ut-infraai/kcert/issues/489) (Level 2 tracker [#479](https://github.com/ut-infraai/kcert/issues/479)).
The lemmas, the end-to-end bound and the result table are in kernelbench_l2_softmax.

**Status:**
- **Parity** (0.972–0.986× the faster baseline, `torch.compile`; within 3%).
- **Certified to a proved bound (20× the tolerance).** The proved end-to-end bound `l2_45_original` is 20.1–20.2× the tolerance. The measured error against the FP64 Model is 1.3e-3–1.5e-3× the tolerance.

**Model.** The pinned model `45_Gemm_Sigmoid_LogSumExp.py` (SHA-256 `c206fcec5ac6b625…`) computes `logsumexp(linear2(sigmoid(linear1(x))), dim=1)`:
- `x` is `[16384, 2048]` FP32 from `torch.rand`;
- `linear1` maps 2048 → 4096 and `linear2` maps 4096 → 1024.

**Ceiling.** The two FP32 GEMMs dominate. The survey's cuBLAS reference for the two contractions alone is 22.93 ms, which is 96% of compile's time.

## Pipeline

One exact `SourcePipeline` of 7 registered stages, built by `kernelbench_l2_gemm.problems.p45`:

| Stage | Plan | Computation |
|---|---|---|
| `gemm` | `contraction.ordered_fp32_tiles [128,128,16,32,64,4,2]` | GEMM1 `[16384, 4096]` |
| `sigmoid` | `loop.parallelize`, `loop.vectorize [4]` | `hidden = sigmoid(gemm + b1)`: the shared stable sigmoid of #485, with the declared `fp32-exp-approx/v1` |
| `gemm2` | `contraction.ordered_fp32_tiles [128,128,16,32,64,4,2]` | GEMM2 `[16384, 1024]` over `hidden` |
| `rowmax_partial`, `rowmax_final` | `loop.map_output_folds` | row maximum of `gemm2 + b2` |
| `rowsum_partial`, `rowsum_final` | `loop.map_output_folds` | row sum of `exp(v - max)`, then `log(sum) + max`, with the declared `fp32-log-approx/v1` |

The stage fixtures are in [stages](stages); run records and the small checks are in evidence.

## Qualified original TF32 comparison

The archived Torch compiled route materializes the first unbiased product,
applies its bias and Sigmoid in a vectorized pointwise kernel, then runs
the second ADDMM and a persistent logsumexp kernel. The guard-free
comparison uses the checked KCert fused first product and Sigmoid, then
the checked second product and stable row reduction.

On each fixed original seed, the comparison verifies the full generated
hidden tensor bit for bit against a separately checked materialized RNE
product with its original Sigmoid stage. It then checks the second
contraction's actual hidden and weight bounds. Both checks are outside the
timed resident sequence and the single complete CUDA graph. Input
fingerprints, hidden words and guard bytes are checked again after timing.
This runner is specific to immutable benchmark inputs. The ordinary
checked entry retains its per-dispatch validation.

Both original seeds passed the tight and loose tiers with zero violations.
The literal Torch TF32 tier passed for seed `20261026`. For `20261154`,
the maximum absolute error against the same-input FP32 eager reference
was `1.2398e-5` for KCert and `1.1921e-5` for Torch TF32, with zero loose
violations on either side.

| Seed | KCert events (ms) | Fastest Torch events (ms) | KCert graph (ms) | Fastest Torch graph (ms) |
| --- | ---: | ---: | ---: | ---: |
| `20261026` | 1.260192 | 1.307568 | 1.247136 | 1.201136 |
| `20261154` | 1.264896 | 1.311760 | 1.250128 | 1.201104 |

The lowest matched ratios were **1.037050×** for events and
**0.960785×** for graph replay. The result meets practical parity
(`1/1.05` in all four cells). The graph times exceed Torch's on both
seeds. The GH200 receipt
records the launch digests, exact thresholds, source and guard checks.

```sh
python3 -B -m bench.problems.kernelbench_l2_45.experiment_fixed \
  --upstream "$UPSTREAM" --output "$OUT/fixed"
```

`--build-only` replays and lowers the proposed schedules without a GPU.
