# KernelBench L2 #65: Conv2d, AvgPool2d, sigmoid, sum

This package tracks [#485](https://github.com/ut-infraai/kcert/issues/485) (class A1) in the [KernelBench Level 2 campaign](https://github.com/ut-infraai/kcert/issues/479). The approximate stage is the sigmoid: the declared exponential after an exact convolution and average pool, then piecewise-linear sums.

- Pinned model ([`65_Conv2d_AvgPool_Sigmoid_Sum.py`](https://github.com/ScalingIntelligence/KernelBench/blob/423217d9fda91e0c2d67e4a43bf62f96f6d104f1/KernelBench/level2/65_Conv2d_AvgPool_Sigmoid_Sum.py)): `sum_{c,h,w} sigmoid(avgpool4(conv(x)))`.
- `nn.Conv2d(8, 64, 3)` on `torch.rand` `[128, 8, 384, 384]`. The output is `[128]`.
- The eager convolution is FP32 (small input-channel count), so an exact FP32 convolution matches its precision.

**Status: win, certified to the evaluator's tolerance** (bound 0.28× the tolerance).

| Seed | KDSL | Eager | `torch.compile` | KDSL / faster | allclose vs eager | Proved bound / tolerance | Measured error / tolerance (vs exact) |
|---|---:|---:|---:|---:|---|---:|---:|
| 20261026 | 16.006 | 36.388 | 16.885 | 1.055 | 0 violations (max diff 0.125 on outputs ≈ 3e5) | 0.277 | 0.0045 |
| 20261154 | 16.131 | 36.518 | 16.942 | 1.050 | 0 violations (max diff 0.125) | 0.277 | 0.0037 |

These are device-event medians in ms, from 2 rounds × 20 interleaved repetitions in one fresh process per seed. Compile is the faster baseline, and it passes `allclose` against eager. Stage medians: conv 12.4–12.5, pool + sigmoid 3.34, the three sums 0.38 in total.

## Source pipeline

[workload.py](workload.py) builds one exact `SourcePipeline` of five registered stages (generators of [kernelbench_l2_common](../common/README.md)):

| Stage | Source | Schedule |
|---|---|---|
| conv | strict FP32 direct Conv2d without bias | `contraction.ordered_fp32_conv`, tile `[64, 64, 4, 32, 64, 2, 1]` (from a screen) |
| pool | 4×4 window sum from +0 of `y + b0`, `/ 16`, then the stable sigmoid | `loop.unroll_hint 16`, `loop.map_output_folds_tiled` |
| channels | per image and position, the sum from +0 over 64 channels | `loop.map_output_folds_tiled` |
| rows | per image and pooled column, the sum from +0 over 95 rows | `loop.map_output_folds_tiled` |
| total | per image, the sum from +0 over 95 columns | `loop.map_output_folds` |

- **The stable sigmoid** is new in `kernelbench_l2_common/sources.py` (`('sigmoid', (zero, one, minus_one))`, additive). It computes `t = x < 0 ? x : x · −1`, then `e = exp(t)` with the declared `fp32-exp-approx/v1`, then `(x < 0 ? e : 1) / (1 + e)`. The exponential's argument is never positive, so `e ∈ [0, 1]` and no overflow branch exists.
- **The final sum** is split into rows and columns because a single 9025-term fold per image took 10.5 ms.
- **Shared changes.** None: no compiler, pass or printer file changed.

## Numerical policy and certificate

[ChainPolicy.v](../../../../src/policies/kernelbench_l2_65/ChainPolicy.v):
- `l2_sigmoid_word_error`: the sigmoid word is within `2.3e-6` (`l2_sigmoid_own`) of the real sigmoid of its input word, for every finite input word. The proof uses:
  - `policy_exp_nonpositive`, the declared exponential's `2^-20` relative bound at a nonpositive argument;
  - one rounding per strict addition and division;
  - the exactness of `x · −1` (`l2_negate_exact`).
- `l2_sigmoid_transport`: `policy_sigmoid_lipschitz` (1/4) with `policy_activation_transport` carries an input envelope `e` to `e/4 + 2.3e-6`.
- `l2_conv65_chain_error` composes:
  - `policy_fma_chain_error` (conv, 72 terms);
  - `policy_transport_add_word` (bias);
  - `l2_window_mean`, which is `policy_transport_sum` then `policy_transport_divide` (the window mean);
  - the sigmoid transport;
  - `policy_transport_sum` for each of the three sums.

  Any common envelopes per window, position, column and image compose.

experiment.py evaluates the bound per image in FP64 from the computed words. It takes the maxima, uses the exact chain from the FP64 convolution and FP64 sigmoid, and checks every output against its bound.
- The bound is 0.28× the tolerance, so the output is **certified to the evaluator's tolerance** against the exact real chain.
- The measured error is 0.004× the tolerance.

## Checks

- **Original shape.** One fresh process per seed, via `kernelbench_l2_common/experiment.py`:
  - intake, schedules, fresh replay and receipt-bound cubins;
  - at full, one-image and zero activity, and after timing: `y` (L1 strict chain oracle), `s`, `q`, `h` and `out` (torch FP32 traces in source order) bitwise. The traces use the device trace of the declared exponential, itself checked first on 8052 fixture cases against `test/compiler/fp32_approx_fixtures.exp_trace`;
  - inactive words, inputs, parameters and guards unchanged;
  - the pinned allclose against eager.

  Evidence: `evidence/original-seed{20261026,20261154}.json.gz`.
- **Small modeled checks** (run.py): uniform, wide (`40 × N(0,1)` inputs, which exercises both sigmoid branches and large exponents) and special (NaN, inf, −0) families at full, one-image and zero activity. In each, the candidate equals the ordered original sources and the integer-rational conv oracle followed by the CPU traces. The record replays in a fresh process. Evidence: evidence/small-checks.json.
- **Sanitizers.** compute-sanitizer memcheck, racecheck and synccheck on the 2-image pipeline at full, one-image and zero activity report 0 errors (evidence/sanitizer.txt).

## GH200 ordered pool and channel sum

fused_pool.py keeps the archived exact
`64:128:4:32:64:2:1` convolution and computes each ordered 4×4 average
and sigmoid inside the channel fold. The final ordered column sum uses
one block per image. The complete input shape is `[128,8,384,384]`.
The cropped offsets, divisor and ordered word identity are proved in
[StencilPoolingFusion.v](../../../../src/analyses/samefusion/StencilPoolingFusion.v).
The candidate and control each replay as exact source pipelines. The
candidate checks the actual paired sources and both downstream reductions
at construction, then checks the bound caller when validating its launch.
These checks run outside the timed and captured launches.

The runtime proof components cover compact FP32 cells, ordered carry
transport from a materialized word to an inline computation, and the
output byte frame after the final stores. The checked source templates
recognize the single-carry reducer and the exact FP32 average and sigmoid
finish. The tap templates recognize the serial tap body and the unrolled
sixteen-tap body with their width, stride and offset constants. At the
original 382×382 boundary, the typed bodies evaluate to the same addresses,
bias additions and sixteen ordered FP32 carry updates. The row templates
connect the compact producer and consumer addresses to the original image,
channel and position. The bound activity check uses ordinary pipeline
bindings and accepts `rows = 64 * images`, with matching reduction counts
between zero and 128. The positive, partial, empty and short-row cases are
checked. The sealed `pipeline-ordered-pool-check` entry binds the three
original-shape source bodies to the caller's input, bias, pool and result
views. The checked theorem relates every fused source outcome to a complete
materialized pair outside the dead pool allocation. The entry refuses
short rows, aliased output, incompatible compact strides and later uses
of the pool allocation. The checked region starts after the convolution prefix and ends before
the final image reduction.
[Source and caller refinement](../../../../src/framework/OrderedPoolPipelineFusion65.v).

| Original seed | Fused event ms | Separate event ms | Torch compile event ms | Fused graph ms | Separate graph ms | Torch compile graph ms |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 20261026 | 7.806256 | 7.849168 | 7.933872 | 7.792448 | 7.840304 | 7.839776 |
| 20261154 | 7.767584 | 7.844480 | 7.966048 | 7.754784 | 7.834352 | 7.794864 |

The two tuned candidate runs are **1.005168×** or better across both seeds
and both timing scopes. Each compares to the faster warmed Torch baseline
in the same process with both TF32 flags enabled. Both Torch graph outputs
agreed with eager within the tight tolerance on all 128 words. The candidate
passed bitwise checks of the exact source oracle, unchanged inputs and guards,
partial and zero activity, and fresh graph replay. All 73,932,800 pooled
intermediate words remained untouched. The proved bound was within 0.278× of
the tolerance. Runner, compiler and native receipts.

On the second GH200, the original four cubin receipts, seeds and precision
flags reproduced the aggregate event and graph win. The minimum matched
Torch speedup was 1.002146× across both seeds and scopes. The fused graph
medians were 7.829680 and 7.851312 ms, compared with 7.866096 and 7.865632 ms
for the same-map separate pipeline. The separate pipeline was faster in
round one of seed 20261154 in both event and graph scopes. Each grouped
fused median was faster than its own matched Torch baseline. The smallest
grouped graph advantage was 7.232 µs.
Second-node receipts and grouped timings.

```bash
export KCERT_PROFILE=h100@v0
for seed in 20261026 20261154; do
  python3 -IB bench/problems/kernelbench_l2_65/experiment_fused_pool.py \
    --total-static --full-checks --graph-timing --torch-tf32 \
    --upstream "$level2" --output "$out" --seed "$seed" --label "fused-$seed"
  python3 -IB bench/problems/kernelbench_l2_65/experiment_fused_pool.py \
    --separate --total-static --full-checks --graph-timing --torch-tf32 \
    --upstream "$level2" --output "$out" --seed "$seed" --label "separate-$seed"
done
```
