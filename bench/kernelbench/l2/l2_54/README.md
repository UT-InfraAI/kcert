# KernelBench Level 2 #54

**Win, certified to the proved bound.** The original workload applies Conv2d,
a learned channel multiplier, LeakyReLU with slope 0.01, and exact-erf GELU.

| Seed | Events speedup | CUDA graph speedup | Max real error / bound | Max bound / evaluator tol | Max real error / evaluator tol |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 20261026 | 1.361× | 1.329× | 0.0592 | 224.7 | 5.264 |
| 20261154 | 1.357× | 1.325× | 0.0566 | 223.6 | 5.112 |

Each speedup compares with the faster of pinned eager and warmed fullgraph
PyTorch on the A100. All 264,257,536 output words per seed meet the pinned eager
tolerance. The real-reference columns compare against the FP64 approximation of
the exact real model. The tensor-core budget and the propagated end-to-end
bound allow a larger difference from that reference.

## Schedule and checks

The registered guarded NCHW TF32 pass uses grid 216. The vector-four
activation stage applies the convolution bias, learned multiplier, leaky
branch and GELU in source order. The C trace independently reconstructs each
activation word with FP32 rounding and the declared erf approximation.

The original runner checks a rounded-product envelope for every convolution
word and independently checks 96 exact integer TF32 budgets per seed.
[ChainPolicy.v](../../../../src/policies/kernelbench_l2_54/ChainPolicy.v) composes the contraction budget with the
ordered bias addition, multiplier, slope-literal rounding, and GELU transport.
The numerical certificate evaluates that bound on every original output.
The full, partial, zero, graph replay, and post-timing runs check inactive
words, inputs and guards.

The compact suites check four input families, including nonfinite values and
subnormals. Twelve modeled callers and twelve native callers cover full,
partial, and zero activity. The native matrix also runs under memcheck,
racecheck, and synccheck. The original-capacity checks accept three callers
and refuse five illegal calls.

Evidence manifest

## Hopper OC64 convolution publication

[The recorded candidate source](https://github.com/ut-infraai/kcert/blob/12876718168770397ce91a789f8be855b4d10b62/bench/problems/kernelbench_l2_54/fused_wgmma.py) supplies the original bias, multiplier,
LeakyReLU and software GELU as the epilogue of the OC64 WGMMA Conv2d.
The rounded NHWC and KRSC prefix is shared with the materialized control.
The source pipeline uses `tf32-wgmma-conv-epilogue-output-budget/v1` for
the epilogue of the published convolution words. The launch writes the
NCHW result directly and drops the `y` intermediate.

Reproduce on KCert revision `12876718168770397ce91a789f8be855b4d10b62` using
`--fused-wgmma --wgmma-conv 132 --full-checks --graph-timing` with
`KCERT_PROFILE=h100@v0` and `KCERT_WGMMA_CONV_PINGPONG=1`. The full check
verifies the materialized control's all-word convolution envelope, computes
the independent FP32 activation trace, and checks both candidates against
it. The partial activity uses one image and one channel row. Archive-mode
baselines use cuDNN TF32 with matmul TF32 disabled. `--torch-tf32` records
both flags enabled.

Two original seeds passed full, partial, empty, graph and post-timing checks
in both flag modes. Each fused run matched all 264,257,536 independently
traced output words and the paired materialized result. Both Torch graph
outputs passed the tight eager comparison. The fused route took
3.105–3.109 ms per CUDA graph replay, and the matched materialized control
took 2.607–2.611 ms. The fastest matched Torch graph was 2.454–2.458 ms.
The fused convolution's GELU publication took about 2.50 ms, compared with
about 1.41 ms for the materialized convolution and 0.61 ms for its activation.
The archived materialized route remains preferred.
Eight raw receipts and build identities.

## Reproduce

Use the pinned A100 compiler and PyTorch toolchain. Set `KCERT_SOURCE_CORE` and
`CUDA_VISIBLE_DEVICES=1` and fetch the original model with
[upstream.py](../common/upstream.py).

```sh
package=bench/problems/kernelbench_l2_54
for seed in 20261026 20261154; do
  python -I -B "$package/experiment.py" --upstream UPSTREAM --output OUT/original \
    --seed "$seed" --label "original-54-$seed" --graph-timing
done
for mode in callers modeled native; do
  python -I -B "$package/small.py" --mode "$mode" --output "OUT/$mode"
done
for tool in memcheck racecheck synccheck; do
  compute-sanitizer --tool "$tool" --launch-timeout 1800 --target-processes application-only --error-exitcode 86 \
    python -I -B "$package/small.py" --mode native \
    --reuse-native OUT/native/construction/native/pipeline.json --output "OUT/$tool"
done
```

A matched hardware-erf experiment exercised the same OC64 store hook. It passed the full numerical checks and ran slower than the materialized control on both original seeds. Hardware-erf trial and reproduction

The central-interval standalone hardware erf and the independent scalar
software control were also measured on both original seeds. The four-wide
software activation remains the fastest tested option for that producer.
Central-interval experiment and GPU receipts
