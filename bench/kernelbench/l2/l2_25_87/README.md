# KernelBench Level 2 #25 and #87

The original A100 schedules are **below baseline and certified to the evaluator tolerance**.
The comparison uses the faster of pinned eager and warmed fullgraph PyTorch
for each timing scope. Both compiled outputs exceed pinned eager tolerance.
Their times remain in the comparison.

| Problem | Seed | Events ratio | CUDA graph ratio | Max bound / tolerance | Max real error / tolerance |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 25 | 20261026 | 0.471× | 0.449× | 0.2676 | 0.00352 |
| 25 | 20261154 | 0.469× | 0.451× | 0.2688 | 0.00304 |
| 87 | 20261026 | 0.833× | 0.783× | 0.2203 | 0.00430 |
| 87 | 20261154 | 0.814× | 0.771× | 0.2207 | 0.00508 |

The #87 rows use the fused epilogue schedule described below. The earlier
split #87 schedule measured 0.727/0.717× events and 0.708/0.702× graph.
The #25 schedule and the split #87 schedule use the registered strict ordered
Conv2d tile `[32, 64, 40, 16, 64, 2, 1]`. #25 adds convolution bias and retains the first
channel minimum in the ordered fold, then applies the two Tanh operations.
#87 applies convolution bias, subtracts 0.5 and 0.2 in order, and computes
Mish as `x * (e² + 2e) / (e² + 2e + 2)` with `e = exp(x)`. The source
guards the large positive tail at 20. The original-shape certificate checks
every Mish input lies within the proved finite interval and that every
denominator is positive.

## Preferred GH200 TF32 route for #25

Use the direct OC=64 channel fold with the ping-pong WGMMA convolution on the
original `128×16×256×256` input. Two sealed gathers round the caller's input
and weights and append 16 positive-zero channels. The checked pipeline derives
the guard-free contraction's input-range premise from those gathers and the
two resident caller scans. Each tile computes its ordered channel minimum from
the accumulator registers. The registered two-Tanh tail consumes the minima.

| Seed | KCert event ms | Faster Torch event ms | KCert graph ms | Faster Torch graph ms | Event / graph |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 20261026 | 2.506432 | 2.856368 | 2.501840 | 2.767952 | 1.139615× / 1.106367× |
| 20261154 | 2.505808 | 2.849920 | 2.492688 | 2.763680 | 1.137326× / 1.108715× |

The selected route reaches **1.106367×** at its slowest comparison across
both seeds and timing scopes. Both comparisons use the faster matched Torch
baseline with TF32 enabled for cuDNN and matmul. Warmed compiled Torch is the
faster baseline in all four comparisons. Both Torch graphs and the KCert
output satisfy the pinned eager tolerance over all 8,258,048 output words
per seed. The checked run compares every minimum and every activation word
with the materialized control and independent trace, and verifies the
convolution envelope, input packing, inactive words and red zones.

Activate the Vista GH200 toolchain, set `KCERT_SOURCE_CORE` to the sealed
native compiler, and set `level2` to the pinned KernelBench Level 2 path.

~~~bash
for seed in 20261026 20261154; do
  KCERT_PROFILE=h100@v0 KCERT_WGMMA_CONV_PREMISED=0 KCERT_WGMMA_CONV_PINGPONG=1 \
    python3 -IB bench/problems/kernelbench_l2_25_87/experiment.py --problem 25 \
    --wgmma-conv 132 --direct-fold --full-checks --graph-timing --torch-tf32 \
    --upstream "$level2" --output "$out/25" --seed "$seed" --label "direct25-$seed"
done
~~~

The receipt's revision identifies KernelBench `423217d9fda91e0c2d67e4a43bf62f96f6d104f1`.
Vista job `1172901` used KCert source revision `a64e2159e3f5a4484ca86a574bd6dcc5202cf597`
in an isolated source overlay and a native ARM compiler built on the compute
node. The evidence manifest records both revisions, source hashes matched
between Vista and the KCert checkout, the compiler hash, and both original
result hashes. GH200 selection and receipts

The second GH200 repeated both seeds using the same compiler, input words,
TF32 flags and cubin bytes. KCert graph medians were 2.548272 and 2.543616 ms.
The corresponding compiled Torch medians were 2.768496 and 2.765312 ms.
The minimum repeated speedup was 1.086421× across both timing scopes and
seeds. Each of the four grouped graph rounds also retained a speedup.
Second-node receipts and grouped sample spread.

## Fused #87 epilogue

`--fused` builds one stage. The stage is
`contraction.ordered_fp32_conv_epilogue [64,64,40,16,64,2,1]`, using the
registered #71 tile. Its source adds the channel bias to the ordered dot
accumulator, then evaluates the split activation stage's operations in the
same order. Those operations are two subtractions, the guard at 20, the
declared `fp32-exp-approx/v1`, and the rational Mish. One guarded word is then
published. The words equal the split pipeline's words, so `l287_shift_error`
and `l287_rational_error` apply unchanged. The certificate reproduces the
split runs' bound and error ratios exactly.
[Workload](workload.py) · [Pass and proof](../../../../src/forms/ordered_conv_epilogue/README.md)

| Seed | KDSL events ms | Compile events ms | KDSL graph ms | Compile graph ms | Events / graph |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 20261026 | 7.487 | 6.240 | 7.442 | 5.826 | 0.833× / 0.783× |
| 20261154 | 7.507 | 6.108 | 7.572 | 5.839 | 0.814× / 0.771× |

Compile is the faster baseline in every scope; eager takes 21.5–21.7 ms. Each
run matches all 528,515,072 outputs bitwise against the independent ordered
chain and tail trace. All outputs pass pinned eager `allclose(1e-4, 1e-4)`,
with a maximum absolute difference of 7.2e-7. The runs also check partial and
zero activity, poisoned graph replay, post-timing output, inputs, parameters
and guards. The second seed ran with host load averages up to 29.6. The fused
kernel uses 77 registers and no stack. On the old tile it used 127 registers
and took 9.40 ms. Original records

The fusion does not reach parity. A development screen at the same tile gives:

- Split convolution alone: 5.07 ms.
- Split pipeline: 7.70 ms on graphs.
- Fused kernel: 7.25 ms on graphs.

The tail therefore still costs about 2.2 ms inside the fused kernel, compared
with 2.66 ms as a separate bandwidth-bound stage. The tail is limited by
instruction issue, not by memory. Each output's fast path is about 55 SASS
instructions: 13 FFMA, 7 FADD, MUFU.RCP, FCHK and the guarded store. For
528,515,072 outputs that is at least 1.5 ms at A100 peak issue, even
without the convolution. Parity on graphs needs at most 6.1 ms in total,
which leaves 1.0 ms for the tail beside the 5.07 ms convolution. Keeping the
certified words fixes the IEEE division and the declared exponential graph.
Other registered tiles spill or are slower (from 10.1 to 88 ms).
Screens

The fused schedule passes 12 modeled and 12 native cases, and the same 12
native cases under memcheck, racecheck and synccheck. The checker accepts three
callers and refuses four illegal callers.

## Schedule screens

The single-component guarded TF32 #25 trial reached 4.51 ms on graphs and
exceeded eager tolerance at 1,298 of 8,258,048 positions. Correcting one
operand still left misses in the independent precision probe. A paired-image
three-component trial matched eager tolerance at 13.33 ms on graphs. Selective
strict recomputation of channels within a conservative TF32 interval matched
eager at 12.12 ms, with about 7.6 ms spent in the refinement stage. The
registered strict schedule provides exact ordered contraction words and
the narrower proof bound.

For #87, the single-component trial exceeded eager tolerance, and the
paired-image three-component trial passed at 8.37 ms on graphs. The selected
strict convolution and rational Mish trial passed at 8.27 ms. The final
runs repeat that schedule with matched two-round timing and full checks.

## Validation

The original runs compare every one of the 528,515,072 convolution words per
seed against the independent ordered FP32 chain. The independent tail trace
checks every channel minimum and output word. [ChainPolicy.v](../../../../src/policies/kernelbench_l2_25_87/ChainPolicy.v)
transports the strict contraction bound through the ordered channel minimum,
two Tanh operations, and the rational Mish composition. The original
matrices include full, partial, zero, poisoned graph replay, and post-timing
checks. Inputs, parameters, guards, and inactive allocations are checked.

Each workload passes 12 modeled and 12 native cases, and the same 12 native
cases under memcheck, racecheck, and synccheck. The original-capacity checker
accepts three callers and refuses five illegal callers.

Evidence manifest

## Three-component convolution follow-up

#25 and #87 now reach parity in both resident scopes on both independent seeds with
an explicit `contraction.split_tf32_conv` request. The source remains its TF32
RNA chain; the three-product native kernel has its own correction-inclusive
source budget and an independently checked raw-convolution bound. The unchanged
exact tail composes with that bound. See the shared result and evidence
for timings, complete checks, commands and the explicit device-premise limitation
from #588. The hash-matched measured high and residual operands contain no
subnormals; the host guard rejects subnormal MMA operands before launch.
