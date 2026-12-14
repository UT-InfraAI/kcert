# Level 2 existing-pass activation convolutions: #4, #35 and #46

One public checked pipeline per Model, using the existing registered passes:
exact NCHW-to-NHWC transpose, exact KRSC weight gather, the premised TF32 row-run
convolution, and an activation or window-pool stage. No compiler pass, emitter
or machine changes are included. This continues [#479](https://github.com/ut-infraai/kcert/issues/479)
after #505.

- #4: Conv2d, Mish, Mish; input `[64,64,256,256]`.
- #35: Conv2d, subtract 0.5, hard-swish, max-pool 2, Mish; input `[128,64,128,128]`.
- #46: Conv2d, subtract 0.5, tanh, subtract 0.2, average-pool 2; input `[128,64,128,128]`.

All convolutions have 128 output channels and an unpadded 3x3 window, with
original weights and biases loaded from the hash-checked Models at KernelBench
revision `423217d9fda91e0c2d67e4a43bf62f96f6d104f1`. The convolution uses
`contraction.tf32_mma` and the existing #470 NHWC row-run selection.
The selected grids are 431 for #4 and 216 for #35/#46. #4 uses
`loop.parallelize` followed by `loop.vectorize [4]` for both Mish operations.
#35/#46 use
`loop.map_output_folds_tiled` with four-lane unrolling: the activation is a pool
prologue, so the pipeline does not materialize a full activated tensor.
#35 retains hard-swish before the max and Mish after it. #46 evaluates each
lane's tanh and both subtractions before the ordered average.

## Original-shape confirmations

| L2 | Seed | KDSL ms | Eager ms | Compile ms | Speedup events / graph | Bound / tolerance | Error / tolerance |
|---|---:|---:|---:|---:|---:|---:|---:|
| 4 | 20261026 | 14.0897 | 15.8761 | 14.3647 | 1.020 / 0.994 | 204.956 | 3.3687 |
| 4 | 20261154 | 14.1660 | 15.9288 | 14.3037 | 1.010 / 0.990 | 209.010 | 3.2414 |
| 35 | 20261026 | 5.0534 | 9.4561 | 6.5229 | 1.291 / 1.268 | 70.042 | 1.9838 |
| 35 | 20261154 | 5.0749 | 9.4592 | 6.5219 | 1.285 / 1.268 | 70.380 | 1.8604 |
| 46 | 20261026 | 4.8927 | 11.1109 | 6.4481 | 1.318 / 1.301 | 78.512 | 3.1550 |
| 46 | 20261154 | 4.8886 | 11.1150 | 6.4819 | 1.326 / 1.305 | 78.222 | 2.9883 |

#4: **parity, certified to a proved bound**; #35: **win, certified to a proved bound**; #46: **win, certified to a proved bound**, with measured errors
reported separately. Worst bound/tolerance ratios are #4: 209.01x, #35: 70.38x, #46: 78.51x; worst
measured real-reference error ratios are #4: 3.3687x, #35: 1.9838x, #46: 3.1550x. Every output is inside
its bound and passes `allclose(atol=1e-4, rtol=1e-4)` against pinned eager.
The eager convolutions also use TF32, so agreement with eager and agreement
with the exact real Model are distinct measurements.

The exact real reference uses the Model's FP32 operand words, including its
FP32 scalar constants: #46's 0.2 operand is word `0x3e4ccccd`. It is evaluated
batchwise in FP64 with conservative reference-evaluation slack.

For #4, the initial scalar confirmation was below baseline. Four-lane
vectorization improved its activation stage; a sweep of four existing
convolution grids selected 431. Further launch/block and bias-index factoring
trials did not improve it. The evidence retains the initial scalar and grid-216
confirmations and all stage-only trials. Flat index narrowing and a manual
32-bit source probe were refused by the existing admission checks; their
refusals are retained. Only the six complete confirmations above determine
the labels.

Each seed runs in a fresh process on A100 80GB PCIe physical GPU 1 under the
shared timing lock. The faster of pinned eager and warmed fullgraph compile
counts in both event and CUDA-graph scopes. Each scope has two rounds of twenty
interleaved samples after five warmups. Checks cover full, 129 convolution
rows and zero activity, every input and guard, all inactive workspace/output
words, graph replay after poisoning every workspace/output, and complete
checks again after timing. The partial transpose covers two complete input
images; the weight gather always writes its complete static output.

Original records and the manifest
retain both seeds, raw samples, source/contract/witness/schedule fixtures,
receipt-bound builds, fresh replays, native inspection and proof-audit records.

## Proofs and independent checks

[ChainPolicy.v](../../../../src/policies/kernelbench_l2_activation_conv/ChainPolicy.v) adds 29 registered declarations with exact reviewed
dependency sets, without adding axioms. Six exact layout results prove the
channel/tap sum exchange, logical NHWC/KRSC words, both copy-source linear
addresses and the flattened input address. `l2ac_conv_entry` supplies the
existing `tg_published_exact` envelope, `tg_exact_factor(K) sum|xw| + 2^-60`.
The three `l2ac*_original` theorems carry it through convolution bias and the
complete activation/pool chains. They reuse the Mish Lipschitz constant 8/5,
hard-swish transport, tanh transport, nonexpansive max and four-term sum/divide
bounds. The explicit existing A100 MMA conformance boundary is unchanged.

certificate.py evaluates the proved expressions at every
original output. The runners check finite/small operands, the 576-term limit, arithmetic
headroom, both Mish input bounds and the tanh magnitude bound, and include
`1e-12 sum|xw|` slack for the FP64 reference convolution and upward evaluation
slack. These bounds are wider than the evaluator tolerance.

experiment.py checks every native contraction word against an
independent FP64 convolution of the rounded TF32 operands and the native MMA
chain envelope. Together with the proved ordered-source FMA envelope, this
implies the declared source-distance budget. It does not compute a serial FMA
word trace at every original-size output. Small native checks do compute that
trace and both exact integer budgets directly. Every transpose/gather word is
checked exactly; every published activation/pool output agrees bitwise with
trace.py on the published convolution words. The trace uses separate
NumPy FP32 arithmetic and independent C exponential/log1p graphs; log1p is also
cross-checked on 4,096 raw words. Stage text to mathematical word-function
correspondence is checked, rather than proved from MLIR text.

All 27 modeled callers and three fresh replays pass. Tiny source fixtures use
batch 2, IC 1, OC 2 and 4x4 inputs, with the untransformed rounded convolution
source in an exact session and an untransformed transpose. Uniform, zero and
NaN/infinity/signed-zero families exercise full, partial and zero activity.
Complete candidate caller bytes equal the original source pipeline, and every
written allocation matches an independent integer convolution/FP32 tail trace.
This tests source words; the tensor-core mapping is checked separately.

Supported native fixtures use batch 2, IC 32, OC 128 and 4x8 inputs, the registered
row-run convolution and transpose tile 32. Uniform, zero and rounding-boundary
families exercise 256, 129 and zero active convolution rows. Every active
convolution word passes both the exact integer native-ideal envelope and the
source-chain distance budget. All layouts, outputs, inputs, inactive words and
guards are checked. All 27 native callers pass in each of plain, memcheck,
racecheck and synccheck modes: 108 checks, zero errors or race warnings.
Sanitizers reuse only this package's own receipt, verified again against fresh
sessions. Nine valid original-capacity callers are accepted and fifteen
inconsistent/out-of-capacity callers are rejected.

Proof compilation, exact assumption audits (3,041 numerical constants;
16,818 strict plus ten division declarations closed; unchanged hardware
boundary), no-admit/layer/extraction checks and all 50 existing local L2 tests pass.
The immutable public compiler has proof-source identity
`b13325507a12274ab379cadbf7bfdc39582ce531c55937b3ec2440beaea14f4e` and binary SHA-256 `dc372b5f604760e56f2cb567c6046bba4720367a3b71c58a2785d55eb804b34f`.

## Reproduce

```sh
PY=/path/to/torch-enabled/python
export KCERT_SOURCE_CORE=/path/to/own/public-native/source_core
$PY bench/problems/kernelbench_l2_activation_conv/small.py --problem 46 --output OUT/model46
CUDA_VISIBLE_DEVICES=1 $PY bench/problems/kernelbench_l2_activation_conv/small.py \
  --problem 46 --native --output OUT/native46
CUDA_VISIBLE_DEVICES=1 $PY bench/problems/kernelbench_l2_activation_conv/experiment.py \
  --problem 46 --seed 20261026 --upstream /path/to/pinned/level2 \
  --graph-timing --output OUT/original46
```

Repeat for 4 and 35 and original seed 20261154; add `--vector 4 --grid 431`
to the original #4 experiment. Its small fixtures select vectorization
automatically. `small.py --callers` checks original
caller boundaries. For sanitizers, run the native command under each
`compute-sanitizer --tool memcheck|racecheck|synccheck --error-exitcode 86`, adding
`--reuse-native OUT/native46` after preparing the package's own plain receipt.
`--split` retains a development alternative that materializes activation before
pooling; the confirmed results above use the default pool prologue.
