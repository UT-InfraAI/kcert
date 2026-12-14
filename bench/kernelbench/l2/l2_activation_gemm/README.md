# Level 2 activation GEMM chains: #29, #81 and #95

Each package is one public checked pipeline of two registered stages: split-TF32
(three-product) tensor-core GEMM, then an elementwise activation chain.
This continues [#479](https://github.com/ut-infraai/kcert/issues/479) after #504.
The existing `contraction.split_tf32_mma` capability provides the contraction;
`loop.parallelize` schedules the complete epilogue.

- #29: Linear, Mish, Mish.
- #81: Linear, swish, division by two, clamp [-1,1], tanh, clamp [-1,1].
- #95: Linear, learned channel addend, swish, tanh, exact-form GELU, hardtanh [-1,1].

All use the original 1024x8192 by 8192x8192 shape. The linear weights and biases
are copied from each pinned Model. KernelBench revision is
`423217d9fda91e0c2d67e4a43bf62f96f6d104f1`; the loader verifies each source hash.
The published launch is split grid 216 and epilogue block 256.

## Original-shape confirmations

| L2 | Seed | KDSL ms | Eager ms | Compile ms | Speedup: events / graph | Bound / tolerance | Error / tolerance |
|---|---:|---:|---:|---:|---:|---:|---:|
| 29 | 20261026 | 5.0939 | 8.7327 | 8.8453 | 1.714 / 1.687 | 2214.89 | 0.8823 |
| 29 | 20261154 | 5.1318 | 8.7803 | 8.8991 | 1.711 / 1.685 | 2212.64 | 0.9012 |
| 81 | 20261026 | 5.1062 | 9.0107 | 8.9108 | 1.745 / 1.696 | 335.40 | 0.4267 |
| 81 | 20261154 | 5.1139 | 9.0097 | 8.9021 | 1.741 / 1.693 | 336.82 | 0.4472 |
| 95 | 20261026 | 5.1297 | 9.0337 | 8.9339 | 1.742 / 1.692 | 1244.81 | 0.5304 |
| 95 | 20261154 | 5.1461 | 9.0373 | 8.9482 | 1.739 / 1.692 | 1275.70 | 0.5421 |

All three are **wins, certified to proved bounds**, with the measured errors
shown beside the bounds. The worst bounds are about 2,215x tolerance for #29,
337x for #81 and 1,276x for #95. Every output is inside its bound and passes
`allclose(atol=1e-4, rtol=1e-4)` against pinned eager. The conservative bounds
are wider than the evaluator's tolerance; the measured error against the
original real Model is at most 0.902x tolerance over these confirmations.

Both seeds run in fresh processes on A100 80GB PCIe physical GPU 1, under the
shared timing lock, using the faster pinned eager/warmed fullgraph-compile
baseline. Both baselines count under the campaign conventions. Event and
CUDA-graph scopes each have two rounds of twenty interleaved samples after five
warmups. Each run checks full, 17-row and zero activity, inputs, all inactive
words and allocation guards, graph replay after poisoning every workspace and
output, and complete output checks again after timing.

Original results summarize the six confirmations.
The manifest identifies full compressed records,
raw timing samples, receipt-bound builds, inspection logs, source fixtures,
contracts, witnesses, schedules and proof-audit records.

All 54 modeled callers and six fresh replays pass. All 27 native callers pass
in each of plain, memcheck, racecheck and synccheck modes (108 checks), with
zero errors or race warnings. Nine valid callers are accepted and twelve
inconsistent or out-of-contract callers are rejected. Proof compilation,
exact assumption audits, the zero-admit/layer/extraction checks and all 50
local L2 tests pass.

## Proofs and independent word checks

[ChainPolicy.v](../../../../src/policies/kernelbench_l2_activation_gemm/ChainPolicy.v) proves `l2a29_original`, `l2a81_original` and
`l2a95_original`, including the linear bias and every subsequent operation.
Their contraction input envelope comes from `l2a_split_bias` and the existing
`stp_guarded_envelope`: `stp_alpha(K) sum|x w| + stp_beta(K)`. Its explicit A100
numerical-conformance hypothesis is the existing device boundary. The strict
ordered-FP32 alternative has `l2a_ordered_bias` and the usual FMA-chain bound.
The 30 new declarations have exact reviewed dependency sets in the numerical
foundation registry; they add no axioms.

The activation carries reuse the existing Mish Lipschitz constant 8/5, sigmoid
transport with constant 1/4, product and division transport, nonexpansive clamps,
tanh with constant 1 and GELU with constant 13/10. The existing word bounds cover
the declared exponential, log1p, stable sigmoid/tanh and erf-form GELU.

certificate.py evaluates those expressions at every output
in FP64, with upward slack for FP64 evaluation and the real dot product. It
checks all finite-word and magnitude premises, including both Mish inputs at
most 80, and reports bound/tolerance and error/tolerance separately.
The exact reference is the original real Model on the caller's FP32 words.

experiment.py independently checks every published GEMM word
against its proved native envelope around the exact kept split products in
FP64. Each later word must agree bitwise with trace.py, using the
published GEMM words. The C exponential/GELU traces and the C log1p graph are
independent of the compiler; log1p is also cross-checked on 4,096 raw words
against the scalar fixture. The source-text to word-function links are checked
on every original output; they are not proved from MLIR text.

## Small cases and reproduction

The exact ordered fixtures have capacity 16x32x4. Uniform, zero and special
(NaN, infinity and signed-zero) inputs exercise full, one-row and zero activity;
complete candidate caller bytes equal the original source pipeline and the
independent FP32 traces.

The split word-source fixtures use 2x2x2 in an exact session, with the
untransformed integer-RNA/three-FMA GEMM body and a single-block epilogue.
Full, one-row and zero callers are compared with the independent integer
split-FMA chain followed by the FP32 activation traces. Source inputs, guards
and inactive words are checked. This tests the declared word semantics;
the target split mapping is checked separately at its supported capacities.

Native split fixtures use the registered 128x128x8 shape and activate all 128
rows, 17 rows and zero rows. Every active GEMM word is checked with exact
integer source-chain and MMA budgets; every epilogue word agrees with its
trace. Uniform, zero and rounding-boundary families run in plain, memcheck,
racecheck and synccheck modes. Each modeled fixture also replays in a fresh
process. The six original-size confirmations use the complete 1024x8192x8192
shape and the registered tensor-core schedule.

```sh
PY=/path/to/torch-enabled/python
$PY bench/problems/kernelbench_l2_activation_gemm/small.py \
  --problem 29 --output OUT/29-exact
$PY bench/problems/kernelbench_l2_activation_gemm/small.py \
  --problem 29 --split --output OUT/29-split
CUDA_VISIBLE_DEVICES=1 $PY bench/problems/kernelbench_l2_activation_gemm/small.py \
  --problem 29 --native --output OUT/29-native
CUDA_VISIBLE_DEVICES=1 $PY bench/problems/kernelbench_l2_activation_gemm/experiment.py \
  --problem 29 --upstream /path/to/pinned/level2 --seed 20261026 \
  --graph-timing --output OUT/29-original
```

Repeat for 81 and 95 and original-shape seed 20261154. `KCERT_SOURCE_CORE` may
name an isolated public compiler build. `--split-grid 0` selects the strict
ordered-FP32 variant for development; the confirmed performance above uses
the default split grid 216.

## Strict FP32 GEMM route (`--fp32`, `--fp32-tile`)

Opt-in route for the PyTorch-default evaluation cell, where every GEMM of a plan must be strict FP32 (no TF32, no
split-TF32). `--fp32` (default tile `128 128 16 32 64 4 2`, the A100 tile) or `--fp32-tile BM BN BK WM WN LM BLOCKS`
replaces the split-TF32 contraction by the one ordered-FP32 GEMM of `contraction.ordered_fp32_tiles`, the stage
`kernelbench_l2_gemm` builds for its 30 chains ([routes](../common/fp32_route.py)). The epilogue stage is unchanged.
Without either flag the runner builds exactly the pipeline described above (pinned by
`test/local/test_l2_fp32_gemm_routes.py`). The older `--split-grid 0` spelling still selects the same ordered stage.

Checks on this route (at least those of the split route): the published GEMM words bitwise against the independent C++
ordered-FMA oracle (`kernelbench_l2_gemm/oracle.py`; one fma per increasing K from +0), every later word bitwise against
the package's independent trace over the observed GEMM words, the FP64 certificate (ordered contraction envelope),
and the pinned allclose against eager. Full-size native runs use `--full-checks` (all activities, guards, poisoned
graph replay, post-timing checks).

```sh
PY=/path/to/torch-enabled/python
CUDA_VISIBLE_DEVICES=1 $PY -I -B bench/problems/kernelbench_l2_activation_gemm/experiment.py \
  --problem 29 --upstream UPSTREAM --seed 20261026 --graph-timing --full-checks \
  --fp32-tile 128 128 8 64 64 4 2 --output OUT/29-fp32
```

Repeat for 81 and 95 and seed 20261154. The tile is not split-K: ordered FP32 does not reassociate K.
