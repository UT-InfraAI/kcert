# KernelBench Level 2 convolution normalization (#17 and #52)

| Kernel | Pinned Model and input | Published pipeline |
|---|---|---|
| #17 | Conv2d → InstanceNorm2d → divide by 2, `[128,64,128,128]` | NHWC/KRSC layout copies, TF32 convolution, instance moments, statistics, normalized output |
| #52 | Conv2d → softplus → tanh → multiply → training BatchNorm2d, `[64,64,128,128]` | The same convolution prefix, biased activation, channel moments, batch combine, statistics and running-state update, affine normalized output |

Both pipelines use the registered #470 NHWC row-run convolution with 64 input
channels, 128 output channels and an unpadded 3×3 kernel. The layout copies
retain the caller words. The normalization stages use `index.narrow_readonly`,
`loop.unroll_hint` and the existing output-fold mappings. The flat stages use
`loop.parallelize` followed by `loop.vectorize [4]`.

For #17, the real convolution bias is constant within an instance. It cancels
from the mean subtraction and leaves the variance unchanged. The checked
pipeline therefore computes the instance statistics directly on the bias-free
convolution words and divides its normalized word by 2. The exact real reference
includes the pinned Model bias.

For #52, the activation applies the convolution bias before softplus with beta 1
and threshold 20, followed by tanh and multiplication. The channel groups span
all batches and spatial positions. The statistics use population variance for
the output and sample variance for the running update. The pipeline reads
caller-supplied running mean and variance and publishes the next values using
momentum 0.1. The caller owns module-state commit and `num_batches_tracked`.
The independent trace checks both published state arrays word for word. Each
original run also compares them with the first eager update.

## Original-shape results

Both kernels are measured wins, certified to proved bounds.

| L2 | Seed | KDSL ms | Eager ms | Compile ms | Speedup events / graph | Bound / tolerance | Error / tolerance |
|---|---:|---:|---:|---:|---:|---:|---:|
| 17 | 20261026 | 5.8271 | 9.0388 | 6.9883 | 1.199 / 1.158 | 463.75 | 11.181 |
| 17 | 20261154 | 5.8153 | 9.0429 | 6.9924 | 1.202 / 1.160 | 464.87 | 11.470 |
| 52 | 20261026 | 3.7079 | 6.6509 | 4.2220 | 1.139 / 1.065 | 7846.89 | 22.009 |
| 52 | 20261154 | 3.7171 | 6.6335 | 4.1108 | 1.106 / 1.069 | 7806.16 | 24.302 |

Speedup divides the faster pinned eager or warmed fullgraph compile median by
the pipeline median in each scope. Both seeds run in separate processes on
A100 80GB PCIe GPU 1 under `/tmp/kcert-gpu.lock`. Each scope has two
rounds of twenty interleaved samples after five warmups.

Every output passes `allclose(atol=1e-4, rtol=1e-4)` against eager and lies within
its composed bound against the exact real Model. The deterministic bound is
wider than the evaluator tolerance. The measured real-reference error and the
agreement with eager are separate because the pinned eager convolution also
uses TF32.

## Numerical bounds and checks

The #507 exact layout proofs identify the NHWC/KRSC sum with the original
NCHW convolution. Its existing TF32 envelope enters the group certificates.
The new proofs compose the shifted mean and variance, normalized-word budget,
and group perturbation transport. #17 adds bias cancellation and final
FP32 division by two. #52 adds biased activation transport and the affine
scale and offset. The model epsilon is the real `1/100000`. The proof separately
bounds the change from the source's nearest FP32 epsilon word. The activation
certificate checks the original computed and real inputs below the Softplus
cutoff. Small fixtures also exercise the above-cutoff branch.

The certificate checks the count, arithmetic headroom, positive shifted
variance, and the relative bounds on both ordered partial sums. It evaluates
the composed bound at every output using the caller's FP32 operand words,
FP64 reference calculations and conservative evaluation slack. The arithmetic
word functions are linked to the generated stages by independent bitwise
checks. The original native contraction is checked against the rounded-product
MMA envelope and linked to the ordered source by its proved FMA envelope.
The small native cases check both distances directly with exact integers.
[Proofs](../../../../src/policies/kernelbench_l2_conv_norm/ChainPolicy.v) · Certificate · Word trace

The original runs check every input, guard, workspace and output. They run full,
partial and zero activity, replay CUDA graphs after poisoning all writable
buffers, and repeat the full checks after timing. #17's partial caller activates
129 convolution rows. #52's partial caller publishes the first 129 rows after
computing the complete batch statistics. Its running-state outputs are checked
at both publication sizes.

All 18 modeled callers match the ordered source pipeline's complete caller
bytes and the independent trace. Both artifacts replay in fresh processes.
All 18 native callers pass in each of plain, memcheck, racecheck and synccheck
modes, with zero sanitizer errors or race warnings. Six valid original-capacity
callers are accepted and fourteen inconsistent or out-of-capacity callers are
refused. The proof build, 31 new numerical declarations, exact audit of 3,072
constants, strict and division audits, hardware boundary audit, static checks
and 50 existing Level 2 tests pass.
Original records · Evidence manifest

The immutable compiler's proof-source identity is `bb13c12e2679fe61f4e76410cc3923d170cbc8ee9e4a2c52fb4caeb6c29f378c` and its binary
SHA-256 is `9e488687787e0c9c0e443dc78931795bcb0f5b7af728bb3428a7c103ee2c1556`. The evidence includes the pinned upstream hashes,
source/contract/witness/schedule fixtures, build receipts, replays, inspections,
raw timing records and proof audits.

## Reproduce

Fetch the pinned Model files at revision `423217d9fda91e0c2d67e4a43bf62f96f6d104f1`.
Build the proofs and an isolated native source compiler with the pinned toolchain.

```sh
make -j8 proof
python3 extract/build_public.py --backend native --destination OUT/compiler
export KCERT_SOURCE_CORE=OUT/compiler/public-native/source_core
export CUDA_VISIBLE_DEVICES=1
PY=/path/to/torch-enabled/python
$PY bench/problems/kernelbench_l2_conv_norm/small.py --problem 52 --output OUT/modeled52
$PY bench/problems/kernelbench_l2_conv_norm/small.py --problem 52 --native --output OUT/native52
$PY -I -B bench/problems/kernelbench_l2_conv_norm/experiment.py --problem 52 \
  --upstream UPSTREAM_DIR --seed 20261026 --graph-timing --label original --output OUT/original52
```

Repeat for #17 and seed 20261154. Add `--callers` to the small runner for the
original caller boundary checks. For each sanitizer, run the native command
under `compute-sanitizer --launch-timeout 120 --error-exitcode 86 --tool MODE`
with `--reuse-native OUT/native52` and a separate output directory.

## #52 post-Mish fragment moments on GH200

[ActivatedFragmentPolicy.v](../../../../src/policies/kernelbench_l2_conv_norm/ActivatedFragmentPolicy.v) proves that the first
image's strict convolution word for each channel gives the same post-Mish
shift for every image, that half-tile fragments consume the published
activated word, and that the image-then-slot fold gives the same words for
the mean, denominator, running mean, and unbiased running variance.

activated_fragment_training.py uses the
existing convolution with fused Mish to publish the activated tensor. The
anchor initializer evaluates one strict TF32-rounded FMA chain per channel,
adds the convolution bias, applies the registered Mish, and broadcasts the
result by channel. The next source stage computes the half-tile moments from
the resident activated values. Training statistics consume the partials in
order. Publishing the activated tensor and its moments from the same WGMMA
store remains open.

Both original seeds passed independent word checks, the documented
activation envelope, event and graph replay, and both running-statistic
updates through two training transitions. The full outputs matched pinned
TF32 eager within the tight tolerance. The timed compiled graphs exceeded
that tolerance on 48,380 and 48,896 words, respectively. The ratios use the
faster measured Torch baseline for each scope.

| Seed | KCert event ms | Torch compile event ms | KCert graph ms | Torch compile graph ms |
| --- | ---: | ---: | ---: | ---: |
| 20261026 | 2.882096 | 1.482016 | 2.871408 | 1.376720 |
| 20261154 | 2.884000 | 1.473472 | 2.871200 | 1.378016 |

The worst seed and scope is 0.479458×. The archive retains its 0.951982×
selection. The exact source, compiler identities, initializer canaries,
and original timings are in the receipt manifest.

```bash
export KCERT_PROFILE=h100@v0 KCERT_WGMMA_CONV_PREMISED=0 KCERT_WGMMA_CONV_PINGPONG=1
for seed in 20261026 20261154; do
  python3 -IB bench/problems/kernelbench_l2_conv_norm/experiment_activated_fragments.py \
    --words hardware --wgmma-conv 132 --full-checks --graph-timing --torch-tf32 \
    --upstream "$level2" --output "$out" --seed "$seed" --label "fragments-$seed"
done
```

## Archive-derived alternatives

`experiment.py --problem 17 --moment-groups 4` groups four independent
image/channel rows in each CTA of the existing column moments stage. On the
original 126×126 plane, this changes the launch from 16,384 CTAs of 128
threads to 4,096 CTAs of 504 threads. Each lane retains the original height
fold, and the final column fold and vectorized divide-by-two stage are shared
with the control. Torch's archived tail also groups independent rows, using
Welford with an NHWC load and shared-memory layout conversion. The KCert
producer already writes contiguous NCHW planes.

`experiment_activated_fragments.py --compact-anchor --torch-tf32` evaluates
each strict first-image convolution, bias and Mish in one anchor stage. The
fragment folds address the compact channel anchor using `row % channels`.
The [anchor identity](../../../../src/policies/kernelbench_l2_conv_norm/ActivatedFragmentPolicy.v) relates this lookup to the
previous materialized broadcast. Per-channel private slots also publish the
incremented int64 training counter. The caller observes element zero and
retains the original ordered mean and variance transitions, including the
unbiased variance used for the running state. The original-size cases have
128 anchor words and remove two launches. The activation-producing WGMMA
and the fragment moments still run as separate kernels.

Both options remain explicit. The default admission, launch and arithmetic
stay as registered. The focused CPU suite checks source replay, bitwise
ordered moments, raw int64 carry and invalid #52 anchor activity.

The original two seeds ran on Vista job `1173564`. Each route passed full,
partial and zero activity plus graph and post-timing checks. For #52, the
native counter advanced from 1 to 2 when the caller rebound the published
state. Both transitions checked the 128-word running mean and variance and
all 256 counter storage words. The timed graph publishes next state from a
fixed old-state view. The caller rebound those views outside timing to
exercise the second transition.

| Original and route | Seed | KCert event µs | Fastest Torch event µs | KCert graph µs | Fastest Torch graph µs |
| --- | ---: | ---: | ---: | ---: | ---: |
| #17 control | 20261026 | 2274.448 | 2257.856 | 2260.128 | 2172.912 |
| #17 grouped | 20261026 | 2398.864 | 2261.456 | 2384.016 | 2175.136 |
| #17 control | 20261154 | 2274.624 | 2263.840 | 2261.392 | 2176.208 |
| #17 grouped | 20261154 | 2394.048 | 2260.784 | 2386.256 | 2174.160 |
| #52 compact | 20261026 | 2874.768 | 1470.528 | 2863.152 | 1375.104 |
| #52 compact | 20261154 | 2871.952 | 1470.592 | 2862.160 | 1376.688 |

The #17 control stays within 5% of Torch in all four matched cells and
has a worst-cell score of 0.961411×. Grouping made the moments stage slower
on both seeds, and that route is outside practical parity at 0.911118×.
The #52 compact route is also outside practical parity at 0.480276× and
the prior faster archived selection stays in place. None is a strict win.
Each route passes the tight and loose tiers on both seeds. The literal
Torch TF32 tier passes seed `20261026` for both #17 routes and seed
`20261154` for #52.
Native receipts, exact cubin identities and accuracy metrics

## Archive #52 batch-combine comparison

#52's optional `compare_hwpass_combine` experiment changes only the
batch-combine unroll hint from seven to sixteen. The same 128 independent
channel blocks each fold 64 image partials in their original FP32 order.
Both arms retain the archived guard-free ping-pong convolution, standalone
hardware Mish, and ordered BatchNorm. The original schedule remains the
default.

The comparison runs two original seeds on the complete training transition.
The eight resident kernels are followed by two in-place FP32 running-statistic
copies and one int64 counter increment. Eager and compiled Torch also run in
training mode with both TF32 flags enabled. The runner checks the pinned input
identities, both repeated state transitions, buffer identities, full and
prefix callers, inactive words, guards, and each graph outside the timed
operations. Both original inputs and all 16 emitted cubin identities are
required as explicit pin files.

`python -m bench.problems.kernelbench_l2_conv_norm.compare_hwpass_combine --running-in-place`
compares the two combine-16 schedules measured on Vista 1175160. Supply the pinned
`--upstream`, `--input-pins`, `--cubin-pins` and `--output` arguments. The cubin
pin file has `control` and `late-state` arrays from the original measurements.
Use `--precision default` for matmul TF32 disabled and cuDNN TF32 enabled, or
`--precision tf32` for both flags enabled. This opt-in writes the running mean
and variance directly into initialized, non-overlapping state views and counts
the int64 transition in both timing scopes. The checked caller compares two
consecutive updates bitwise with the ordered trace and checks guards and inactive
state outside the timing loops.

The ARM preflight reproduced all eight control cubins from the archive.
The candidate's combine kernel keeps the same two ordered carries and scalar
loads. It issues four loop branches per owner where the control issues nine.
Registers rise from 40 to 80, with no local load or store instructions in
either cubin.

Both original seeds completed on Vista 1173768 with the full training
transition inside both timing scopes. The input and output checks ran outside
the measured calls. The matched arms agreed bitwise at every checked stage.
The two independent state checks advanced the counter to one and two,
preserved the running-buffer aliases and matched the ordered training trace.
After timing, all four arms had the expected counter at 100.

| Seed | Combine-7 event µs | Combine-16 event µs | Fastest Torch event µs | Combine-7 graph µs | Combine-16 graph µs | Fastest Torch graph µs |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 20261026 | 1472.128 | 1457.808 | 1474.976 | 1452.384 | 1439.600 | 1379.248 |
| 20261154 | 1469.856 | 1455.600 | 1465.376 | 1449.712 | 1442.224 | 1375.712 |

The isolated combine stage decreased from 44.240 to 33.984 µs and from
43.552 to 31.872 µs. The new route's weakest full-training ratio is
`0.953882×`, inside the 5% latency band. The matched combine-7 control scores
`0.948955×`. Both seeds pass the tight and loose accuracy tiers. The no-slack
Torch TF32 tier passes on seed `20261154`; seed `20261026` exceeds Torch's
maximum error against eager FP32 by `2.861023e-6` with zero loose violations.
Native receipts, loaded cubin identities and arithmetic checks
