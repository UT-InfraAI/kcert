# KernelBench Level 2 #11 and #19

These stride-one ConvTranspose2d chains use the existing checked direct TF32 convolution and exact layout, reduction, and pointwise schedules. The benchmark binds the pinned CUDA Models and checks all original eager outputs at `atol=rtol=1e-4`. The numerical certificate also compares the native convolution to the real rounded-operand convolution and transports a conservative finite error bound from the original unrounded operands through the remaining chain.

| Problem | Pinned model SHA-256 | Input | Convolution output | Final output |
| --- | --- | --- | --- | --- |
| #11 | `e10fa44d0dbc6f6d9b7fff411dae2730502c2b15236d9ec1097e7deff37f1981` | 512 × 64 × 32 × 32 | 512 × 128 × 34 × 34 | 512 × 128 × 17 × 17 |
| #19 | `b7b68e7498c80dfe9491981ef97feb07aa684ce7229943d2cc701fdb83fb509c` | 128 × 64 × 256 × 256 | 128 × 64 × 258 × 258 | 128 × 64 × 258 × 258 |

## BatchNorm, tanh, max pooling, and GroupNorm in #11

The pinned constructor accepts a `groups` parameter. Its ConvTranspose2d is ungrouped with a 5 × 5 kernel and padding one. The checked pipeline transposes the input to NHWC, flips and packs the weight in KRSC, and uses the premised row-run TF32 contraction. The training BatchNorm reduces all 591,872 biased convolution words per channel using shifted first and second moments. The source writes fresh running mean and variance words with the fixed 0.1 momentum and the unbiased variance correction. The caller owns the signed i64 batch counter and the commit of new running vectors after a successful full training invocation. The original validation checks two successive updates against the pinned training Model and the independent FP32 trace. The certified relation decides those two calls, as it does the first output under `proven-budget/v1` (`bench/common/correctness.py`): each output must equal the trace bitwise, and the certificate bounds every trace word; the second call's convolution words must equal the first call's certified words bitwise; and each running-state transition must equal the trace bitwise and lie inside the running-state bound from the caller's committed words (`certificate.running_transition`). All of these checks are fatal. The pinned eager comparisons of the second output and of both transitions are recorded with their largest difference (`second_training_output`, `caller_state_transitions`). They stay fatal under `KCERT_CORRECTNESS_POLICY=eager-allclose` and in `--orientation` runs, which have no certificate.

For a positive scale divisor, applying the same biased BatchNorm affine and real tanh to four pooling inputs is nondecreasing in the raw convolution word when gamma is nonnegative, and nonincreasing when gamma is negative. The pointwise pool stage uses that sign to select an extremum, applies bias and BatchNorm to the selected word, and evaluates the declared stable tanh once. The finite proof transports the selected-word error and identifies the same real maximum as the original operation order. Compact callers exercise both gamma signs and ties. GroupNorm uses eight affine groups and the pinned epsilon. A partial output caller still supplies all training rows and computes all BatchNorm moments. A zero caller publishes no BatchNorm state or final outputs. Layout preparation for the weights remains a full stage.

## GELU and GroupNorm in #19

The ungrouped 3 × 3 convolution uses zero original padding. Exact weight preparation flips and rounds the operands used by the guarded padded direct TF32 mapping. The output and intermediate input to GroupNorm contain 545,292,288 FP32 words. The original-size construction uses a contiguous 2,181,169,152-byte view for the convolution and final output. The guarded small native fixture checks the declared fallback for NaN and infinity operands as well as the finite TF32 budgets.

The bias is added before the declared exact-erf GELU expression `(v * 0.5) * (1 + erf(v * fl(1/sqrt(2))))`. Each of the eight affine GroupNorm groups uses 532,512 activated words per batch item. Both materialized GELU and recomputation are admitted source forms. Recomputation evaluates the same bias and GELU words in the shifted moments and final normalization, and stores `(+0 + GELU(first)) / 1` as the group shift. The source uses the declared `fp32-erf-approx/v1` and the exact nearest-even FP32 operations surrounding it.

## Proof and validation boundaries

`ChainPolicy.v` proves the finite word extremum and its bias-error transport, the sign-aware real pooling identity, and the composed tanh or GELU and GroupNorm bounds. The BatchNorm certificate uses the existing one-point specialization of `l277_batch_mean` and the running-state bounds. The shifted moments reuse the existing exact fold and normalization results. The result uses the existing TF32 refinement, checked layout and caller admission, and native deployment under the external backend correspondence boundary. The all-word numerical certificate is a conservative bound. The original comparisons separately test the actual pinned TF32 CUDA Model.

The compact modeled checks compare candidate execution with the original source bytes and an independent FP32 trace. Native fixtures additionally check every contraction output against an exact integer budget or the declared exceptional fallback. Original tests check full, partial, and zero calls, initialized input and parameter words, inactive output ranges, guards, poisoned CUDA graph replay, and a fresh check after timing. Every original convolution word is checked against a rounded-product envelope, with 96 exact integer source-budget samples per seed. The operation scopes include all resident stages and use the faster of the matched pinned eager and warmed `torch.compile(fullgraph=True)` measurements separately for events and graphs.

## Selected schedules and development trials

Both selected pipelines use convolution grid 216, moment block 128 with unroll 7, and width-four output vectorization in 256-thread blocks. #11 uses its checked NHWC row-run with packed tiles (`contraction.tf32_row_packed`, #534) and sign-aware pool; `--tiles rectangle` restores the earlier `contraction.tf32_mma` request. #19 uses the recomputed GELU and GroupNorm schedule. The materialized #19 variant is available with `--no-fused`.

The original-size development screens kept the faster compiled baseline in both scopes. On #11, the original row-run convolution took 2.818 ms. Grid 324 and 432 each took 2.873 ms for the contraction, with 3.060 and 3.025 ms including layout. An exact halo preparation reduced convolution time to 2.765 ms, and the extra 0.224 ms halo pass brought the layout and contraction to 3.161 ms. Each trial checked every original convolution output and guards before timing. On #19, materialized GELU at grid 216 took 20.626 ms events and 20.532 ms graphs. Recomputation at grid 324 reduced the GELU and GroupNorm tail by about 1.95 ms, while the contraction increased from 13.598 to 16.161 ms. The selected schedule combines recomputation with grid 216.

Packed tiles (#534). The rectangle row-run kernel covers each 34 x 34 output image with ten 7 x 18 tiles, so 9.7% of its slots are idle. `ncu` showed the kernel at its occupancy limit (255 registers, two blocks per SM) with the tensor pipe active 71% of the time; packing leaves that rate unchanged and removes the idle work. The packed request runs 128 consecutive (batch, position) pairs per tile, 4,624 tiles instead of 5,120. In a development screen of the registered emission the convolution took 2.536 ms against 2.893 ms for the rectangle kernel, with every convolution word bitwise equal, and the complete pipeline 3.483 ms against 3.847 ms. The study, the profile and the historical emission comparison are in `study/compiler_requests/rowrun-packed-tiles`.

## Reproduction

With the pinned toolchain, exact upstream model files and sealed native `KCERT_SOURCE_CORE`, run the original harness twice for each problem with `--seed 20261026` and `--seed 20261154`. Use `--problem 11` or `--problem 19`, `--graph-timing`, `--upstream PATH`, and `--output PATH` with distinct labels. The default uses two rounds of twenty samples after five warmups. The compact harness uses `--mapping rowrun` for #11 and `--mapping prelayout` for #19. `--callers` checks original-size activity and refusal cases, and `--native` runs the compact budget and guard matrix. For #11, `--native --fixture packed1` and `--fixture packed4` run the matrix on packed shapes whose tiles span batches (scalar stores) and rows (width-four vectors); `rectangle`, the default, keeps the earlier 4 x 32 shape with the rectangle request. In #534 all three matrices (36 callers) checked every word, and memcheck, racecheck and synccheck reported no errors or hazards on both packed shapes. Sanitizer replays use `--native --reuse-native` with that matrix's receipt. Both runners acquire `/tmp/kcert-gpu.lock` for physical deployments and resident launches.

## Original A100 results

| Problem | Seed | kdsl events (ms) | Compiled events (ms) | Event speedup | kdsl graph (ms) | Compiled graph (ms) | Graph speedup |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| #11 | 20261026 | 3.450 | 3.680 | 1.067× | 3.427 | 3.413 | 0.996× |
| #11 | 20261154 | 3.376 | 4.009 | 1.188× | 3.366 | 3.374 | 1.002× |
| #19 | 20261026 | 18.423 | 20.074 | 1.090× | 18.415 | 19.850 | 1.078× |
| #19 | 20261154 | 18.503 | 20.275 | 1.096× | 18.566 | 19.861 | 1.070× |

These are the #534 confirmations with packed #11 tiles; the evidence of the previous rows (#11 0.951/0.978× events and 0.905/0.905× graphs) is kept in original-runs.json, and the new runs are in packed-534.json. #19 wins on both seeds and in both scopes, unchanged: its stages print the same bytes. **#11 reaches parity**: it wins in device events on both seeds and is at 0.996× and 1.002× in CUDA graphs. The host was shared with other agents during these runs (load average 17 to 72, recorded with each run); every timing held the GPU timing lock. #11 remains **certified to a proved bound** (33,321× and 32,282× the tolerance, measured 33.0× and 36.1×); the packed convolution words equal the rectangle kernel's. Compiled PyTorch was faster than eager for all four runs. The maximum absolute differences from pinned eager were 4.96e-05, 4.98e-05 on #11 and 1.24e-05, 1.05e-05 on #19. The source and contract hashes, raw timing samples, numerical certificate and caller observations are preserved in the evidence.

**Labels.** #19 is a **win, certified to a proved bound** (at most 1,705× the tolerance; measured error against the
real Model at most 19.7× the tolerance). #11 is at **parity, certified to a proved bound** (at most 33,321× the
tolerance; measured error at most 36.1× the tolerance). Both pass the pinned eager comparison on every output.
Bound and error values are the worst over both seeds of the final GroupNorm output in original-runs.json
and packed-534.json.

The combined integration reproduces all 18 measured stage signatures on a
fresh public compiler, including both invocation forms of the #19 recipe.
The audit and replays are recorded in integration.json.

## GH200 wgmma route (#19, untimed)

`wgmma.py` / `experiment_wgmma.py` run #19's stride-one transposed convolution (the direct convolution
`g.equivalent_conv()`, padding 2, 256 -> 258) on the im2col TF32 wgmma conv prefix of
`kernelbench_l2_common/wgmma_conv.py` on h100@v0, as `kernelbench_l2_10/wgmma.py` does for #10. The stages are
`prelayout` (workload.spec's `prelayout` weight stage into `packed_w`, renamed so the composed proof recognizes the
prefix), `transpose` (`nhwc`), `weight` (the rounded KRSC words of `packed_w` into `krsc`), `conv`
(`contraction.tf32_wgmma [grid] ["conv"]`, `["conv-premised"]` with `KCERT_WGMMA_CONV_PREMISED=1`, `["conv-pingpong"]`
with `KCERT_WGMMA_CONV_PINGPONG=1`, writing `y` in the NCHW rows the later stages read), then #19's fused GELU/GroupNorm
stages unchanged. With `--full-checks` the runner checks the pre-layout, `nhwc` and `krsc` words bitwise, every `y` word
within the wgmma native envelope of the exact padded convolution of the rounded operands (and the same across
activities), the later stages bitwise against `trace.py`'s independent traces of the observed `y`, and the pinned
allclose against eager; the guard-free variants also record the caller premises (`check_model_words`). No package
certificate is evaluated (the l219 theorem is stated at the mma.sync envelope).

This route is **untimed**: it has been built as a spec and tested without a GPU (`test/local/test_l2_19_wgmma.py`),
and has not been compiled or run. On a GH200 (`KCERT_PROFILE=h100@v0`):

```
python3 -I -B bench/problems/kernelbench_l2_11_19/experiment_wgmma.py --grid 132 --full-checks --upstream $KCERT_L2_UPSTREAM --output $OUT --seed 20261026 --stress 4 --stress-only   # gate
python3 -I -B bench/problems/kernelbench_l2_11_19/experiment_wgmma.py --grid 132 --full-checks --upstream $KCERT_L2_UPSTREAM --output $OUT --seed 20261026 --graph-timing
KCERT_WGMMA_CONV_PREMISED=1 python3 -I -B bench/problems/kernelbench_l2_11_19/experiment_wgmma.py --grid 132 ... # guard-free
KCERT_WGMMA_CONV_PINGPONG=1 python3 -I -B bench/problems/kernelbench_l2_11_19/experiment_wgmma.py --grid 264 ... # ping-pong
```

The control is `experiment.py --problem 19` (mapping `prelayout`, `--grid 216`) with `--graph-timing --full-checks`.

### GH200 wgmma route for #11 (untimed)

`wgmma.spec(problem=11)` / `experiment_wgmma.py --problem 11` put #11's convolution on the same prefix. The direct
convolution of ConvTranspose2d(64 -> 128, k 5, stride 1, padding 1) has IC 64, OC 128, 5x5, padding 3, 32 -> 34, which
`wgmma_conv.im2col_shape` accepts (1,600 terms). The registered `rowrun` mapping is replaced by the `prelayout` mapping
(`workload.spec(11, mapping='prelayout')`), whose weight stage becomes the prefix's `prelayout` stage, so the stages are
`prelayout`, `transpose`, `weight`, `conv` (`y` in NCHW rows of 34 x 34 words), then #11's `bn_moments`, `bn_combine`,
`bn_stats`, `pool`, `gn_moments`, `gn_combine`, `gn_stats`, `out`, all unchanged (they read `y`, `conv_bias`, `rm`,
`rv`). `--full-checks` checks `packed_w`, `nhwc`, `krsc` bitwise, `y` within the wgmma native envelope, and every later
word bitwise against the independent traces of the observed `y`; the base `check_state` (two training invocations
through the caller's `rm`/`rv`, each bitwise against the trace and compared with eager) runs unchanged and is recorded
under `caller_state_transitions`. No package certificate is evaluated (l211 is stated at the mma.sync envelope).

Compile-only on h100@v0 (guarded / premised / pingpong; grids 132 and 264 build alike): conv stage 168 / 164 / 166
registers, 16 stack bytes and 9 local accesses only in the guarded kernel; the pipeline is accepted. Untimed, not run.
Control (the registered `rowrun` route, A100-style mma.sync):

```
python3 -I -B bench/problems/kernelbench_l2_11_19/experiment.py --problem 11 --upstream $KCERT_L2_UPSTREAM --output $OUT --seed 20261026 --graph-timing --full-checks --label control-20261026
ENVU="env -u KCERT_WGMMA_CONV_PREMISED -u KCERT_WGMMA_CONV_GUARD_WARPS -u KCERT_WGMMA_CONV_PINGPONG -u KCERT_WGMMA_CONV3D"
# per variant and grid (guarded: no flag; premised: KCERT_WGMMA_CONV_PREMISED=1; pingpong: KCERT_WGMMA_CONV_PINGPONG=1), gate then timing:
$ENVU [FLAG=1] python3 -I -B bench/problems/kernelbench_l2_11_19/experiment_wgmma.py --problem 11 --grid 132 --upstream $KCERT_L2_UPSTREAM --output $OUT --seed 20261026 --full-checks --stress 4 --stress-only --label <variant>-g132
$ENVU [FLAG=1] python3 -I -B bench/problems/kernelbench_l2_11_19/experiment_wgmma.py --problem 11 --grid 132 --upstream $KCERT_L2_UPSTREAM --output $OUT --seed 20261026 --graph-timing --full-checks --label <variant>-g132
# and the timed run again with --seed 20261154; repeat with --grid 264
```
