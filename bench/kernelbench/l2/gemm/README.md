# KernelBench Level 2 GEMM chains (#480)

This is the shared module behind the 19 KernelBench Level 2 packages of
[#480](https://github.com/ut-infraai/kcert/issues/480) in the [Level 2 campaign](https://github.com/ut-infraai/kcert/issues/479).
The survey (#477) classifies them A0: an FP32 GEMM followed by elementwise
ops, reductions and normalizations, all mapped to registered passes. **No compiler or proof file changes:** every
stage is an ordinary source with a registered schedule, and every chain is one exact `SourcePipeline`.
It reuses the shared Level 2 helpers of [kernelbench_l2_common](../common/README.md) (#481, #484)
for the pinned loading and seeding, the input generation, the resident guarded launches and the timing.

The checked Hopper wide TF32 pointwise fusion has a separate pinned replay.

## Results

**14 wins and 5 at parity (≥ 0.95x); none below, and none needed a compiler or proof change.**

KDSL, eager and compile are device-event medians in ms, averaged over the two seeds (20261026 and 20261027, as in
#481). These predate the tracker's second seed, 20261154, and were not re-timed (user decision, 2026-11-04);
each row is generated from `seed·2^20 + row` and input `i` from `seed + i·2^20`, so the two seeds share no
input row. #84 was later re-run on 20261154 in kernelbench_l2_lse_gemm. The ratio range covers both seeds and both scopes (device events and CUDA-graph replay). The
survey estimate is its modeled ratio `ratio_A` against its own baseline; *measured* is the faster baseline over
KDSL in device events; the last column is the measured KDSL time over the survey's modeled KDSL time.

<!-- results -->
| # | Chain | GEMM (M x N x K) | Tile | Stages | KDSL ms | eager ms | compile ms | KDSL vs faster, 2 seeds x 2 scopes | Label | Survey est. | Measured | KDSL time / est. |
|---|---|---|---|---:|---:|---:|---:|---|---|---:|---:|---:|
| #9 | `addmm -> sub -> mul -> relu` | 1024 x 8192 x 8192 | `128,128,16,32,64,4,2` | 2 | 8.403 | 8.690 | 8.666 | 1.014–1.034 | win | 0.996 | 1.031 | 0.984 |
| #12 | `addmm -> mul -> leaky_relu` | 1024 x 8192 x 8192 | `128,128,16,32,64,4,2` | 2 | 8.419 | 8.691 | 8.733 | 1.015–1.035 | win | 1.01 | 1.032 | 0.984 |
| #14 | `mm -> div -> sum -> mul` | 1024 x 8192 x 8192 | `128,128,16,32,64,4,2` | 4 | 8.431 | 8.620 | 8.710 | 1.009–1.026 | win | 1.033 | 1.022 | 1.006 |
| #18 | `addmm -> sum` | 1024 x 8192 x 8192 | `128,128,16,32,64,4,2` | 4 | 8.409 | 8.708 | 8.786 | 1.015–1.039 | win | 0.993 | 1.036 | 0.965 |
| #28 | `addmm -> native_batch_norm -> add -> mul` | 1024 x 8192 x 8192 | `128,128,16,32,64,4,2` | 6 | 8.512 | 8.818 | 8.880 | 1.020–1.038 | win | 1.028 | 1.036 | 0.988 |
| #30 | `addmm -> native_group_norm -> hardtanh` | 1024 x 8192 x 8192 | `128,128,16,32,64,4,2` | 6 | 8.519 | 8.842 | 8.704 | 1.008–1.023 | win | 1.023 | 1.022 | 0.991 |
| #33 | `addmm -> mul -> native_batch_norm` | 1024 x 8192 x 8192 | `128,128,16,32,64,4,2` | 6 | 8.499 | 8.710 | 8.732 | 1.007–1.027 | win | 0.992 | 1.025 | 0.961 |
| #39 | `addmm -> mul -> native_batch_norm` | 16384 x 4096 x 4096 | `128,128,16,32,64,4,2` | 6 | 31.472 | 31.618 | 31.539 | 0.994–1.003 | parity | 0.961 | 1.002 | 0.979 |
| #40 | `addmm -> mul -> add` | 16384 x 4096 x 4096 | `128,128,16,32,64,4,2` | 2 | 31.161 | 31.985 | 31.565 | 0.997–1.017 | parity | 0.968 | 1.013 | 0.984 |
| #53 | `addmm -> mul -> hardtanh -> gelu` | 2048 x 8192 x 8192 | `64,128,8,32,64,4,2` | 2 | 16.465 | 17.578 | 16.501 | 0.987–1.003 | parity | 0.985 | 1.002 | 1.034 |
| #55 | `addmm -> max_pool2d_with_indices -> sum -> mul` | 128 x 32768 x 32768 | `64,128,8,32,64,4,2` | 4 | 17.530 | 17.779 | 17.897 | 1.006–1.015 | win | 0.997 | 1.014 | 1.001 |
| #62 | `addmm -> native_group_norm -> leaky_relu -> add` | 1024 x 8192 x 8192 | `128,128,16,32,64,4,2` | 4 | 8.563 | 9.169 | 8.752 | 1.001–1.025 | win | 1.032 | 1.022 | 1.001 |
| #63 | `addmm -> relu -> div` | 1024 x 8192 x 8192 | `128,128,16,32,64,4,2` | 2 | 8.468 | 8.674 | 8.742 | 1.013–1.025 | win | 1.022 | 1.024 | 0.981 |
| #68 | `addmm -> minimum -> sub` | 128 x 16384 x 16384 | `64,64,8,32,32,4,4` | 2 | 4.808 | 4.891 | 4.961 | 1.005–1.019 | win | 1.002 | 1.017 | 0.991 |
| #75 | `addmm -> native_group_norm -> min -> add` | 1024 x 8192 x 8192 | `128,128,16,32,64,4,2` | 6 | 8.572 | 9.128 | 8.769 | 0.997–1.027 | parity | 1.047 | 1.023 | 1.002 |
| #76 | `mm -> add -> relu` | 1024 x 8192 x 8192 | `128,128,16,32,64,4,2` | 2 | 8.385 | 8.612 | 8.680 | 1.014–1.028 | win | 1.021 | 1.027 | 0.976 |
| [#80](../l2_80/README.md) | `addmm -> max -> sub -> gelu` | 1024 x 8192 x 8192 | `128,128,16,32,64,4,2` | 3 | 8.415 | 8.633 | 8.749 | 1.013–1.029 | win | 1.021 | 1.026 | 0.979 |
| #84 | `addmm -> native_batch_norm -> mul -> _softmax` | 1024 x 8192 x 8192 | `128,128,16,32,64,4,2` | 10 | 8.635 | 8.767 | 8.874 | 1.000–1.020 | parity | 1.023 | 1.015 | 0.996 |
| #86 | `addmm -> div -> gelu` | 1024 x 8192 x 8192 | `128,128,16,32,64,4,2` | 2 | 8.409 | 8.653 | 8.751 | 1.017–1.031 | win | 1.028 | 1.029 | 0.982 |
<!-- /results -->

## How a chain is built

[problems.py](problems.py) builds each problem from three stage kinds ([stages.py](stages.py)):

| Kind | Source | Registered plan |
|---|---|---|
| `gemm` | the ordered FP32 GEMM `C = X W^T` (`LayoutShape(M, N, K, b_transposed=True)` of #411): each output from +0, one `math.fma` per increasing k | `contraction.ordered_fp32_tiles [BM,BN,BK,WM,WN,LM,blocks]` |
| `flat` | one loop over the flat output index `i < count`: a value chain, one store | `loop.parallelize [grid, 128]`, then `loop.vectorize [4]` (the #75 broadcast stage is not vectorized) |
| `fold` | two output loops `o < outer`, `j < J` and one readonly ordered fold `k < K` over the element `o*P + j*Q + k*S`; an epilogue; one store per output view | `loop.map_output_folds [grid, block]`; the BatchNorm column partials use `loop.map_output_folds_lanes [G, T, 1, C]` |

A *value chain* recomputes, at any flat index `i` of the `[M, N]` GEMM output, the value a stage consumes: the GEMM
word, the Linear bias (`+ bias[i mod N]`), then the Model's elementwise ops in its order, each one strict FP32
operation or selection. GELU is PyTorch's exact form with the declared `fp32-erf-approx/v1` (L1 #26), softmax
uses the declared `fp32-exp-approx/v1` (#343). Recomputing the chain in each stage that needs it costs one read of
the GEMM output per stage and no workspace for the intermediate tensors.

- **Elementwise epilogues** (#9, #12, #40, #53, #63, #68, #76, #86): GEMM, then one flat stage.
- **Row reductions** (#14, #18, #55, #80, and the #75 minimum and #84 softmax rows): a partial fold over 256
  packets of each row (`J = 256`, `K = N/256`, so a block of 256 threads reads each row coalesced), then a final
  fold per row in tiles of 32 rows, with the epilogue (scale, or #80's centering and GELU).
- **Normalizations** (#28 InstanceNorm, #30/#62/#75 GroupNorm, #33/#39/#84 BatchNorm in training mode): two passes
  over the recomputed values, the mean (a sum, then `/ D`) and the biased variance as the mean of squared
  deviations, then `denom = sqrt(var + eps)`, then a flat normalize stage `((v - mean) / denom) * gamma + beta` with
  the rest of the chain. Groups of 16 values are folded directly, one owner per (row, group); longer slices take
  partial and final folds; BatchNorm columns take lane-mapped partials per (32-row chunk, column) and a final fold
  per column, which also computes the running statistics (momentum 0.1, unbiased variance) as separate outputs.

  The one-pass shifted-data form of the L1 norm packages (#288) is not used: here the first value of a slice can be
  far from its mean (up to 15 standard deviations on #28), and the shifted variance then kept about four digits,
  which put #28 at 1.69x the tolerance against eager.

The shared caller ([chain.py](chain.py)) names every allocation (inputs, parameters, workspace, output) and caller
scalar. It is compact: each allocation is a byte pattern plus a 16-byte tail, so the pipeline checker never
materializes the original capacities. Every readable region is initialized at setup; every written view is
separated from every other view of its stage.

## Checks

- **Small modeled checks** (small.py): every problem at small capacities (`[16, 32, 8]`; `[16, 64, 8]`
  for #30; `[16, 512, 8]` for #14, #18 and #55, whose PyTorch-order sums need whole
  256-value steps; tile `[16,32,4,16,32,4,1]`), with the same generators and passes. Five value families
  (Model-like, mixed signs, signed zeros, mixed magnitudes, infinities and NaNs) at complete, zero and partial
  activity: the candidate pipeline equals the ordered original sources under the extracted model, and the
  original sources equal the independent trace ([oracle.py](oracle.py)) over every caller byte, with NaN class
  equivalence only in written FP32 cells. `--native` runs the same callers on GPU 1 with 4096-byte external guards
  at pointer residues 0 and 4. Each problem's records are in its `evidence/`. Under compute-sanitizer memcheck
  (`--launch-timeout 0`), the native small callers of #28, #33, #75, #76, #80 and #84 (every stage kind: flat,
  vectorized flat, folds, lane-mapped folds, broadcast, declared erf and exp) report 0 errors
  (evidence/memcheck.json).
- **Original shape** (run.py), one fresh process per problem and seed, run with `python -I -B` from an
  empty directory: public intake, registered
  schedules, contract-facts emission, fresh replay of every stage and of the pipeline identity in separate
  processes, receipt-bound cubins; then on GPU 1:
  - every workspace and output word against the independent trace: the GEMM by the C++ ordered-FMA oracle of
    #240/#411, later stages by NumPy FP32 arithmetic (one rounding per operation), GELU by the L1 #26 C trace and
    the approximate exp by exp_oracle.c;
  - inputs, parameters and 4096-byte guards unchanged, after validation and after timing;
  - the evaluator's `allclose(Model output, candidate, 1e-4, 1e-4)` against eager PyTorch, the largest error in
    units of that bound, and the same margins of KDSL, eager and compile against a float64 copy of the Model;
  - `kernelbench_l2_common.resident.measure`: 2 rounds of 20 interleaved, shuffled samples per operation after 5
    warm-ups, for the KDSL operator, eager and compile and the CUDA-graph replays of all three; then a
    post-timing recomputation from poisoned workspace and output.
- **Model and inputs** (`kernelbench_l2_common.upstream`, `experiment.device_input`): the pinned file is loaded
  only after its SHA-256 matches the survey table; the weights are built after `set_seed(42)`, as the evaluator
  does; the inputs are `torch.rand` on the device, one generator per row seeded `seed * 2^20 + row` (#28's second
  input uses `seed + 2^20`). The pinned files are not committed (the Level 2 convention).
- **Baselines** (#479): eager and warmed `torch.compile(fullgraph=True)` in the same fresh process, plain
  `torch.compile` on #28. The Model stays in its default training mode with the PyTorch default precision modes
  (`upstream.pinned_modes`): matmul TF32 is off, and every GEMM reference is FP32 SGEMM (#28's InstanceNorm and the
  other norms add no TF32 stage), so no problem has the TF32-reference issue of #15 and #79.

## Numerics

Every stage except GELU and the softmax exponential is exact: the source is the computation, and every pass is an
exact refinement. Against eager PyTorch, the elementwise chains whose GEMM uses the same cuBLAS kernel order are
bitwise equal; reductions and normalizations differ only by summation order and algorithm, and each problem's
README lists the margins against eager and against float64.

The row sums of #14, #18 and #55 follow PyTorch's own CUDA reduction order (`Reduce.cuh` in torch 2.11: one
32 x 16-thread block per row, four accumulators per thread over the vectors `x + 32y + 512t`, the lane combine,
the 32-lane shuffle tree, then the 16-warp tree), as three stages: a partial fold, a `loop.warp_fold_tree` stage
per warp, and a flat tree stage. #14's row sums of a `torch.randn`-weight GEMM are ill-conditioned (eager itself
is 17–22x the tolerance from float64), so an ordinary two-level fold missed `allclose` against eager on seed 731
(1.64x the tolerance). With PyTorch's order all three outputs are bitwise equal to eager.

### Shifted training BatchNorm for #41

`shifted_column_dispatch.GuardedGeluReluTail` is the opt-in materialized-caller entry point for
original #41. Construct it with the original chain and its checked ordered `SourcePipeline`, rows
`16384`, columns `4096`, the destination and an `ExitStack`. Pass `accuracy_tier='loose'` to
select the source-relative `1e-2` output budget. The default tier remains `1e-4`. Both tiers
require a source-relative `1e-4` budget for each running statistic.

Call the tail with FP32 NumPy views `matrix`, `bias`, `gamma`, `beta`, `running_mean` and
`running_var`. The `matrix` holds the GEMM result before bias. The tail copies the input views,
checks every column against the ordered source including GELU and ReLU, and returns the
selected route, output, next state and per-column bounds. Carry the returned running buffers
into the next call and increment the model's batch counter once after each successful call.
A refused enclosure selects ordered execution for that training sequence. To check source or
arithmetic without running a GPU, use `bind_gelu_relu_spec` and `admit_gelu_relu_column` on
the same ordered pipeline and column words.

The separately measured whole RNE graph binds the original producer and the same three
shifted tail stages. Its input scan runs before timing. Original #41 measurement and certification

## Split-TF32 (measured, not accepted)

`run.py --split-grid 216` replaces the GEMM stage by the split-TF32 source of #433 under
`contraction.split_tf32_mma` (a mixed pipeline: the GEMM is a budget stage, the later stages exact). These runs are
measurements only (one run each, before the port to `kernelbench_l2_common`: `torch.manual_seed(42)` before the Model and the CPU inputs; 2 x 10 samples in four scopes): no stage after the GEMM transports its budget yet (the
piecewise-linear transport of #482 would), so no result here is certified.

| # | KDSL ms | faster baseline ms | KDSL vs faster | GEMM vs exact FP32 GEMM (error / bound) | vs eager (error / bound) |
|---|---:|---:|---:|---:|---|
| #9 | 5.137 | 8.868 | 1.705–1.726x | 0.75 | 0.70, passes |
| #40 | 19.573 | 32.280 | 1.613–1.649x | 0.36 | 0.53, passes |
| #53 | 10.488 | 16.492 | 1.544–1.572x | 0.75 | 0.47, passes |
| #76 | — | — | — | 0.75 | 1.17, **fails** `allclose` |
| #28 | — | — | — | 0.75 | 1.45, **fails** `allclose` |

At K = 8192 the plain split GEMM is already 0.75x the tolerance from the exact GEMM, so later ops that amplify it
(a large `torch.randn` bias in #76, a normalization in #28) fail the check; as on L1 #16/#18 these would need the
split-K form (#457). Once the transport of #482 lands, the GEMM chains that pass are 1.5–1.7x wins.

## Survey calibration

The survey (#477) modeled each KDSL GEMM as the cuBLAS kernel time / 0.97 plus one memory pass per later kernel.

- **KDSL time:** the measured KDSL time is 0.961–1.034x the survey's modeled time (median about 0.985x). The
  ordered GEMM was faster than the modeled cuBLAS / 0.97 at 1024 rows, and the extra passes of the normalizations
  (the two-pass statistics read the GEMM output three times) cost about what the model charged.
- **Tiles:** the default 128 x 128 tile does not fit every shape. #68 (128 rows) ran at 0.72x with it and 1.02x
  with 64 x 64; #55 (128 rows, K = 32768) 0.85x and 1.01x with 64 x 128; #53 (2048 rows) 0.95x and about 1.0x
  with 64 x 128.
- **Baselines:** the interleaved in-process eager and compile medians were 1–5% slower than the survey's isolated
  medians, so the measured ratios are higher than the estimates by about that much.
- **Numerics:** the survey treated every exact chain as needing no numerics. Two problems needed more than an exact
  source: #28's one-pass shifted variance lost accuracy (fixed by two passes), and #14's ill-conditioned row sums
  need the reference's own summation order to pass `allclose` against eager.

## Files

| File | Content |
|---|---|
| [stages.py](stages.py) | MLIR generators: value chains, flat stages, folds, epilogues |
| [chain.py](chain.py) | stages, contracts, the compact shared caller and bindings |
| [problems.py](problems.py) | the 19 chains, their tiles and Model parameter bindings |
| schedule.py, replay.py | sessions, the checked pipeline, fresh-process replay |
| [oracle.py](oracle.py), exp_oracle.c | the independent traces |
| small.py | small modeled and native checks |
| run.py | the original-shape harness, on `kernelbench_l2_common` |
| evidence.py, report.py | evidence archiving and the generated READMEs |

## Stable row reduction on Hopper

The opt-in stable row proposal takes a wide GEMM producer and a contiguous
source suffix. The producer keeps its original matrix output. One block per
active row retains the transformed words in shared memory, evaluates the
source maximum and shifted-exponential sum in the original leaf and final
left-fold orders, and publishes either the normalized row or the source
logsumexp epilogue. The checker binds the same transform, every replayed
floating operation and its declared profile, readonly column views, and
the final output. The removed scratch arguments must be private to the
selected stages and separate from live inputs and outputs.

A proposal identifies `producer`, the first `consumer`, `final`, the discarded
caller arguments, grid, leaf width, final row tile, exponential profile, and
source-left-fold order. The compiler admits an independent logsumexp prefix
after an earlier GEMM, as in #45. Every call must cover whole original
final-fold tiles. A caller whose prefix ends within a tile can use the
ordinary staged route. The checker applies the existing finite
normal-or-zero TFloat32 RNE operand contract to the selected producer. The
runner checks the regenerated sigmoid input of #45 between the two products
on every call, including graph replay.

The Rocq proofs cover unique column ownership, the relation between active
source tiles and output rows, dropped scratch liveness, and exact reuse of
the transformed and exponential words in the two original folds. The
two-launch receipt uses the existing RNE contraction budget and the
source-order word relation for the row suffix. Full-model comparison with
eager and warmed PyTorch is a separate device measurement.

On the pinned Vista runtime, build and replay the original fixtures with
`kernelbench_l2_gemm.stable_row_pipeline`. #99, #22 and #64 select producer 0.
#45 selects producer 2. For an offline build, use `--compile-only` and the
Hopper target pins.

```sh
python3 -m bench.problems.kernelbench_l2_gemm.stable_row_pipeline \
  --problem 99 --producer 0 --upstream "$UPSTREAM" --output "$OUT/99"
```

## Reproduce

The shifted training BatchNorm check for #33 and #39 reads an already
materialized FP32 GEMM output. Each statistics leaf visits its input rows once
and accumulates their differences and squared differences from the first
biased, scaled sample. A second kernel combines the partials and publishes the
mean, denominator, and two running-state updates. A continuation uses the
original affine source byte for byte. The checked shape admits 256 to 16,384
rows in multiples of 256 and columns in multiples of 128.

The host check copies caller inputs and state before computing exact-rational
intervals. It requires finite headroom and positive normal variance. The
default `accuracy_tier='tight'` requires a source-relative absolute bound
of `1e-4` for the affine output. Explicit `accuracy_tier='loose'` admits
an affine bound of `1e-2`. Both tiers keep the `1e-4` running-mean and
running-variance bounds across successive calls. On refusal it runs the checked
ordered kernel on the supplied state and keeps that route for the rest of the
sequence. The host copy and rational arithmetic are part of the check.
A separate #39 whole-original
diagnostic forced the shifted tail on both seeds, outside the production
guard, beside the same strict FP32 producer and ordinary tail. It reduced
whole-graph time by about one percent with checked output, running mean,
running variance and counter. The tight offline production-domain proof
refused channel zero on the first seed.
Matched diagnostic receipts

On the captured original #39 strict FP32 producer, the loose certificate
qualified all 4,096 columns in each of the two successive updates. Seed
`20261026` is update 0→1. Seed `20261154` is update 1→2, and the saved
mean and variance from update 1 match all 8,192 recomputed carried words
bitwise. The maximum affine bounds are `2.952051e-4` and `2.900274e-4`.
The mean and variance bounds remain below `1e-4` in both updates. Observed
native affine errors against the ordered source are `9.059906e-6` and
`7.390976e-6`. The certificate took 675 seconds outside timing, on the
two immutable producer outputs and parameter/state snapshots.
Aggregate certificate and carried-state check

On Hopper, exercise both admission routes and consecutive training updates
with `python3 test/native/check_guarded_shifted_batch_norm.py --output "$OUT"`.
Pass `--accuracy-tier loose` to select the loose output bound explicitly.

Fetch the pinned level2 files into a directory of their own (UPSTREAM), as in the survey and #481.

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py && python3 extract/build_public.py --backend native
python3 bench/problems/kernelbench_l2_gemm/small.py --problems 76 --output OUT/small
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_l2_gemm/small.py --problems 76 --output OUT/small --native
PY=<workspace>/alpha-evolve-sparsity/venv/bin/python
cd EMPTY_DIR && CUDA_VISIBLE_DEVICES=1 $PY -I -B KDV/bench/problems/kernelbench_l2_gemm/run.py --problem 76 \
  --upstream UPSTREAM --seed 20261026 --output OUT/76-20261026 --data OUT/data
python3 -m bench.problems.kernelbench_l2_gemm.evidence --problem 76 --runs OUT/76-20261026 OUT/76-20261027 --small OUT/small
python3 -m bench.problems.kernelbench_l2_gemm.report
```

`run.py` needs the PyTorch environment (torch 2.11.0+cu128) and takes `/tmp/kcert-gpu.lock` around every
launch. Put `--data` on NFS: it caches the GEMM oracle outputs, keyed by the input and weight digests.
