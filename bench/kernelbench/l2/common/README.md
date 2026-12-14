# KernelBench Level 2 conv chains, class A0 (#481)

This study tracks [issue #481](https://github.com/ut-infraai/kcert/issues/481) of the Level 2 tracker [#479](https://github.com/ut-infraai/kcert/issues/479).
It covers the 8 convolution chains that the survey ([#477](https://github.com/ut-infraai/kcert/issues/477), kernelbench_l2_survey) classifies A0, meaning a pipeline of existing registered passes: #15, #23, #24, #50, #72, #79, #85 and #96.
It is bench-only: no compiler, proof or shared-layer file changed.

## Result

Six problems are repeatable **wins** over the faster of eager and warmed `torch.compile(fullgraph=True)`; compile is the faster baseline on all six.
Two (#15, #79) are stopped: they need new numerics (see [Stopped](#stopped-15-and-79)).

The table gives device-event medians in ms for seeds 20261026 / 20261027, one fresh process per seed.

**Seed note.** These runs predate the tracker's second seed, 20261154, and were not re-timed (user decision,
2026-11-04). Each batch row is generated from `seed·2^20 + b` (see Timing below), so the two seeds share no
input batch; L1's `seed + b` scheme is what made 20261026/20261027 overlap.

| L2 | Chain | Stages | KDSL | eager | compile | ratio | label | survey estimate |
|---|---|---|---|---|---|---|---|---|
| [50](../l2_50/README.md) | ConvT3d → ×s → AvgPool → +b → ×s | 2 | 2.310 / 2.309 | 21.89 / 21.85 | 19.94 / 19.86 | 8.63× / 8.60× | **win**, exact | 15.5× |
| [96](../l2_96/README.md) | ConvT3d → ×0.5 → MaxPool → mean → clamp | 4 | 2.385 / 2.389 | 21.37 / 21.35 | 20.62 / 20.59 | 8.65× / 8.62× | **win**, exact, summation bound 0.022× tol | 15.3× |
| [72](../l2_72/README.md) | ConvT3d → BatchNorm (train) → AvgPool → AvgPool | 7 | 3.334 / 3.327 | 36.53 / 36.46 | 21.90 / 21.78 | 6.57× / 6.55× | **win**, norm bound 0.79× tol | 6.8× |
| [24](../l2_24/README.md) | Conv3d → min(depth) → softmax(C) | 3 | 0.977 / 0.976 | 2.003 / 1.990 | 1.857 / 1.797 | 1.90× / 1.84× | **win**, softmax bound 0.0035× tol (first-order, not certified) | 1.71× |
| [23](../l2_23/README.md) | Conv3d → GroupNorm → mean | 9 | 1.272 / 1.272 | 2.539 / 2.515 | 2.144 / 2.011 | 1.69× / 1.58× | **win**, norm bound 0.24× tol | 1.38× |
| [85](../l2_85/README.md) | Conv2d → GroupNorm → ×s → MaxPool → clamp | 6 | 2.357 / 2.348 | 5.634 / 5.645 | 2.827 / 2.838 | 1.20× / 1.21× | **win**, norm bound 0.20× tol (first-order, not certified) | 0.985× |
| 15 | ConvT3d → BatchNorm → −mean | – | – | 4.015 | 2.549 | – | stopped (class D) | 1.87× |
| 79 | Conv3d → ×m → InstanceNorm → clamp → ×m → max | – | – | 1.499 | 0.809 | – | stopped (class D) | 1.33× |

The baselines of #15 and #79 are the survey's.

- **Checks.** Every original-shape output passes the pinned `allclose(atol=rtol=1e-4)` against the actual eager Model on both seeds (0 violations).
  - Every intermediate and output word of every stage is bitwise equal to an independent device oracle, at full, partial and zero activity.
  - Every input and parameter word is unchanged, every inactive word keeps its poison, and every 4096-byte guard is intact.
- **#85.** Compile's own output fails that allclose against eager: it runs the conv in TF32. It still counts as the baseline (#479).
- **Labels and numerics.**
  - "exact" means every stage is the source's own FP32 arithmetic. Agreement with PyTorch, which sums in other orders, is measured.
  - A "bound" is the checked first-order bound of the stated algorithm against the exact operator, given as its largest ratio to the evaluator's tolerance (see [Numerics](#numerics)). It is a written analysis checked at every output, not a Rocq theorem.

## Method

Each operator is one exact `runtime.compiler.pipeline.SourcePipeline` of registered passes over the caller's unchanged tensors.
The sealed core re-intakes every stage source, replays every schedule and checks the shared allocation table.
[SourcePipeline.v](../../../../src/framework/SourcePipeline.v) proves that every accepted pipeline refines the ordered original sources over complete caller memory.

### Convolution

Every convolution is the strict FP32 source of the Level 1 generators, without its bias, mapped exactly by `contraction.ordered_fp32_conv`.
Neither L1 form takes a bias. The module bias is the first operation of the next stage: `y + bias[c]`, one FP32 addition.

- **Transposed** (#50, #72, #96): the gather source of [kernelbench_conv_transpose_common](../../l1/conv/conv_transpose_common/workload.py) with the phase launch `[8, 32, 16, 512, tiles]`. Its theorem is `source_api_ordered_phase_conv_refinement` (#453).
  - The exact phase template accepts only the grouped row prefix, and these modules have one group.
  - `workload.source(g, rounded=False, grouped=True)` prints that prefix for one group: group 0 for every channel, the same chain as the ungrouped source.
  - This is the only change to an existing file. The option defaults to the old behaviour, so every existing source is byte-identical.
- **Direct** (#23, #24, #85): the strict source of [kernelbench_conv_standard](../../l1/conv/conv_standard/workload.py) with a GEMM tile. Its theorem is `source_api_ordered_tile_conv_refinement` (#434).
  - The tile is `[24, 64, 24, 24, 64, 2, 1]` for the 3→24 Conv3d and `[64, 64, 2, 16, 64, 2, 1]` for #85.

### Later stages

The later stages are generated by this directory and mapped by `loop.map_output_folds(_tiled)`, `index.narrow_readonly` and `loop.unroll_hint`.

- [sources.py](sources.py) `window_pool`: a non-overlapping average or max pool.
  - A per-lane prologue (bias, normalization, scaling) runs before the fold, and an epilogue (division, bias, scale, clamp) after it.
  - Its folds are the L1 #46 / #157 forms: the sum from +0, or PyTorch's NaN-keeping max from −inf.
- [norms.py](norms.py): the shifted-data moments, combine levels and statistics of the L1 InstanceNorm, GroupNorm and BatchNorm studies (#288, #305, #306). Two additions:
  - any owner layout, with the conv bias added in the prologue;
  - an optional sampled shift (`sample_mean`, below).
- [reductions.py](reductions.py):
  - ordered row folds with per-row operands (`torch.min` from +inf, sums);
  - a softmax over a strided axis with one store per element (the multi-store form of `loop.map_output_folds_tiled`), with the declared `fp32-exp-approx/v1` exponential (#343).

Every operation is one nearest-even FP32 operation fixed by the source. No pass changes an operation order.

**GroupNorm shift.**
- The L1 GroupNorm source shifts by the slice's first element. On #85 that shift is an outlier of the multimodal conv output, with `κ = (μ − k)²/S²` up to 12.3, and the first-order bound reached 1.85× the tolerance.
- #23 and #85 therefore shift by the mean of one fixed row of every channel of the slice (`sample_mean`, a stage of its own). That gives `κ ≤ 0.013` on #85 (bound 0.20× the tolerance) and `κ ≤ 0.18` on #23.
- The analysis holds for any shift. #72 keeps the first element, with `κ ≤ 1.31` and a bound of 0.72–0.79×.

### Activity

The partial-activity semantics are as follows:
- Each stage has its own active count in the shared caller (conv rows, norm groups, pool rows, …).
- The checked callers are the full caller, a partial caller and the zero caller.
- On #23 and #24 the partial caller is a consistent prefix of every stage. On #50 and #96 it is one batch plus one row of every stage.
- On #72 and #85 it is the convolution alone on one batch plus one row. A batch or group statistic over a partial batch is not defined.

## Checks

**Original shape** (experiment.py and each package's `experiment.py`). For each seed, in one fresh process:

- **Construction.**
  - Public intake and the registered schedule, with the selected conv kernel checked.
  - A fresh-process replay of the pipeline and of every stage emission.
  - A receipt-bound build, and the pipeline check of the caller at the actual device addresses.
- **Oracles.**
  - The conv words come from the L1 device oracles of the strict chain: exact FP64 product, TwoSum, round-to-odd and one FP32 rounding per term in source order.
  - Every later stage is compared with a torch FP32 trace of its source in source order.
- **Callers.** Each caller is run on poisoned workspaces and outputs. Every active word of every allocation is compared bitwise with its oracle, and every inactive word with the poison. All input and parameter words, the regenerated input and every guard are checked, as is the pinned allclose against eager. The same checks run again after timing.
- **Timing.**
  - 2 rounds × 20 interleaved, shuffled samples per operation, after 5 warmups per round.
  - The operations are the pipeline (one event scope around every stage launch), eager and compile on the same resident input, and every stage alone.
  - Inputs are `torch.rand` with one generator per batch, seeded `seed·2^20 + b`.
    - L1's `seed + b` made the two seeds share all but one batch.

**Small modeled callers** (checks.py, each package's `run.py`):
- Original-shape admission and the pipeline check at full, partial and zero activity.
- At a small shape with the same stage forms, three value families for each package:
  - uniform;
  - a large offset or wide weights;
  - NaN and infinities.
- Each runs through the modeled candidate and the ordered original sources, which must be byte-equal, and is compared with an independent oracle. That oracle is the integer-rational L1 conv oracle followed by the NumPy or CPU-torch stage traces.
- A fresh-process replay.

**Sanitizers** (sanitize.py): compute-sanitizer memcheck, racecheck and synccheck report 0 errors / 0 hazards on every pipeline. Each ran at its original shape with 2 batches, at full, partial and zero activity, with `--launch-timeout 0`.

## Numerics

- **Exact chains** (#50, and #96 up to its mean): every word equals the source's own FP32 chain.
  - On #50, 97.9% of the outputs are bitwise equal to eager; cuDNN's FP32 dgrad engine sums in another order. The largest difference is 2.4e-7.
- **Means and sums** (#96, #23): `|out − exact| ≤ γ_L mean|v| + u|out|` against the exact mean of the summed words, with `L` the rounded additions on a path (#96: 496).
- **Batch/GroupNorm** (#72, #85, #23): the first-order bound of the L1 InstanceNorm/GroupNorm/BatchNorm studies, with `L' = L + 2` for the two inexact divisions by D. The terms are:
  - `γ_{L'+1} √(1+κ) + u|μ|/S + |y| (1.5 γ_{L'+4} (1+κ) + 3.5u)`;
  - the affine roundings;
  - for the pools, the 8-term sums. The bound is affine in |y|, so it is carried at the window's exact mean |y|.
  - For max pools: the largest bound among the elements that can reach the maximum. The clamp is 1-Lipschitz and exact beyond the bound.
- **Softmax** (#24): `|Y − y| ≤ 4e-6 y + 3e-8` against the exact softmax of the minimum's words.
  - It counts one declared exponential (relative 2^-20, `fp32_exp_approx_finite_accuracy`) per term and per output, 23 additions of nonnegative terms, one division, and the subtraction roundings telescoped as in L1 #365.
  - The device trace of the exponential is checked bitwise against `test/compiler/fp32_approx_fixtures.exp_trace` on the fixture cases.
- **TF32 eager references** (#23, #24): this pipeline's convolution is exact FP32, while the pinned eager convolution is TF32. The outputs still pass the pinned allclose against the TF32 eager output:
  - #24: largest difference 3.2e-5;
  - #23: largest difference 4.7e-8; its output, a mean of normalized values, is about 1e-8.

  This agreement is a measurement, not a bound.

## Stopped: #15 and #79

tf32_probe.py runs each pinned model (seed 42) with the PyTorch defaults and with `cudnn.allow_tf32=False` (evidence/fp32-vs-pinned-probe.json).

On #15 and #79 the eager convolution is TF32, and an FP32 convolution **fails** the pinned allclose against it:
- #15: 32.1M of 63.0M outputs, up to 30× the tolerance;
- #79: 0.46M of 1.6M outputs, up to 25× the tolerance.

The normalization after the conv (BatchNorm, InstanceNorm) rescales the TF32 error to O(1) values. So an exact FP32 conv cannot pass, and a TF32 conv stage followed by a normalization needs a perturbation lemma through that normalization: class D, issue #482. They were not packaged.

The other six pass this probe, at most 0.26× the tolerance (#24).

## Calibration against the survey

| L2 | survey KDSL estimate (ms) | measured (ms) | where the estimate was off |
|---|---|---|---|
| 50 | 1.27 | 2.31 | The phase conv takes 1.62 ms against the modelled 0.61 ms, which was the store-bound time of the 1 GB output. The pool (0.70 ms) matches. |
| 96 | 1.35 | 2.39 | The same conv. Pool and mean take 0.81 ms (0.74 ms modelled). |
| 72 | 3.19 | 3.33 | The conv is 1.08 ms slower than modelled, and the statistics and pools are 0.9 ms faster. |
| 85 | 2.84 | 2.35 | The conv takes 1.52 ms (1.59 modelled). The statistics and pool take 0.83 ms against 1.25 modelled: moments and pool each read the output once at 1.4 TB/s, and the combine stages are small. |
| 24 | 1.01 | 0.98 | Close. The conv takes 0.78 ms (0.84 modelled). |
| 23 | 1.42 | 1.27 | The conv takes 0.77 ms. |
| 15, 79 | 1.36, 0.61 | – | Wrong class. The survey assumed that an exact FP32 conv passes against a TF32 reference. For a norm-led chain it does not. |

The survey's "exact FP32 conv (rate estimate)" assumption also holds for #23 and #24, but only because their outputs compress the conv error: a mean of normalized values, and a min followed by a softmax.

## Proved bounds per profile

The trusted-base acceptance of experiment.py and of the GEMM family runner skips the pinned allclose against eager only when the problem's proved bound is at most the evaluator tolerance `1e-4 + 1e-4*|exact|`. [proved_bounds.json](proved_bounds.json) (schema `kcert.l2-proved-bounds/v2`) holds one table per target profile. The runners read the table of the active profile (`bench.common.target.PROFILE`, set by `KCERT_PROFILE`). A problem without a value is uncertified on that profile, and so is every problem of a profile without a table; the eager check then runs.

- **`a100@v0`** is the 2026-11-12 copy of the correctness column of [KERNELBENCH_RESULTS](../../../../docs/KERNELBENCH_RESULTS.md), unchanged: 0 for exact, 1 for certified to the tolerance, otherwise the bound's multiple of the tolerance, or null.
- **`h100@v0`** is derived by derive_bounds.py from the compiler's `h100@v0` descriptions of each problem, recorded in evidence/proved-bounds/descriptions.json. Its output is evidence/proved-bounds/derive_bounds.txt. Run without arguments, the script fails if the table differs from the derivation.
  - **The 21 exact problems** keep 0. The `h100@v0` compile reports every stage at the `exact` policy, in an exact pipeline (`kcert.exact-source-pipeline/v1`) with no budget relation.
  - **The 14 certified problems with no TF32 stage** keep 1 (#6, #13, #23, #42, #44, #53, #58, #65, #72, #80, #82, #86, #89, #99). Every `h100@v0` stage is `exact`. Their bounds are theorems about the exact FP32 sources, and those statements have no profile parameter.
  - **The 5 certified problems with TF32 stages** are recomputed with the H100 envelope. On `h100@v0` the compiler reports each TF32 stage at its `_at h100_mma_tf32_envelope_parameters` stage theorem, with 11 rounding allowances per `mma.sync` instruction (10 on `a100@v0`). The package bounds are stated at the A100 envelope. Their TF32 term is the accumulation budget `gamma_23(A * steps)`, in `tg_exact_factor` (phase and direct convolutions) and in `stp_alpha`/`stp_beta` (the split GEMM). At 11 allowances that term grows by at most `rho = 1.10003` (1.10010 for the split GEMM's three instructions per step), taken at the theorems' 4096-term limit. The script scales the larger recorded A100 multiple by `rho` for a bound linear in the term. For a softmax carry `expm1(2D) p` it uses `expm1(2 rho D)/expm1(2D)` instead. It then adds a margin for the H100 run's own output words, which differ from the A100 words that the multiple was evaluated at. For the softmax probabilities this margin is `exp(2 (1 + rho) D)`.

| Problem | Theorem | A100 multiple | `h100@v0` |
|---|---|---:|---:|
| #36 | `l2pg36_aligned_original` (linear) | 0.006686 | 0.01471 |
| #38 | `l2ts38_bounded` (softmax, D ≤ 0.0043) | 0.000433 | 0.0004852 |
| #49 | `l2ts49_original` (softmax, D ≤ 0.0048) | 0.2071 | 0.2327 |
| #91 | direct-phase certificate (softmax, D ≤ 0.0047) | 0.2165 | 0.2431 |
| #66 | `l266` chain over `stp_splitk_bound` (softmax, E ≤ 0.294) | 0.8460 | null |

#66 is the one certified problem that runs the eager check on `h100@v0`. Its row error E is not recorded. Its cap from the Model's input and initialization ranges (|x| < 1, |w|, |b| ≤ 1/128) is 0.294. At that cap the H100 multiple is bounded only by 3.3, so its value is null. Its runner also refuses any GPU other than the A100 (see h100-l2-sweep).

- **Every other problem** has an `a100@v0` value above 1 or null. Its value carries over to `h100@v0` unchanged and is not re-derived. The eager check runs for it on both profiles, so the value does not affect the gate. The values above 1 are A100 bounds and are not restated for H100.

The table holds evaluations at the recorded seeds, as before. The `h100@v0` values bound the H100 evaluation at those seeds; they are not an H100 measurement.

## Files

| File | Content |
|---|---|
| [pipeline.py](pipeline.py) | Allocations, stages, contracts, the shared caller and the sessions of one operator |
| [convs.py](convs.py) | The exact conv stages and their integer-rational oracles |
| [sources.py](sources.py), [norms.py](norms.py), [reductions.py](reductions.py) | Stage source generators |
| [exp_approx.py](exp_approx.py) | The device trace of `fp32-exp-approx/v1` |
| [construct.py](construct.py) | Construction, fresh-process replay and the receipt-bound build |
| resident.py | Verified stage cubins on resident torch buffers, and matched device-event timing |
| experiment.py | The original-shape runner shared by the packages |
| [proved_bounds.json](proved_bounds.json), derive_bounds.py | The proved bounds of the trusted-base gate per target profile, and the `h100@v0` derivation |
| checks.py, small.py | The small modeled checks |
| admit.py, sweep.py, sanitize.py | Admission, development screens and sanitizer drivers |
| [upstream.py](upstream.py) | Loads a pinned problem file after checking its SHA-256 against the survey table |
| collect.py | Copies a run's records into the packages' `evidence/` |

## Reproduce

Fetch the pinned files into a directory of their own, as in the survey, and check them against upstream_sha256.txt. `upstream.load` refuses any file whose hash differs.

Then, on a100-host:

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py && python3 extract/build_public.py --backend native
PY=<workspace>/alpha-evolve-sparsity/venv/bin/python
# CPU: admission, small modeled callers, replay (one package)
CUDA_VISIBLE_DEVICES= $PY -I -B bench/problems/kernelbench_l2_72/run.py --output OUT/72-checks
# GPU 1: original shape, one fresh process per seed (takes /tmp/kcert-gpu.lock itself)
cd EMPTY_DIR && CUDA_VISIBLE_DEVICES=1 $PY -I -B KDV/bench/problems/kernelbench_l2_72/experiment.py \
  --upstream UPSTREAM_DIR --output OUT/72 --seed 20261026
python3 bench/problems/kernelbench_l2_common/collect.py --out OUT
PYTHONPATH=. python3 -m unittest discover -s test/local -p test_l2_conv_packages.py
```
