# Level 2 TF32 convolution and softmax: #38, #49 and #91

This completes the remaining operators of [#498](https://github.com/ut-infraai/kcert/issues/498),
following the exact convolution/softmax packages in #503. Sources use registered
public passes; the mixed pipeline declares the TF32 convolution relation and
the exact producers of its inputs. Original Models are loaded from pinned
KernelBench revision `423217d9fda91e0c2d67e4a43bf62f96f6d104f1` with hash checks.

## #38 with a constant softmax shift (#542)

**#38 is now at parity, certified to the evaluator's tolerance.** It is above 1.0× in device events (1.030–1.043×) and at
0.980–0.988× in CUDA-graph scope. The configuration is `--problem 38 --phase-staged --grid 323 --pool-block 256
--finish-block 512 --finish-grid 65535 --constant-shift --finish-vectorize`.

| Run | Seed | KDSL ms (events / graph) | Eager ms | Compile ms (events / graph) | Speedup: events / graph | Bound / tolerance | Error / tolerance | Load average |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 20261026 | 5.7190 / 5.6940 | 10.7720 | 5.9182 / 5.6248 | 1.035 / 0.988 | 0.00042937 | 1.4961e-05 | 68.84 |
| 1 | 20261154 | 5.7329 / 5.7098 | 10.7853 | 5.9817 / 5.6264 | 1.043 / 0.985 | 0.00043295 | 1.5437e-05 | 37.68 |
| 2 | 20261026 | 5.7784 / 5.7626 | 10.8068 | 5.9643 / 5.6479 | 1.032 / 0.980 | 0.00042937 | 1.4961e-05 | 22.21 |
| 2 | 20261154 | 5.7385 / 5.7185 | 10.7668 | 5.9116 / 5.6284 | 1.030 / 0.984 | 0.00043295 | 1.5437e-05 | 20.20 |

All four runs held the GPU 1 timing lock on a shared host; the load average at the start of each run is recorded.
The graph-scope ratios (0.980–0.988) are parity by the tracker's rule, not a win.

The speedups are against the faster baseline in each scope, which is compile in all of them. Before this change the
result was 7.23 / 7.26 ms, 0.795 / 0.793× in events and 0.781× in graph ([phase staging](../../../../src/forms/tf32_phase_staged/followup/README.md)).
Every run is a complete original-shape check: all 268,435,456 convolution words within the declared TF32 budget, every
later word bitwise equal to trace.py, full, partial and zero activity, inactive words, inputs, guards,
poisoned graph replay, the output after timing, and the `l2ts38_bounded` certificate. Every output passes
`allclose(1e-4, 1e-4)` against pinned eager (maximum difference 3.5e-11).

**The proof.** The softmax input is clamped to [0,1], so the subtraction can use the constant word 1 instead of the
row maximum. [SpatialPolicy.v](../../../../src/policies/kernelbench_l2_softmax_tf32/SpatialPolicy.v) proves `l2ts38_bounded`. The existing `policy_row_max` needs an attained
maximum only to get `1 <= sum_j exp(x_j - m)`. The new `l2ts_row_bound` replaces it with an upper bound `m` with
`m - x_j <= R` and `1 <= n exp(-R)`. `l2ts_softmax_bounded`, `l2ts_row_close_bounded`, `l2ts_softmax_row_bounded` and
`l2ts_packet_bounded` repeat the existing softmax chain under that premise. `l2ts38_v_unit` proves that the clamped words
lie in [0,1]. `l2ts_unit_row` then gives the premise for `m = 1`, `R = 1` and rows of at least three words
(`exp 1 <= 3`). `l2ts_side_unit` checks the numerical side conditions at `R = 1`. So the carried bound is the existing
one at range 1 instead of 64, with no row-maximum premise. Nothing under `spec/` changes. The eleven new declarations are
in the numerical foundation registry with the same four standard real-number dependencies as `l2ts38_original`. They add
no axioms or hardware hypotheses. As before, the link between the stage text and the word functions is checked on
every original-shape output, not proved from the MLIR text.

**The stages.** `--constant-shift` uses the new chain operation `('exp_minus', 1.0)`, `exp(v - 1)` with the declared
`fp32-exp-approx/v1`, in the partial sum fold and the normalization. It drops the row-maximum partial and final folds and
their workspaces. `--finish-vectorize` adds the registered `loop.vectorize [4]` to the normalization. The default #38
requests are unchanged: their sources, schedules and contracts equal the recorded evidence files. No
compiler or pass source changed.

| Stage | Before (ms) | Now (ms) |
|---|---:|---:|
| pool | 0.40 | 0.40 |
| conv | 3.27 | 3.25 |
| row maximum (partial and final) | 1.00 | removed |
| row sum (partial and final) | 1.04 | 0.85 |
| normalize | 1.61 | 1.32 |

The vectorized normalization moves 2.15 GB in 1.32 ms (1.63 TB/s). The partial sum reads 1.07 GB in 0.82 ms. In
development screens, `loop.unroll_hint` on the partial sum fold made it slower: 0.95 ms at count 4 and 1.00 ms at
count 8. Normalization blocks of 256 and 1024 threads, an uncapped normalization grid, and 512 packets per row were
all within noise of the selected form (screens). The remaining gap to
compile is the convolution, which takes 3.25 ms of the 5.7 ms pipeline.

Small checks for this form: `small.py --problem 38 --constant-shift --finish-vectorize` passes 15 modeled callers
(three value families at full, partial and zero activity, plus the wide and special exact-tail inputs) and fresh replay.
Its 9 native callers pass in plain, memcheck, racecheck and synccheck modes with zero errors or hazards.
Evidence.

## #49 with a register-resident channel tail (#532)

**#49 is now a narrow two-seed win, certified to the evaluator's tolerance.** The configuration is
`--problem 49 --phase-staged --grid 323 --fused --softmax-unroll 64 --stats-block 256`. That is #506's staged
convolution followed by the single combined softmax/sigmoid stage (`fused_channel`), with the existing
`loop.unroll_hint 64` on its maximum and sum folds. No pass or compiler changed. The stage source, and therefore
every word, is the one that the previous combined form already used.

| Run | Seed | KDSL ms | Eager ms | Compile ms | Speedup: events / graph | Bound / tolerance | Error / tolerance |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | 20261026 | 2.3895 | 5.4144 | 2.6844 | 1.123 / 1.0045 | 0.2071 | 0.006019 |
| 1 | 20261154 | 2.3972 | 5.3791 | 2.6107 | 1.089 / 1.0024 | 0.2035 | 0.006117 |
| 2 | 20261026 | 2.3869 | 5.3975 | 2.6665 | 1.117 / 1.0019 | 0.2071 | 0.006019 |
| 2 | 20261154 | 2.4105 | 5.5419 | 2.9972 | 1.243 / 1.0063 | 0.2035 | 0.006117 |

The speedups are against the faster baseline in each scope, which is compile in all of them. Graph-scope medians
(KDSL / compile) are 2.3782 / 2.3890, 2.3818 / 2.3875, 2.3741 / 2.3788 and 2.3726 / 2.3875 ms. The graph margin
is only 0.2–0.6%, so it is a win by the tracker's rule but not by a wide margin. The run 2, seed 20261154 compile
event median (3.00 ms) came from a loaded host (load average 61). Its graph-scope ratio is unaffected. All
four runs held the GPU 1 timing lock, but the host was shared (CPU load average 15–61, recorded per run). Before
this change the result was 3.30 / 3.29 ms, 0.775 / 0.789× in events and 0.736 / 0.735× in graph
([phase staging](../../../../src/forms/tf32_phase_staged/README.md)).

Every run is a complete original-shape check: all 134,217,728 convolution words within the declared TF32 budget,
every output word bitwise equal to trace.py, partial and zero activity, inactive words, inputs,
guards, poisoned graph replay, the output after timing, and the `l2ts49_original` certificate. Every output
passes `allclose(1e-4, 1e-4)` against pinned eager (max difference 6.0e-8).

**Why it is faster.** Without the hint, the combined stage's maximum and sum loops each reload the 64 channel
words of a position, and the 64 unrolled output stores load them a third time. With `loop.unroll_hint 64` on both
folds (`C = 64`, the full trip count), the pinned LLVM pipeline unrolls both loops completely. GVN then merges all
three reads of each word, along with its bias add, shift and exponential. The PTX has 128 global loads per
thread (64 `y` words and 64 bias words) instead of three 64-word passes. It has 64 `sub`, 128 divisions and no
loop branch. The kernel uses 78 registers, with no local memory. Stage time drops from 1.90 ms (the earlier
combined form) and 1.68 ms (the statistics and finish stages together) to 0.80–0.84 ms. The convolution takes
1.62–1.65 ms. The load inspection records the counts.

The block size matters: 256 threads measured 0.80 ms. In development screens, 64 threads took 0.89 ms, 128
took 0.87 ms, 192 took 0.90 ms, 384 took 0.80 ms (no better than 256), 512 took 1.05 ms and 1024 took 1.20 ms (screens). Compile's
fused softmax/sigmoid kernel takes about 0.73 ms. Ours does the same single read and write, plus the proved
`fp32-exp-approx/v1` polynomials and two IEEE divisions per word, whose slow-path branches limit instruction overlap.

Small checks for this form: `small.py --problem 49 --fused --softmax-unroll 64` passes 15 modeled callers (three
value families at full, partial and zero activity, plus the wide and special exact-tail inputs) and fresh replay.
Its 9 native callers pass in plain, memcheck, racecheck and synccheck modes with zero errors or hazards. The small
runner uses the default convolution mapping, because the staged mapping rejects its one-row geometry. The original-shape
runs check the staged convolution. Evidence.

## #49 with volumetric WGMMA phases

The H100/GH200 candidate uses the same eight-phase convolution as #20.
The pinned shape has 32 input and 64 output channels. Each phase has unit
stride after the rewrite, with 32 to 256 terms and rank-5 im2col offsets of
0 or 1. The rounded NDHWC transpose and four weight gathers feed the eight
WGMMA stages. A single finish reads the appropriate phase at each spatial
position and performs the existing channel bias, ordered softmax and sigmoid.

`l2ts49_wgmma_original` in [ChainPolicy.v](../../../../src/policies/kernelbench_l2_softmax_tf32/ChainPolicy.v) carries each
phase's `wp3_phase_word_bound` through bias, softmax and sigmoid. The shared
runner checks the guard-free input premises. With `--full-checks`, it verifies
the packed operands, every phase output's contraction envelope, the phase
placement, and the tail against the independent FP32 word trace. It
evaluates the composed bound at every output and checks activity, replay,
and the comparison with pinned eager.

The GH200 window manifest pairs
the candidate at grid 132 with the existing staged TF32 control for seeds
20261026 and 20261154. Each run records event and CUDA-graph timings against
`torch.compile`. Run the window with the Vista host profile and pinned
KernelBench inputs.

```sh
KCERT_L2_MANIFEST="$PWD/bench/problems/kernelbench_l2_49/gh200_runs.txt" \
  bash study/compiler_requests/h100-pcie-l2/run_l2.sh vista-gh200 "$OUT" w1-p49
```

**The finish's reads (follow-up).** On GH200 (w96-p1) the initial route was correct on both seeds but
0.58× the control. The convolution stages fell from 1.147 ms to about 0.45 ms, but the finish rose from
0.459 ms to 2.382 ms. The control's finish reads `y[(b*64 + k)*P + p]`. A warp's 32 lanes are 32 consecutive
`p` in one row, so each channel word is one fully used 128-byte load. The prior finish read every word through
`wgmma_volume.gather`. For each channel of each pass (maximum, sum and 64 stores), it decomposed the flat index
again and loaded all eight phase planes, then selected one. Per warp and channel that is eight 64-byte loads
(16 sectors) where four sectors are used. The four planes of the other depth parity are never used by the
block. The loads and index arithmetic grew about eightfold.

The finish now uses `wgmma_volume.phase_position` and `select_phase`. The parities and the eight
phase-local addresses are computed once per position. Each channel word is one load
`y_j[(b*64 + k)*plane_j + position_j]` under an `scf.if` tree on the d, h and w parities. A position's 64
channels are all in the same phase. The d and h branches are uniform per warp, and the w branch splits a warp
into two 64-byte reads of consecutive words: four sectors, as in the control. The words, the reduction order
and the stores are unchanged, so `l2ts49_wgmma_original` and the oracles apply as they are. The channel
folds keep their unroll hints. The step check (`framework/SourceStepCheck.v`) now accepts a candidate whose
decoded body equals the checked one. The interpreter comparison has no case for `scf.if`, so it had refused
the hint on any source with a conditional. `--reader gather`
still builds the prior finish byte for byte. The manifest step `wNN-p49b` pairs this finish with the control.

## #91 with overlapping direct phases

The direct pipeline gathers one padded NHWC input and packs four weight views.
Four registered packed row runs produce the stride-two convolution phases.
Each stream runs its phase and ordered inverse-sum fold consecutively. The
parent stream joins all four before the tiled finish. The runner checks
separation of the physical buffers used concurrently. Within the shared
statistics buffer, each phase writes a disjoint slice for every batch.

The inverse-sum folds subtract a common shift of 1 and use the declared A100
FP32 exp and reciprocal-division profiles. The final stage evaluates the
quadratic in softmax probability with two fused multiply-adds. The cubic
remainder applies for probability at most 1/16. The largest checked probability
upper bound was 0.013820. The all-word real-Model bound reached at most 0.216481
times the pinned tolerance.

| Seed | Event ms, direct / eager / compile | Graph ms, direct / eager / compile | Events | Graph |
|---:|---:|---:|---:|---:|
| 20261026 | 4.450304 / 14.647296 / 4.535296 | 4.431872 / 14.529536 / 4.244480 | 1.019098× | 0.957717× |
| 20261154 | 4.440064 / 14.618112 / 4.500992 | 4.419072 / 14.514688 / 4.233216 | 1.013722× | 0.957942× |

Both seeds reach parity on A100 80GB PCIe GPU 0 on h100-host. Each run verifies all
272,646,144 outputs, the complete phase layouts and source budgets, 96 integer
samples per phase, and the statistics and tail envelopes. The concurrent
launcher matches the ordered launch byte for byte for full, partial and zero
activity and passes the poisoned graph replay and post-timing checks. Twelve
compact modeled and twelve native cases pass. Memcheck, racecheck and
synccheck pass. The bound relies on the existing TF32 and FP32 instruction
premises. The rounded input and weight operands contain zero subnormals.
[Proof](../../../../src/policies/kernelbench_l2_91/FastPolicy.v) · Sealed evidence

```sh
python -I -B bench/problems/kernelbench_l2_91/experiment_direct.py \
  --graph-timing --seed "$seed" --upstream "$pinned_level2" --output "$results"
```

Use `bench/problems/kernelbench_l2_91/direct_small.py` for the compact modeled,
native and caller checks.

## Workloads

- [#38](../l2_38/workload.py): ordered eight-term input averages,
  TF32 phase convolution, convolution bias, clamp to [0,1], packetized spatial
  softmax and the learned channel scale. Each 131,072-element spatial row uses
  256 strided packets of 512 elements and an ordered final fold.
- [#49](../l2_49/workload.py): TF32 phase convolution, convolution
  bias, channel softmax over 64 channels and the stable sigmoid.
- [#91](../l2_91/workload.py): TF32 phase convolution, convolution
  bias, channel softmax over 128 channels, learned bias, multiplication by two
  and the stable sigmoid.

## Original-shape confirmations

| L2 | Seed | KDSL ms | Eager ms | Compile ms | Speedup: events / graph | Bound / tolerance | Error / tolerance |
|---|---:|---:|---:|---:|---:|---:|---:|
| 38 | 20261026 | 7.7169 | 10.7602 | 5.7667 | 0.747 / 0.730 | 0.00043013 | 1.4916e-05 |
| 38 | 20261154 | 7.8080 | 10.8247 | 5.9489 | 0.762 / 0.728 | 0.00043372 | 1.5164e-05 |
| 49 | 20261026 | 3.5195 | 5.3509 | 2.5160 | 0.715 / 0.682 | 0.20711 | 0.0060195 |
| 49 | 20261154 | 3.6321 | 5.4318 | 2.5595 | 0.705 / 0.674 | 0.2035 | 0.0061171 |
| 91 | 20261026 | 18.4315 | 14.3954 | 4.2762 | 0.232 / 0.219 | 0.27537 | 0.0054279 |
| 91 | 20261154 | 18.7377 | 14.4676 | 4.4042 | 0.235 / 0.219 | 0.28178 | 0.0050896 |

All three initial results were **below baseline, certified to the evaluator's tolerance**.
Every active word passes the declared stage relation or exact word trace;
every output passes `allclose(atol=1e-4, rtol=1e-4)` against pinned eager.
Both baselines are timed even if compile were to fail that comparison.
The original records summarize both seeds;
the manifest identifies the complete compressed
records, raw samples, construction receipts, stage replays and inspection logs.

All 45 modeled caller comparisons and three fresh replays pass. All 27 native
callers pass in each of plain, memcheck, racecheck and synccheck modes (108
checks), with zero sanitizer errors or race warnings. Nine valid callers are
accepted and seven callers with incomplete producers or inconsistent counts
are rejected. Proof compilation, the exact assumption audits, the zero-admit,
layer and extraction checks, and all 50 local L2 tests pass.

#38's confirmed configuration is `--grid 215 --pool-block 256 --finish-block 512
--finish-grid 65535`; #49 and #91 use their defaults. The capped launch improves
#38 from 0.735x to 0.747x on seed 20261026. #49's combined softmax/sigmoid form
(`--fused --grid 215 --stats-block 64`) passes complete original-shape checks
but measures 0.670x, compared with 0.715x for the split form. Its additional
small modeled checks and fresh replay also pass. The timing trials
retain the launch comparisons. Development timing trials are labelled separately
from the fully checked original-shape confirmations.

The remaining gaps are throughput: #38 spends about 3.8 ms in the convolution
and 3.7 ms in spatial-softmax passes; #49's convolution takes about 1.9 ms and
its softmax/sigmoid stages 1.7 ms; #91's convolution alone takes 15.2-15.5 ms,
against a 4.3-4.4 ms full compiled Model. A different convolution implementation
or a cheaper proved softmax/activation implementation is the next substantive
performance work. These measurements establish the limits of the tested schedules.

## Proof and source links

[ChainPolicy.v](../../../../src/policies/kernelbench_l2_softmax_tf32/ChainPolicy.v) proves `l2ts49_original` and `l2ts91_original`.
It carries `l2t_E0 = tg_exact_factor(K) sum|x w| + 2^-60` through the rounded
bias addition, channel softmax and the remaining operations. Its softmax carry
is `(exp(2D)-1) p + alpha p + beta`, with `D` a common logit envelope and `p`
the real softmax of the computed words. Sigmoid carries one quarter of its
input envelope plus the existing `l2_sigmoid_own` error.

[SpatialPolicy.v](../../../../src/policies/kernelbench_l2_softmax_tf32/SpatialPolicy.v) proves `l2ts_pool_error`, the convolution
input-perturbation bound `l2ts_prepared_conv`, the packet softmax and scale
bounds, and `l2ts38_original`. The pool error is the eight-term sum envelope
divided by eight, plus the division rounding term. Convolution carries that
error as `sum |w| Epool`. Clamping carries a common envelope unchanged.
`l2ts_side_wide` proves the softmax side conditions for positive rows equal to
`J*K`, `J+K <= 1024` and `n <= 262144`; the original shape meets these conditions.

All 36 new declarations have exact dependency sets in the numerical foundation
registry. They add no axioms. The TF32 native refinement uses the existing
explicit device hypothesis. The link between stage text and mathematical word
functions is checked independently on every original-shape output; it is not
proved from MLIR text.

experiment.py checks every convolution word against the
independently evaluated declared TF32 source chain and its per-word budget.
Every later allocation must agree bitwise with trace.py on the
published convolution words (NaNs by class). certificate.py
evaluates the composed bounds against the original real Model in FP64 at
every output, with conservative FP64 evaluation slack. It checks finite small
TF32 inputs, arithmetic headroom, attained row maxima with spread at most 64,
and the packet/pool premises. Every bound must fit `1e-4 + 1e-4 |exact|`.

## Reproduce

```sh
PY=/path/to/torch-enabled/python
$PY bench/problems/kernelbench_l2_softmax_tf32/small.py \
  --problem 38 --output OUT/modeled-38
CUDA_VISIBLE_DEVICES=1 $PY bench/problems/kernelbench_l2_softmax_tf32/small.py \
  --problem 38 --native --output OUT/native-38
CUDA_VISIBLE_DEVICES=1 $PY bench/problems/kernelbench_l2_softmax_tf32/experiment.py \
  --problem 38 --upstream /path/to/pinned/level2 --seed 20261026 \
  --graph-timing --grid 215 --pool-block 256 --finish-block 512 \
  --finish-grid 65535 --output OUT/original-38
```

Repeat for 49 and 91 with their default launch parameters (omit the four launch
options above), and with original-shape seed 20261154. `KCERT_SOURCE_CORE`
may name an isolated public compiler build. Native timing uses physical GPU 1
of the A100 80GB PCIe host under the shared GPU lock. Baselines are pinned
eager and warmed `torch.compile(fullgraph=True)`, each with two rounds of
twenty interleaved samples after five warmups, including CUDA-graph scope.

The small runner compares complete modeled caller bytes with the ordered
source pipeline, independent integer TF32 convolution and FP32 tail traces.
Uniform, zero and rounding-boundary inputs each exercise full, one batch plus
one convolution row, and zero activity. Exact tails also exercise wide inputs,
NaNs and infinities. Fresh-process replay is required. Native runs check the
same finite families, every inactive word, every input and all allocation
guards. The original runner additionally checks graph replay after poisoning
workspaces and checks the output again after timing.

The package also checks scalar coverage: channel softmax activity needs all
of that batch's convolution rows; #38's active pool rows must cover every
active convolution batch, and its spatial statistics cannot exceed active
convolution rows. Counts of the two packet folds and output must agree.
The negative-caller record exercises these boundaries through the public
pipeline checker as well as the full, partial and zero valid callers.
