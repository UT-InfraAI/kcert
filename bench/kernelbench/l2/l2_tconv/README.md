# KernelBench L2 transposed-conv chains with the TF32 phase plan (#496)

This package tracks [#496](https://github.com/ut-infraai/kcert/issues/496) in the [Level 2 campaign](https://github.com/ut-infraai/kcert/issues/479). It covers the seven class-A1 problems that #485 stopped on a TF32 strided transposed convolution: #2, #20, #26, #44, #74, #78 and #100.

**Results after review: #44 has a new approximately 11× win, certified to the evaluator’s tolerance. #74 remains a win, certified to a proved bound.** #26 and #78 fell below parity on CUDA graphs in the 2026-11-12 audit and returned to parity with [four-slot phase staging](#26-and-78-on-four-slot-phase-staging). The remaining problems retain the phase-convolution path; the initial results below and [Speed](#speed) describe its limits.

**Current labels (November 5).** Later work supersedes some of the tables below:

| L2 | Current result | Label | Where |
|---|---|---|---|
| 20 | 1.074 / 1.080 events, 1.027 / 1.025 graph | **win**, certified to a proved bound (72.7×) | [four-slot phase staging](../../../../src/forms/tf32_phase_staged/README.md) (#506) |
| 2 | 1.103 / 1.085 events, 1.062 / 1.061 graph | **win**, certified to a proved bound (37.5×) | [aligned #16 row-run pipeline](../l2_phase_activations/README.md#2-on-the-aligned-16-pipeline-531) (#531); this package's phase mapping remains for comparison |
| 100 | 1.138 / 1.152 events, 1.116 / 1.116 graph | **win**, certified to a proved bound (14.6×) | [eight-phase row runs](#100-on-eight-phase-row-runs-541) (#541); the phase mapping below remains for comparison |
| 74 | 1.823 / 1.840 events in the November 3 confirmation | **win**, certified to a proved bound (31×) | original-grid manifest |
| 26 | 1.126 / 1.115 events, 1.052 / 1.046 graph | **win**, certified to a proved bound (23×) | [fused epilogue, grid 215](#26-with-the-epilogue-fused-into-the-phase-kernel) |
| 78 | 0.979 / 0.982 events, 0.956 / 0.955 graph | **parity**, certified to a proved bound (276×) | [phase staging, grid 1295](#26-and-78-on-four-slot-phase-staging) |
| 44 | as above | **win**, certified to the evaluator's tolerance | this package |

## #100 on eight-phase row runs (#541)

[rowrun100.py](rowrun100.py) replaces #100's phase-kernel convolution with eight checked row-run TF32
convolutions (`contraction.tf32_mma`, `tr_classb`), one per output phase `(pd, ph, pw)`. With stride 2 and
padding 1, output `2q + r` on each axis reads input `q + k`, `k <= r`, at tap `(1 + r + k) mod 3`. Each
phase is therefore a valid unit-stride convolution without zero slots, and OC = 128 needs no width pairing.

- `transpose`: the exact NCDHW to NDHWC gather. The even-depth phases read it directly as 384 images of
  48 x 48 x 64.
- `pack_x`: each odd output depth `q` packs input planes `q` and `q + 1` as 128 channels (368 images).
- `pack_w<K>`: the KRSC weight views. There is one flat stage per view size, because a parallel loop stores
  at its own index.
- `run<pd><ph><pw>`: 128 output channels, `64 (1 + pd)` input channels and a `(1 + ph) x (1 + pw)` window,
  at grid 216. The terms run from 64 to 512.
- `out`: an exact output-fold gather (`loop.map_output_folds_tiled`, 1820 x 256 x 36, static launch). Owner
  `(b*OC + c, h*OW + w)` folds the bias term, then stores its 47 depth slots. Eight slots load before they
  store. The height and width phases are owner values and the depth phase is a slot constant. Each
  unselected workspace load reads word 0 (the address times a 0/1 indicator). The odd-phase quotient is
  `(o * 127) / 256`, which equals `(o - 1) / 2` at odd `o` and stays in range at every `o`, so no
  non-power-of-two division bounds the addresses.

The mixed-pipeline producer rule (`pipeline_producer_checkb`) requires each row run's input to be last
bound by an exact stage. The runs therefore go in four slots of one even-depth and one odd-depth run. Each
later slot follows a weight stage that also binds both inputs read-only and does not use them. The pipeline
has fifteen stages. No pass, printer, compiler request or specification changed.

| Seed | Events ms, KDSL / faster | Events speedup | Graph ms, KDSL / faster | Graph speedup | Bound / tol | Real error / tol |
|---|---:|---:|---:|---:|---:|---:|
| 20261026 | 13.630 / 15.509 | 1.138× | 13.618 / 15.197 | 1.116× | 14.575 | 0.909 |
| 20261154 | 13.597 / 15.661 | 1.152× | 13.616 / 15.191 | 1.116× | 14.317 | 0.898 |

The faster baseline is warmed `torch.compile(fullgraph=True)` in both scopes; eager takes about 24.1 ms.
Each seed runs in a fresh process on physical GPU 1 (PyTorch 2.11.0+cu128, cuDNN 9.19), with two rounds of
20 interleaved samples. The host load averages were 21 to 42 (shared host; the GPU was held under the
timing lock).

| Stage (events, ms, seed 20261026) | transpose | pack_x | weights (4) | runs, width 48 (4) | runs, width 47 (4) | gather | complete |
|---|---:|---:|---:|---:|---:|---:|---:|
| #100 row runs | 0.300 | 0.451 | 0.116 | 2.908 | 5.234 | 4.897 | 13.630 |
| #100 phase kernel (grid 431, below) | | | | | | | ≈ 53 |

**Ceiling.** The gather reads 3.47 GB of phase words and writes 3.47 GB of output in 4.90 ms, which is
1.42 TB/s. The original flat epilogue, which does no gathering, reaches 1.62 TB/s. Earlier gather forms were
slower:
- a flat gather with 64-bit index decomposition: 14.2 ms, ALU-bound;
- 95 height slots per (batch, channel, depth) row: 8.7 ms.

The four width-47 runs store word by word (`tr_vec` = 1) and cost 1.8x the matching width-48 runs. Padding
their input would need further input views, and the pipeline is already at fifteen of its sixteen stages.

**Label: win, certified to a proved bound (14.6× the tolerance).** The measured real-Model error is at
most 0.91× the tolerance. Every output passes pinned eager allclose; the maximum absolute difference is 4.5e-7.
- [RowRunPolicy.v](../../../../src/policies/kernelbench_l2_tconv/RowRunPolicy.v) proves the layout facts:
  - `l2r100_phase_terms`: the three-axis phase/tap reindexing, with no zero slots;
  - `l2r100_packed_channels`, `l2r100_pack_index` and `l2r100_packed_plane`: the depth pack;
  - `l2r100_weight_tap`: the weight taps;
  - `l2r100_gather_index` and `l2r100_axis_split`: the gather addresses.
- `l2r100_original` composes the direct envelope `tg_published_exact` with the #100 word chain `l2t_out100`
  (`l2r100_tail`: bias add, torch.clamp(min=-1) and the division by 2).
- rowrun_validation.py evaluates the bound at all 868,710,400 outputs, with each
  output's phase term factor (64 to 512 terms).
- The 14 new declarations have their exact assumption sets; no axiom or hardware hypothesis is added.

Both original runs check:
- every layout word, bitwise;
- every phase word against the declared ordered TF32 source budget (at most 0.040 of the limit), plus 96
  exact integer samples per phase;
- the gather, bitwise against a device mirror of the #100 chain on the published phase words;
- full, partial (one batch plus one channel) and zero activity, inputs, guards and inactive words;
- poisoned graph replay, and validation after timing.

The compact checks (rowrun_small.py):
- 12 modeled callers (uniform, zero, rounding and special words at three activities). The candidate bytes
  equal the ordered original sources, and the fixture replays in a fresh process.
- 12 native callers with 128 output channels under plain, memcheck, racecheck and synccheck.
- Admission accepts 4 original-capacity callers and refuses 10 invalid ones.

The manifest binds the sources, build, raw records, construction receipt
and logs. Development screens are stored separately as `evidence/rowrun-100-screens.json`.

Reproduce (one fresh process per seed):

```sh
CUDA_VISIBLE_DEVICES=1 $PY bench/problems/kernelbench_l2_tconv/experiment.py --problem 100 --rowrun --seed 20261026 \
    --graph-timing --upstream bench/problems/kernelbench_l2_tconv/upstream --output OUT/100 --label l2-100-rowrun
CUDA_VISIBLE_DEVICES= $PY bench/problems/kernelbench_l2_tconv/rowrun_small.py --output OUT/modeled
CUDA_VISIBLE_DEVICES=1 $PY bench/problems/kernelbench_l2_tconv/rowrun_small.py --output OUT/native --native
$PY bench/problems/kernelbench_l2_tconv/rowrun_small.py --output OUT/callers --callers
```

## Boundary-corrected #44 win (November 3)

[mean44.py](mean44.py) computes the global mean without materializing the 512 MiB convolution output.
For each input channel it forms four input statistics: the plane sum, first-row sum, first-column sum and
upper-left value. The corresponding weight coefficients are the nine-tap sum, minus the top-row sum, minus
the left-column sum, and the upper-left weight. Their ordered FP32 dot is divided by the output area, then
adds the convolution bias, multiplies by 0.5 and divides by 1 in the original second mean.

The boundary corrections matter: stride 2, padding 1 and output padding 1 drop input row 0 for kernel row 0
and input column 0 for kernel column 0. [Mean44Policy.v](../../../../src/policies/kernelbench_l2_tconv/Mean44Policy.v) proves the full scatter-convolution
identity (`m44_model_identity`), the flattened four-vector identity (`m44_vector_identity`) and the end-to-end
FP32 error bound (`m44_original_error`). It includes the ordered FMA dot, packet sums, masked coefficient
folds and exact finite negation. All 39 declarations are registered with their exact reviewed dependencies.

| Seed | KDSL ms | eager ms | compile ms | speedup vs faster | proved bound / tol | measured error / tol |
|---|---:|---:|---:|---:|---:|---:|
| 20261026 | 0.126976 | 3.269 | 1.388 | 10.927× | 0.07323 | 0.0004991 |
| 20261154 | 0.130048 | 3.297 | 1.549 | 11.913× | 0.07323 | 0.0004031 |

**Label: win, certified to the evaluator’s tolerance.** Both fresh original-shape runs pass all stage traces,
full/partial/zero caller checks, eager allclose, input and guard checks, and post-timing validation.
mean44_experiment.py evaluates every numerical premise and the bound at every output.
The largest bound is below 0.074 of `1e-4 + 1e-4 |exact|`. The numerical premise is finite caller inputs in
[0,2] (the original inputs are uniform [0,1)); the real identity itself has no sign or magnitude restriction.
The stage-source-to-word link is checked bitwise, as with the other chain certificates, rather than proved
from the MLIR text. The hash-bound records retain both complete runs.

Directly checked graph replays on both seeds give device ratios 10.904 / 11.045 and graph ratios
11.509 / 11.528. Every KDSL workspace and output is poisoned before replay and compared against the stage
oracles; the captured eager and compiled outputs are also checked against pinned eager. All checks and
certificates pass. These runs and the earlier graph measurements are linked from the same manifest.

The five stages use registered schedules only: two input folds, a coefficient fold, an ordered FP32 tiled
GEMM, and a parallel elementwise finish. mean44_checks.py supplies separate modeled and
native checks of uniform, zero and special-value callers at full, partial and zero activity. All nine modeled
comparisons and fresh replay pass; the candidate equals the ordered sources and an independent scalar
NumPy/libc-FMA trace. The compact fixture and its
three clean sanitizer logs are retained. The original
phase-convolution #44 runner remains available as a comparison; its results below are historical.

```sh
PY=<workspace>/alpha-evolve-sparsity/venv/bin/python
CUDA_VISIBLE_DEVICES=1 $PY bench/problems/kernelbench_l2_tconv/mean44_experiment.py \
  --upstream bench/problems/kernelbench_l2_tconv/upstream --seed 20261026 --output OUT/mean44
$PY bench/problems/kernelbench_l2_tconv/mean44_checks.py --output OUT/mean44-modeled
CUDA_VISIBLE_DEVICES=1 $PY bench/problems/kernelbench_l2_tconv/mean44_checks.py --native --output OUT/mean44-native
```

## #26 and #78 on four-slot phase staging

The 2026-11-12 audit measured CUDA-graph replay for #26 and #78 for the first time: 0.921–0.926× and 0.938–0.942× against warmed
`torch.compile`, below parity. Both stage-1 convolutions accept the registered `contraction.tf32_phase_staged [grid]` request
([forms/tf32_phase_staged](../../../../src/forms/tf32_phase_staged/README.md)), as #20 does. Only the stage-1 request and grid change; the
source, caller, numerical relation and later stages are unchanged.

A one-seed screen (seed 20261026, two rounds) swept grids of 108·k − 1 blocks:

| L2 | grid | conv ms | graph ratio |
|---|---:|---:|---:|
| 26 | 215 / **323** / 431 / 539 / 647 | 3.303 / **3.194** / 3.350 / 3.295 / 3.220 | 0.961 / **0.984** / 0.954 / 0.969 / 0.980 |
| 78 | 323 / 647 / 863 / 971 / 1079 / **1295** / 1727 / 2159 | 14.151 / 14.033 / 14.042 / 13.995 / 14.083 / **13.969** / 14.043 / 14.137 | 0.944 / 0.954 / 0.958 / 0.960 / 0.956 / **0.963** / 0.959 / 0.954 |

Confirmation on seeds 20261026 / 20261154, three rounds each, h100-host GPU 1 (A100 80GB PCIe), current sealed compiler:

| L2 | grid | KDSL graph ms | compile graph ms | events ratio | graph ratio |
|---|---:|---:|---:|---:|---:|
| 26 | 323 | 5.103 / 5.132 | 5.001 / 5.013 | 1.044 / 1.046 | 0.980 / 0.977 |
| 78 | 1295 | 14.727 / 14.808 | 14.077 / 14.139 | 0.979 / 0.982 | 0.956 / 0.955 |

Both are **parity** in every seed and scope; #78's margin is about 0.5%. The runs used the trusted-base policy of
kernelbench_l2_common/experiment.py: both proved bounds exceed the evaluator tolerance,
so each seed's acceptance compared every output with pinned eager (0 violations), and the captured graph reproduced the direct
launch's output words. #26's epilogue (1.92 ms) runs at close to memory bandwidth; a larger gain would need the epilogue fused
into the convolution.

```
PY=<workspace>/alpha-evolve-sparsity/venv/bin/python
$PY bench/problems/kernelbench_l2_tconv/experiment.py --problem 26 --phase-staged --conv-grid 323 --graph-timing --rounds 3 \
    --upstream bench/problems/kernelbench_l2_tconv/upstream --seed SEED --output OUT/26
$PY bench/problems/kernelbench_l2_tconv/experiment.py --problem 78 --phase-staged --conv-grid 1295 --graph-timing --rounds 3 \
    --upstream bench/problems/kernelbench_l2_tconv/upstream --seed SEED --output OUT/78
```

## #26 with the epilogue fused into the phase kernel

`--fused` builds one budget stage: the TF32 phase convolution whose source carries #26's epilogue
(`+ b0[c]`, `+ add[i]`, hardswish, `* v`) before its single store
([fused.py](fused.py), [`contraction.tf32_phase_epilogue`](../../../../src/forms/tf32_phase_epilogue/README.md)).
The kernel prints the epilogue at its output stores, so there is no `y` workspace and no separate
epilogue launch. The stage's relation is `tf32-phase-epilogue-output-budget/v1` (`tqe_mixed_stage_sound`):
the published words are the epilogue of words within `tq_output_budget` of the source chain, exactly the
unfused pipeline's relation, so [ChainPolicy.v](../../../../src/policies/kernelbench_l2_tconv/ChainPolicy.v) bounds the fused output too (23× the tolerance).

Each store pass of the kernel prepares the epilogue of all its outputs (indices guarded to 0 when
inactive) before the guarded stores. Printing each output's loads under its own guard costs 8.5 ms:
every load then waits on its own basic block.

| Seed | Fused events | Eager | `torch.compile` | Ratio | Fused graph | `torch.compile` graph | Ratio | allclose vs eager |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| 20261026 | 4.774 | 9.769 | 5.376 | 1.126× | 4.736 | 4.980 | 1.052× | 0 violations (max 1.07e-6) |
| 20261154 | 4.789 | 9.755 | 5.338 | 1.115× | 4.760 | 4.977 | 1.046× | 0 violations (max 1.19e-6) |

Device-event and CUDA-graph medians in ms, 3 rounds, A100 80GB PCIe, physical GPU 0 (GPU 1 was in use
by another job). Kernel alone on the same GPU: fused 4.68 ms, against 3.26 ms (staged conv, grid 323) +
1.90 ms (epilogue) unfused. A grid screen gave 215 / 323 / 431 / 647 → 4.68 / 5.19 / 4.77 / 4.75 ms.
check_tf32_phase_epilogue_api.py checks that the fused
words equal the epilogue of the unfused kernel's words bit for bit.

```
PY=<workspace>/alpha-evolve-sparsity/venv/bin/python
CUDA_VISIBLE_DEVICES=0 KCERT_BENCH_LOCK=/tmp/kcert-gpu.lock \
$PY bench/problems/kernelbench_l2_tconv/experiment.py --problem 26 --fused --conv-grid 215 --graph-timing --rounds 3 \
    --upstream bench/problems/kernelbench_l2_tconv/upstream --seed SEED --output OUT/26
```

## Faster phase grids (November 3)

The registered grid sweep tested 107, 215, 323 and 431 blocks for the five remaining phase-convolution losses.
The selected defaults reduce complete-operator latency by roughly 10–22% compared with the independent
pre-tuning confirmations. Every promoted schedule passes full/partial/zero activity, every stage oracle,
eager allclose, the numerical certificate, inputs and guards, fresh replay and post-timing checks on both seeds.

| L2 | grid | KDSL ms | eager ms | compile ms | ratio (device) | ratio (graph) | label |
|---|---:|---:|---:|---:|---:|---:|---|
| 2 | 215 | 11.718 / 11.794 | 23.174 / 23.196 | 7.926 / 7.926 | 0.676 / 0.672 | — | below |
| 20 | 215 | 2.478 / 2.492 | 6.667 / 6.643 | 2.542 / 2.432 | 1.026 / 0.976 | 0.934 / 0.929 | below |
| 26 | 215 | 5.480 / 5.482 | 9.742 / 9.937 | 5.308 / 5.644 | 0.969 / 1.030 | — | parity |
| 78 | 431 | 15.248 / 15.284 | 14.986 / 14.970 | 14.609 / 14.604 | 0.958 / 0.956 | — | parity |
| 100 | 431 | 52.008 / 51.930 | 23.877 / 23.873 | 15.354 / 15.309 | 0.295 / 0.295 | — | below |

Numbers are seed 20261026 / 20261154, with the faster baseline selected separately in each scope. **#20
remained below on these grids** (it is now a win through #506; see the current labels above): the early device-event advantage does not repeat in every run, and graph replay is below
baseline on both seeds. The
other four also fail to beat the faster baseline on every seed. #26 and #78 qualify as **parity** because
each measured ratio is at least the campaign threshold of 0.95; #2 and #100 remain below. No result is
relabeled a win merely for reaching parity.
The hash-bound full runs and grid surveys retain every sample and setting.
The original defaults and all seven problems' independent pre-tuning confirmations remain in
the original-grid manifest.

Use `--graph-timing` on either original-shape runner to add matched CUDA-graph replay. Every captured operator
uses the same resident inputs and the complete pipeline; setup and capture are excluded from all timings.

## Initial phase-convolution results (October 31)

| L2 | Chain | KDSL | eager | compile | KDSL / faster | allclose vs eager | Proved bound / tol | Measured err / tol | Label |
|---|---|---:|---:|---:|---:|---|---:|---:|---|
| 74 | maxpool2(leaky(leaky(conv + b0) · m)) | 1.025 / 1.025 | 2.918 / 2.919 | 1.908 / 1.913 | 1.86 / 1.87 | 0 (max 3.3e-7) | 31 | 2.1 | **win**, certified to a proved bound (31× the tolerance) |
| 20 | ((o + bias) + o) · o + o | 3.063 / 3.077 | 6.610 / 6.606 | 2.404 / 2.405 | 0.79 / 0.78 | 0 (max 1.7e-6) | 73 | 3.8 | below; certified to a proved bound (73×) |
| 26 | v · hardswish(v), v = conv + b0 + add | 6.593 / 6.593 | 9.624 / 9.627 | 5.091 / 5.094 | 0.77 / 0.77 | 0 (max 1.2e-6) | 23 | 1.7 | below; certified to a proved bound (23×) |
| 2 | clamp(clamp(conv + b0 + bias) · 2) / 2 | 13.108 / 13.216 | 23.090 / 23.101 | 7.765 / 7.768 | 0.59 / 0.59 | 0 (max 6.6e-7) | 41 | 3.1 | below; certified to a proved bound (41×) |
| 78 | sum_c maxpool3(maxpool2(conv + b0)) | 19.054 / 19.101 | 14.747 / 14.691 | 14.372 / 14.350 | 0.75 / 0.75 | 0 (max 9.5e-6) | 276 | 0.80 | below; certified to a proved bound (276×) |
| 44 | mean((conv + b0) · 0.5), then a 1×1 mean | 4.197 / 4.205 | 3.301 / 3.280 | 1.508 / 1.397 | 0.36 / 0.33 | 0 (max 5.2e-8) | 14 | 0.13 | below; certified to a proved bound (14×) |
| 100 | clamp(conv + b0, min = −1) / 2 | 66.753 / 66.116 | 23.741 / 23.840 | 15.252 / 15.496 | 0.23 / 0.23 | 0 (max 3.0e-7) | 19 | 0.91 | below; certified to a proved bound (19×) |

How to read the table:
- **Timing.** Device-event medians in ms for seeds 20261026 / 20261154. Each seed runs in one fresh process: 2 rounds × 20 interleaved repetitions, A100 80GB PCIe, physical GPU 1, under the timing lock.
- **Baseline.** Warmed `torch.compile(fullgraph=True)` is the faster baseline everywhere, and its own output passes `allclose` against eager.
- **Bounds.** The proved bound and the measured error are the largest ratios to the evaluator's tolerance `1e-4 + 1e-4 |exact|` over all outputs. They are measured against the exact real chain (see [Numerics](#numerics)), and each is the larger of the two seeds' values (they differ by at most 3%). The measured error is that of the TF32 operands; the TF32 eager reference has errors of the same size, and against eager itself every output is within the tolerance.

The pinned files are in upstream/, with SHA-256 values as in the survey. The two seeds' per-batch generators (`seed · 2^20 + batch`) share no batch. #26's `add_input` uses seed + 7 the same way.

## The gap, and what changed

The #449 phase plan (`contraction.tf32_mma` phase branch, `Tf32PhaseConvContraction.v`) already accepts all seven bias-free conv geometries: one group, stride 2, OC ∈ {32, 64, 128}, K ≤ 4000, at most 48.7 KB of shared memory. survey.py checks this at the original shapes; the results are on [#496](https://github.com/ut-infraai/kcert/issues/496#issuecomment-6546823019).
- Output padding only changes the output extent.
- The bias moves to the next stage, as on #1 and #31.

The missing piece was composition: the mixed-pipeline checker had no branch for a phase stage. All of the following is additive; no printer, pass, machine or refusal changed, and every existing emission is byte-identical.

- `core/MixedSourcePipeline.v`: `tq_pipeline_plan` and `tq_producers_checkb`, plus a fourth `PipelineTf32Policy` branch tried after the Conv1d, split-TF32 and 2D/3D conv branches.
- `numerics/output/Tf32PipelineStage.v`: `source_api_tf32_phase_conv_refinement_views`, `tq_stage_relation`, `tq_mixed_stage`, `tq_mixed_stage_sound` / `_progress`, and the new branch in `mixed_pipeline_stage_of` and its two lemmas.
- `analyses/numerics/Tf32PhaseConvExact.v` (new): `tq_published_exact`, the phase-plan statement of #483's `tg_published_exact`. When the caller words are valid and below `2^56` and `K <= 4096`, every published word satisfies `|published − exact| <= tg_exact_factor K · Σ|w||x| + 2^-60`.
  - The phase plan contracts an output over its phase class only, in `⌈|terms(phase)|/8⌉ ≤ ⌈K/8⌉` instructions, so the stride-1 factor bounds it.
  - `tg_exact_factor_closed` gives the factor in closed form.
- `extract/`: export `tq_pipeline_plan`; the checker reports the relation `tf32-phase-conv-output-budget/v1` with the stage theorem `tq_mixed_stage_sound`.
- `bench/problems/kernelbench_l2_common/`, additive and bench-only:
  - budget-stage fields (`policy`, `producers`) and a scalar consistency predicate in `PipelineSpec`;
  - a model-inputs hook in the experiment runner;
  - a `leaky` op in the stage sources.

## Pipelines

[stages.py](stages.py) builds one checked mixed `SourcePipeline` per problem.

**Stage 1** (`a100-tf32-mma/v1`, a budget stage) is the bias-free TF32 gather source of the transposed conv ([kernelbench_conv_transpose_common/workload.py](../../l1/conv/conv_transpose_common/workload.py), `source(g, rounded=True)`) over the caller's input and original-layout weight.
- Its schedule is `contraction.tf32_mma [grid]`: 215 for #2/#20/#26, 431 for #78/#100, 324 for #74, and 432 for the legacy #44 comparison.
- It is emitted as the persistent phase kernel (`%ktq_`).
- Its input and weight are declared as caller views.

**The later stages** are exact. Each operation is one nearest-even FP32 operation in the model's order:

| L2 | later stages | schedules |
|---|---|---|
| 2, 20, 26, 100 | `epilogue`: the elementwise chain on `y[i]` with channel `(i / OUT_PLANE) mod OC` | `loop.parallelize [⌈n/256⌉ ≤ 65535, 256]`, `loop.vectorize 4` |
| 74 | `pool`: PyTorch's NaN-keeping max over the 2×2×2 window of `leaky(leaky(y + b0) · m)` (slope 0.2f) | `loop.unroll_hint 8`, `loop.map_output_folds_tiled [rows, 256, tiles]` |
| 78 | `pool`: the max over the 6×6×6 window of `y + b0`; `channels`: the FP32 sum over the 64 channels from +0 | `map_output_folds_tiled` |
| 44 | `partial`: per column, the sum over the 256 rows of `(y + b0) · 0.5`; `mean`: the sum of the 256 partials, `/ 65536`, `/ 1` | `map_output_folds_tiled`; `map_output_folds` |

Notes on the stages:
- **Clamps and leaky.** torch.clamp's selections are `cmpf ogt lo, v → lo` and `cmpf ogt v, hi → hi`. Leaky is `cmpf ogt v, 0 → v`, else `v · s`.
- **#78's pools.** MaxPool3d(2) then MaxPool3d(3), in floor mode over 63, compose to exactly the 6-windows `6k..6k+5`, `k < 10`. The max of maxes is the max over the union. The package test checks the windows.
- **#44's second mean** is over a 1×1 plane: division by 1.
- **Caller check.** `loop.parallelize` admits only a caller-scalar loop bound. So the pipeline's caller check refuses every caller whose epilogue count is not `rows · OUT_PLANE`, and for #78 every caller whose stage-1 rows are not 64 · images.
- **Relations.** The checker reports `tf32-phase-conv-output-budget/v1` for stage 1 (`tq_mixed_stage_sound`) and `bitwise/v1` for every other stage.

## Numerics

[ChainPolicy.v](../../../../src/policies/kernelbench_l2_tconv/ChainPolicy.v) proves one end-to-end theorem per problem: `l2t_conv2_error`, `l2t_conv20_error`, `l2t_conv26_error`, `l2t_conv100_error`, `l2t_conv74_error`, `l2t_conv78_error` and `l2t_conv44_error`.

Each theorem starts from the stage relation, through `tq_published_exact` (the envelope `E0`). It then carries the envelope through every op with the transport lemmas of [PolicyTransport.v](../../../../src/spec/numerics/PolicyTransport.v):
- an add of an exact word: `e + u|a + b|`;
- an add of two perturbed words: `e1 + e2 + u|a + b|`;
- a product: `|a| e2 + |b| e1 + e1 e2 + u|ab| + 2^-150`;
- the quotient by a constant `c`: `e / |c| + u|a / c| + 2^-150`;
- the clamps carry `e`;
- leaky with a slope in [0, 1] carries `e + u|leaky(a)| + 2^-150` (`l2t_leaky_transport`);
- a max fold carries any common envelope;
- an FP32 sum from +0 carries `((1+u)^n − 1) Σ|y| + n (1+u)^n e`.

The only premises beyond the stage relation and the value premise are the library's no-overflow premises. The proofs use the four reviewed real-number foundations and add no hardware hypothesis. The device premise enters only through the stage relation.

As for #1, #31 and the SDPA chain (#441), the link between the later stage sources and these word functions is checked bitwise at every original-shape output. It is not proved from the source text.

**The certificate.** experiment.py evaluates each theorem's bound at every output in FP64, from the computed words. The exact chain is the FP64 transposed convolution of the caller words, with slack `1e-12 · Σ|w||x|`, followed by the model's ops. The proved bound must hold at every output.

The bound does not certify `1e-4`. The TF32 rounding of the operands alone gives `2^-10 Σ|w||x|`, and the factor is 1.09e-3 (K = 432) to 2.05e-3 (K = 4000).

## Checks

For each problem and seed, in one fresh process (kernelbench_l2_common/experiment.py):
- **Construction.** Public intake of the unchanged stage sources and their registered schedules, the selected kernels, a fresh-process replay of every stage and of the pipeline, and a receipt-bound build. The sealed pipeline check runs on the actual resident caller at each activity.
- **Activities.** Full, one batch plus one row (one image for #78), and zero active rows.
- **Stage 1.** Every conv word is within `tq_output_budget` of the TF32 source chain (the device oracle `phase_oracle`). The largest distance is at most 0.016 of the limit.
- **Later stages.** Every later word is bitwise equal to a device mirror of its stage on the published conv words.
- **Against eager.** The pinned `allclose(atol=rtol=1e-4)` against the pinned eager model passes with 0 violations.
- **Memory.** Every input and parameter word equals its snapshot or regenerated value. Every inactive word keeps its poison, and every 4096-byte guard is intact.
- **Certificate.** The certificate passes at full activity.

The full results are in evidence/ (`original-<problem>-seed<seed>.json.gz`).

Small capacities (small.py) keep each problem's kernel, stride, padding, output padding and later stages, at OC 16 and IC 1–3:
- **Modeled checks (CPU).** Public intake, the registered schedules and the pipeline check at three activities. On a dense uniform caller, the candidate pipeline's bytes equal the ordered original sources' bytes, `y` equals the integer-rational TF32 source chain, and every later allocation equals a NumPy FP32 trace. A fresh-process replay follows.
  - **#78's complete modeled comparison now passes.** With its unchanged 16-channel, 7³-output, 125-tap fixture and a zero-valued caller, candidate and ordered original sources agree across all 5,488 convolution words, all 16 pooled words and the final output. Fresh replay passes. The candidate took 5,658 s and the original sources 1,394 s; the runner now exposes `--request-timeout` and `--family` instead of skipping this comparison. The hash-bound result and raw log retain the value family and timings. The other six modeled fixtures use uniform values.
- **Native checks (GPU 1).** Three activities, the budget and the mirrors, inactive words and guards.
- **Sanitizers.** `compute-sanitizer` memcheck, racecheck and synccheck (`--launch-timeout 0`, `--target-processes application-only`) report 0 errors on every stage of all seven small pipelines (evidence/sanitizer.txt).

## Speed

The figures below profile the initial phase-convolution pipelines. The new #44 mean path is reported above.
The phase kernel takes 80–95% of these initial pipelines’ time:

| L2 | conv alone | pipeline | faster baseline |
|---|---:|---:|---:|
| 74 | 0.83 | 1.03 | 1.91 |
| 20 | 2.43 | 3.06 | 2.40 |
| 26 | 4.72 | 6.59 | 5.09 |
| 2 | 10.52 | 13.11 | 7.77 |
| 78 | 18.50 | 19.05 | 14.37 |
| 44 | 3.84 | 4.20 | 1.51 |
| 100 | 63.14 | 66.75 | 15.25 |

Nsight Compute on #20's phase kernel (grid 432) shows why:
- 12.5% theoretical occupancy (215 registers, 2 blocks of 4 warps per SM);
- 24% issue-slot use and 5.5 cycles per issued instruction;
- the ALU is the busiest pipe.

The SASS of the chunk loop has 373 instructions per 16 `HMMA.1688.F32.TF32`. Every operand word is staged by its own 4-byte `LDGSTS`: 8 A words and 8 B words per thread per 16-term chunk. Each copy costs about 15 integer instructions of address and predicate arithmetic, and the copies dominate.

Hoisting the per-slot coordinates out of the chunk loop changed nothing: LLVM already does it. This was a measurement-only hand edit (proto_phase.py): 2.376 → 2.378 ms, bitwise equal.

At OC = 128 (#44, #100) the plan uses 32-slot sub-blocks, and the kernel is slower still (6–10 TFLOP/s).

The tuned grids improve this phase kernel, but closing the remaining gaps needs a faster kernel. One design is to stage an input tile with its halo per input channel in shared memory, with aligned 16-byte copies. B fragments would then be read with per-term offsets, which yields the same B words, and so the same machine and the same per-output `mma.sync` chains, so the output would be bitwise equal to today's kernel.

That printer would be a new variant selected by its own registered schedule, so that the Level 1 emissions stay byte-identical. By the measurements above, a 1.4–1.5× faster conv would turn #20, #26 and #78 into wins. #2 and #100 need larger changes. #44 now avoids the convolution through the proved mean identity above.

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py && python3 extract/build_public.py --backend native
PY=<workspace>/alpha-evolve-sparsity/venv/bin/python
# survey (intake and mapping at the original shapes; --time adds orientation timings)
CUDA_VISIBLE_DEVICES=1 $PY bench/problems/kernelbench_l2_tconv/survey.py --problem 20 --grids 216,324,432 --output OUT/survey --time
# original shape, one fresh process per problem and seed
CUDA_VISIBLE_DEVICES=1 $PY bench/problems/kernelbench_l2_tconv/experiment.py --problem 74 --seed 20261026 \
    --upstream bench/problems/kernelbench_l2_tconv/upstream --output OUT/74
# small capacities
CUDA_VISIBLE_DEVICES= $PY bench/problems/kernelbench_l2_tconv/small.py --problem 74 --output OUT/small --modeled
CUDA_VISIBLE_DEVICES=1 $PY bench/problems/kernelbench_l2_tconv/small.py --problem 74 --output OUT/small --native
PYTHONPATH=. python3 -m unittest discover -s test/local -p test_l2_tconv_package.py
cd test/compiler && python3 -m unittest test_tf32_phase_pipeline_api
```

## Final verification (November 3)

This branch passes an isolated `make proof -j16` and **uncached**
`python3 ci/check_assumptions.py --full`: 2724 numerical declarations have exactly their reviewed
dependency sets, the strict and division audits are closed, and the hardware audit passes. All 36 local
L2 tests pass, along with layer, admitted-proof and extraction checks. The protected manifest and frozen
snapshot are refreshed and verified. The hash-bound gate records
retain the proof build, full audit and numerical/hardware reports.
