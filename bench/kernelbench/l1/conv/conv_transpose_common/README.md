# KernelBench L1 transposed convolutions (#431): shared generator, oracle, runners and evidence

Part of [campaign #264](https://github.com/ut-infraai/kcert/issues/264) and [#431](https://github.com/ut-infraai/kcert/issues/431).
These are all 17 Level 1 problems at KernelBench `423217d9` whose Model uses `nn.ConvTranspose1d/2d/3d`.

## Contents

- [workload.py](workload.py): the source generator (TF32-faithful and strict), contract, witness and small capacities.
- [reference.py](reference.py): the independent integer-rational oracle, from the PyTorch scatter definition.
- run.py: the CPU checks.
- reference_kernels.py and viability.py: the cuDNN picks and the criterion viability (GPU).
- ceiling_tf32.py: the TF32 ceiling proxy. Its caller is a hidden narrower caller, so it is never a result.
- strict_probe.py, experiment_strict.py and native_small_strict.py: the exact FP32 path.
- packages.py and collect.py: they write the packages and collect the evidence.

## Source form

Per axis, let `L` be the input extent, `K` the kernel, `s` the stride, `p` the padding, `q` the output padding and `d` the dilation.
Then `P = d*(K-1) - p`, and output `o` reads flipped tap `k'` from input `(o + k'*d - P)/s`.
A term is present only when `o + k'*d - P` is a non-negative multiple of `s` below `s*L`.
This is the direct convolution of the flipped kernel, with in and out channels exchanged, over the zero-inserted input padded by `P`.

- Absent terms use the #423 skip form: `select(inside, fma, acc)` with a `remui`-wrapped address.
- Strided axes add a phase test, `remui` and `cmpi eq`.
- Terms run over `ic` in the group (outer), then the flipped taps, row-major.
- The flipped tap is spelled `((tap+1)*(TAPS-1)) mod TAPS`, because index subtraction has no bounded admission rule.
- With stride 1 and one group, the source equals the #423 padded-conv source except for the weight address, which is `channel*TAPS + ic*(OC*TAPS) + flipped` instead of `channel*TERMS + t`.

## Problems

Columns: reference kernel class (eager / compile) under the pinned defaults; allclose violations against the pinned eager reference of the TF32-rounded and strict FP32 relations; label.

| L1 | Module | Input | stride / pad / out_pad / dil / groups | Reference | TF32 / strict violations | Label |
|---|---|---|---|---|---|---|
| [57](../conv_transpose_57/README.md) | ConvTranspose2d 64→64, K [3, 3] | `[8, 64, 1024, 1024]` | [1, 1] / [0, 0] / [0, 0] / [1, 1] / 1 | TF32 / TF32 | 0 / 110,271,631 | win 1.05x |
| [58](../conv_transpose_58/README.md) | ConvTranspose3d 32→16, K [3, 5, 7] | `[16, 32, 16, 32, 64]` | [1, 1, 1] / [0, 0, 0] / [0, 0, 0] / [1, 1, 1] / 1 | TF32 / TF32 | 0 / 3,426,538 | win 3.16x |
| [61](../conv_transpose_61/README.md) | ConvTranspose3d 48→48, K [3, 3, 3] | `[8, 48, 64, 64, 64]` | [1, 1, 1] / [0, 0, 0] / [0, 0, 0] / [1, 1, 1] / 1 | TF32 / TF32 | 0 / 14,008,139 | win 1.10x |
| [64](../conv_transpose_64/README.md) | ConvTranspose1d 128→128, K [3] | `[64, 128, 65536]` | [1] / [0] / [0] / [1] / 1 | TF32 / TF32 | 0 / 85,929,968 | win 1.03x |
| [65](../conv_transpose_65/README.md) | ConvTranspose2d 64→64, K [3, 7] | `[8, 64, 512, 512]` | [1, 1] / [0, 0] / [0, 0] / [1, 1] / 1 | TF32 / TF32 | 0 / 22,876,153 | parity (within 4%) |
| [68](../conv_transpose_68/README.md) | ConvTranspose3d 32→64, K [3, 5, 5] | `[16, 32, 64, 64, 64]` | [1, 1, 1] / [0, 0, 0] / [0, 0, 0] / [1, 1, 1] / 1 | TF32 / TF32 | 0 / 12,390,970 | win 1.54x |
| [69](../conv_transpose_69/README.md) | ConvTranspose2d 64→128, K [3, 5] | `[64, 64, 128, 256]` | [1, 1] / [0, 0] / [0, 0] / [1, 1] / 1 | TF32 / TF32 | 0 / 23,373,637 | below 0.57x |
| [70](../conv_transpose_70/README.md) | ConvTranspose3d 48→24, K [3, 3, 3] | `[8, 48, 96, 96, 96]` | [1, 1, 1] / [0, 0, 0] / [0, 0, 0] / [1, 1, 1] / 1 | TF32 / TF32 | 0 / 52,053,830 | win 1.15x |
| [71](../conv_transpose_71/README.md) | ConvTranspose2d 32→32, K [3, 3] | `[8, 32, 512, 1024]` | [1, 1] / [0, 0] / [0, 0] / [1, 1] / 1 | FP32 / TF32 | 21,743,479 / 0 | win 1.02x |
| [72](../conv_transpose_72/README.md) | ConvTranspose3d 32→32, K [3, 5, 7] | `[8, 32, 12, 24, 48]` | [2, 2, 2] / [1, 2, 3] / [1, 1, 1] / [1, 1, 1] / 4 | FP32 / FP32 | 65,888 / 0 | win 8.19x |
| [73](../conv_transpose_73/README.md) | ConvTranspose3d 32→32, K [3, 3, 3] | `[4, 32, 32, 64, 128]` | [2, 2, 2] / [1, 1, 1] / [0, 0, 0] / [1, 1, 1] / 1 | TF32 / TF32 | 0 / 1,190,275 | win 1.44x |
| [74](../conv_transpose_74/README.md) | ConvTranspose1d 32→64, K [5] | `[32, 32, 131072]` | [1] / [0] / [0] / [3] / 1 | TF32 / TF32 | 0 / 15,680,357 | win 2.08x |
| [75](../conv_transpose_75/README.md) | ConvTranspose2d 32→64, K [3, 5] | `[16, 32, 128, 256]` | [2, 3] / [1, 2] / [0, 0] / [2, 1] / 4 | FP32 / FP32 | 383,723 / 0 | win 26.07x |
| [77](../conv_transpose_77/README.md) | ConvTranspose3d 32→64, K [3, 3, 3] | `[16, 32, 16, 32, 32]` | [2, 2, 2] / [1, 1, 1] / [0, 0, 0] / [2, 2, 2] / 1 | TF32 / TF32 | 0 / 1,154,190 | win 1.63x |
| [78](../conv_transpose_78/README.md) | ConvTranspose2d 32→32, K [3, 7] | `[8, 32, 512, 1024]` | [1, 1] / [1, 3] / [0, 0] / [1, 1] / 1 | TF32 / TF32 | 0 / 22,544,449 | win 1.09x |
| [79](../conv_transpose_79/README.md) | ConvTranspose1d 32→64, K [3] | `[16, 32, 131072]` | [2] / [1] / [0] / [2] / 1 | TF32 / TF32 | 0 / 10,378,525 | win 2.05x |
| [81](../conv_transpose_81/README.md) | ConvTranspose2d 32→64, K [3, 3] | `[16, 32, 64, 128]` | [5, 5] / [1, 1] / [0, 0] / [2, 2] / 1 | TF32 / TF32 | 0 / 415 | win 1.90x |

## Stride 1 (#431): the flipped weight layout

- experiment_tf32.py: the registered `contraction.tf32_mma [216]` on the unchanged original
  stride-1 workloads, two seeds, complete checks (per-package `evidence/tf32-original.json`).
- tf32_small.py: small native geometries of the same forms and the OC 16 direct-layout geometries,
  with compute-sanitizer (evidence/tf32-small-checks.json).
- The TF32 conv pass has a weight-layout field (`Tf32ConvContraction.tg_weight_flipped`): the weight word of
  channel `oc` and term `k = ic*TAPS + tap` is `(ic*OC + oc)*TAPS + (TAPS-1-tap)`, the transposed weight read at the
  reversed tap. The template admits the source's `channel*TAPS` row base and the
  `ic*(OC*TAPS) + ((tap+1)*(TAPS-1)) mod TAPS` address; the refinement theorem covers both layouts. Every
  direct-layout emission is byte-identical to main.
- The printer stages the flipped A tile by 4-byte copies: each thread copies one contraction column of every
  chunk for `OC/8` rows (the reversed tap rules out 16-byte copies) and rounds its own words.
- OC 16 (#58) gets a geometry: when no candidate's staged epilogue fits the A stages, it stages through the whole
  stage buffer (no copy is in flight and no stage is read at the epilogue). Shapes that had a geometry select as
  before.
- OC 24 (#70) needed inactive A rows; #443 adds them (below).

## Stride 1 (#443): weight pre-layout pipeline, interior tiles, inactive A rows

- [prelayout.py](prelayout.py) and experiment_pipeline.py: a checked mixed `SourcePipeline`
  whose stage 0 (exact, `loop.parallelize`) gathers the caller's `[IC, OC, K...]` weight into the `[OC, IC, K...]`
  reversed-tap layout and whose stage 1 (`contraction.tf32_mma`) is the padded direct convolution on it. The mixed
  checker admits the 2D/3D TF32 convolution as a bias-free budget stage (`MixedSourcePipeline.tg_pipeline_plan`,
  relation `tf32-conv-output-budget/v1`, `Tf32PipelineStage.tg_mixed_stage_sound`). Per-package
  `evidence/tf32-pipeline-original.json`.
- The stage-1 kernel is a new printer class (`Tf32ConvPrinter.tg_splitb`: padded direct-layout windows with unit
  strides and dilations): 16-byte A copies (the pre-laid weight), aligned input staging, interior tiles whose
  window rows all lie inside in depth and height stage without the per-chunk row test, and, with `OC <= 64`, slot
  counts fitted to the cells the tiles use. Every emission outside the class is byte-identical to main
  (emission_corpus.py).
- Inactive A rows: the machine admits `OC` a multiple of 8 (`ceil(OC/mblock)` channel blocks; `tg_a_word` is zero for
  `oc >= OC`; only active channels are published); the printer prints one `16*ceil(OC/16)`-row block for a
  direct-layout, bias-free `OC <= 64` shape, zero-fills the inactive rows and never stores them. #70 maps through the
  pipeline.
- Ceilings first (`evidence/tf32-s1b-ceilings.json`): #65 and #69 stay below 0.95x even on the pre-padded proxy with the
  in-place rounding removed, and stop.

## Strided problems (73, 77, 79, 81): the phase plan (#442)

- experiment_phase.py: the registered `contraction.tf32_mma [grid]` phase plan on the
  unchanged original strided workloads, two seeds, complete checks (per-package `evidence/tf32-original.json`).
- tf32_phase_small.py: 9 small native geometries of the phase forms (empty phases, dilation
  equal to stride, stride 3 and 5, partial batches, OC 128) and the refusals, with compute-sanitizer
  (evidence/tf32-phase-small-checks.json).
- Sub-pixel decomposition: on an axis with stride `s`, an output `o = s*q + r` reads flipped tap `k'` exactly when
  `k'*d ≡ P - r (mod s)`, a set of taps fixed by the phase `r`. The source skips every other term with `select`,
  so splitting the outputs by phase is exact for every value (no `0*inf` product appears); no source rewrite is
  needed. Each phase class is a stride-1 convolution with about `K/s` taps per axis.
- Machine `spec/machine/Tf32PhaseConvContraction.v` (separate from the stride-1 machine): a tile is one
  depth/height phase class with every width phase as a sub-block; each output contracts over its phase's terms
  with `ceil(|terms|/8)` instructions. Refinement: `Tf32PhaseConvNativeRefinement.source_api_tf32_phase_conv_refinement`.
- #77 (dilation 2 = stride 2) stays below: only one phase class in 8 has terms (27 taps x 32 channels), so most
  tiles only write zeros, and the per-term B gathers of the live sub-block make the kernel instruction-bound
  (Nsight Compute: about 25 instructions per `mma.sync`). #454 maps it through the live-phase pipeline below.

## One live phase class (77): the live-phase pipeline (#454)

- [livephase.py](livephase.py) and experiment_livephase.py: when every dilation is a
  multiple of its stride, every tap has the residue `P mod s` and only one phase class has terms. Its outputs are
  the padded direct convolution of the input with the pre-laid weight (same terms, same order). A checked mixed
  `SourcePipeline` of registered passes: the exact #443 weight pre-layout, `contraction.tf32_mma` on the live class
  into a dense workspace (a declared budget stage), and an exact `loop.parallelize` interleave writing +0 to every
  empty class. Per-package `evidence/tf32-livephase-original.json`.
- test_tf32_live_phase_pipeline_api.py: the modeled
  pipeline equals the modeled transposed TF32 source word for word on complete small callers (three forms, full,
  partial and zero activity); livephase_small.py: native pipelines and stage-1 geometries of
  the form against the declared contract, with compute-sanitizer
  (evidence/tf32-livephase-small-checks.json).

## Rounding routes for 65 (#454, measurement only)

- ceiling_round.py (evidence/tf32-round-ceilings.json): a
  separate exact rounding stage costs about as much as the in-kernel rounding (0.88x); rounding the fragments in
  registers instead of in shared memory reaches 0.95x, and 1.00x to 1.01x with the weight rounded once in the
  pre-layout (prototypes, bitwise equal to the #443 pipeline). Truncation (raw words into `mma.sync`) needs a
  hardware-hypothesis change and fails the pinned allclose on most outputs; it is not implemented.
  ceiling_phase77.py measured the #77 ceiling first.
- Design D (user-approved, evidence/reground-454.json): the split-class kernel of
  `emit/Tf32ConvPrinter.v` rounds the B fragments in registers and skips the in-place A rounding when a block-uniform
  vote finds every weight a TF32 word; the pipelines use the rounding weight pre-layout (`prelayout.py`,
  `--rounded-prelayout`). The machine is unchanged (every `mma.sync` operand is still `tf32_rna_word` of the staged
  word). The emission corpus shows every case outside the split class byte-identical. Every
  accepted split-class result was re-validated at original shape on two seeds (before = main compiler, after = this
  change, same harness): 57 0.98x/0.97x to 1.08x/1.05x, 61 1.04x/1.03x to 1.11x/1.10x, 65 0.85x/0.84x to
  0.96x/0.96x, 70 1.11x/1.11x to 1.15x/1.15x, 77 1.61x/1.75x to 1.63x/1.64x. Small native checks with TF32 weight
  words and sanitizers: evidence/tf32-small-checks-454.json.
- #69 re-timed after design D (#467, evidence/retime-467.json): the pipeline with the
  rounding pre-layout, two seeds, complete checks, 11.73 / 11.65 ms against eager 6.66 / 6.67 (0.57x / 0.57x), up
  from the #431 kernel's 0.47x. The pre-padded all-interior proxy, re-measured the same day, reaches 0.65x (0.65x
  without the rounding, an unreachable bound), so #69 stays below.

## Sanitizer runs (#452)

The small-check harnesses take `/tmp/kcert-gpu.lock` themselves, around each build and each launch
(`kernelbench_conv1d/run.py`'s `gpu_lock`). Before #452, wrapping a harness in an outer `flock` on the same file
deadlocked: `flock(2)` locks belong to open file descriptions, so the harness's own `open()` + `LOCK_EX` waited
on its ancestor (Python in `locks_lock_inode_wait`, the idle `source_core --session` in `pipe_read`, GPU at 0%).
`gpu_lock` now skips the lock when this process or an ancestor holds it (`/proc/locks`) or `KCERT_GPU1_LOCK_HELD=1`.
Either form works; the plain form holds the GPU only per step:

```
CUDA_VISIBLE_DEVICES=1 compute-sanitizer --tool racecheck --target-processes all --launch-timeout 0 --error-exitcode 9 \
  $TORCH bench/problems/kernelbench_conv_transpose_common/tf32_phase_small.py --native --unlimited-stack --smoke --skip-refusals --output OUT
```

evidence/sanitizer-452.json: memcheck, racecheck and synccheck on the #449 phase
smoke geometries and the eight #447 `tf32_small.py --new` geometries (`collect.py sanitizer-452`).

## FP32 reference: 71, 72, 75

- The strict source applies. The generic exact schedule is far below cuDNN (winograd for 71, the FP32 grouped
  dgrad engine for 72); a faster exact FP32 convolution schedule is needed (#434).
- 72 (#453) and 75: `contraction.ordered_fp32_conv` with the phase launch `[MB, C, TR, NT, grid]` maps the strict grouped
  gather source exactly; the persistent CUDA-core kernel contracts each output over the terms of its phase class only
  (experiment_phase_exact.py, per-package `evidence/exact-phase-original-seed*.json.gz`).
  phase_exact_small.py checks small native geometries of the #72 and #75 forms, 1D and stride 3
  (evidence/exact-phase-small-checks.json), and
  phase_exact_sanitize.py runs compute-sanitizer on the built kernels without a compiler
  session (evidence/exact-phase-sanitizer.json).
