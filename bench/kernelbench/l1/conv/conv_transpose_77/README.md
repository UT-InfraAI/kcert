# KernelBench FP32 transposed convolution, L1 #77

Part of [campaign #264](https://github.com/ut-infraai/kcert/issues/264) and [#431](https://github.com/ut-infraai/kcert/issues/431), following the conventions of [#234](https://github.com/ut-infraai/kcert/issues/234) and the standard-convolution packages (#423).
The pinned upstream model (SHA-256 `a16f0026c2249c9f6e3a151fbf3b42db29dd17640a0ef9f001cbd1d09d5f9444`) applies `ConvTranspose3d(32, 64, kernel_size=(3, 3, 3), stride=(2, 2, 2), padding=(1, 1, 1), dilation=(2, 2, 2), bias=False)` to an FP32 input `[16, 32, 16, 32, 32]` (0.03 GiB).
The output is `[16, 64, 33, 65, 65]` (0.53 GiB). Each output has 864 source terms; 13.32 G terms are present over the whole output.

**Label: win 1.63x.** seed 20261026: KDSL pipeline 1.10 ms, eager 1.80, compile 1.87; seed 20261027: KDSL pipeline 1.11 ms, eager 1.81, compile 1.93.

| stride | padding | output_padding | dilation | groups | bias |
|---|---|---|---|---|---|
| [2, 2, 2] | [1, 1, 1] | [0, 0, 0] | [2, 2, 2] | 1 | False |

## Pinned reference

The pinned evaluator compares with `torch.allclose(atol=1e-4, rtol=1e-4)` and sets no precision flags, so `cudnn.allow_tf32=True`.
On GPU 1 (reference-kernels.json), eager runs `void xmma__5x_cudnn::implicit_gemm::strided_dgrad_indexed::kernel_helper_stage_0<xmma__5x_cudnn::implicit_gemm::strided_dgrad_indexed::Params_pre_hopper>(xmma__5x_cudnn::implicit_gemm::strided_dgrad_i` (**TF32 tensor core**); warmed `torch.compile` runs **TF32 tensor core**.
Allclose violations against the pinned eager reference (viability.json, seed 20261028): TF32-rounded relation 0, strict FP32 relation 1,154,190 of 142,771,200.
The relation for this problem is the **TF32 source**.
The weight comes from the default initialization after `eval.set_seed(42)` on the CPU (`[32, 64, 3, 3, 3]`, SHA-256 `f271616991294022…`); the source takes it as a runtime input in the original layout.

## Source

The [small source](source-tf32.mlir), [contract](contract.json) and [witness](witness.json) come from the shared [generator](../conv_transpose_common/workload.py); `ConvTranspose.original(77)` gives the full shape and `source(g, rounded=False)` the strict source.
Each output is the gather form of the transposed convolution: the direct convolution of the flipped kernel over the stride-[2, 2, 2] zero-inserted input padded by `P = d*(K-1)-p = [3, 3, 3]`. It starts from `+0` and applies `acc = fma(rna(w), rna(x), acc)` (the strict source: `fma(w, x, acc)`) over `ic` in the group (outer) and the flipped taps (inner); an absent term is skipped with `select(inside, fma, acc)` and a `remui`-wrapped address.

## CPU checks

evidence/checks.json.gz records run.py with the native compiler (`source_core` `53f055ef31b36a10…`):
- **Original-shape intake:** admitted under `a100-tf32-mma/v1` (source SHA-256 `446c26ddeeb3575c…`). `contraction.tf32_mma [108]` is refused (`unproved-premise`) by that compiler (main `8f0357f8`; see Mapping).
- Capacity 4x2x2x2x2x2 (rows×OC×IC×spatial), smoke families at rows [0, 1, 4]: 9 complete callers match the integer-rational [oracle](../conv_transpose_common/reference.py) on the modeled source; on the `loop.map_output_folds_tiled` candidate 9 pass; fresh replay passes.
- Capacity 6x3x3x2x2x3 (rows×OC×IC×spatial), smoke families at rows [0, 1, 6]: 9 complete callers match the integer-rational [oracle](../conv_transpose_common/reference.py) on the modeled source; on the `loop.map_output_folds_tiled` candidate 9 pass; fresh replay passes.

## Mapping

The TF32 source maps with the registered `contraction.tf32_mma [323]` through its phase plan (#442): the template admits the strided axis form (`remui` phase, `cmpi eq`, `divui`), and native emission selects the persistent sub-pixel kernel of `emit/Tf32PhaseConvPrinter.v`. A tile holds outputs of one depth/height phase class with every width phase as a sub-block; each output contracts over the present terms of its phase only, in source order, with `ceil(|terms(phase)|/8)` `m16n8k8` steps (`Tf32PhaseConvContraction.v`). The source chain skips absent terms with `select`, so the decomposition is exact for every value (no `0*inf` term is introduced). `Tf32PhaseConvNativeRefinement.source_api_tf32_phase_conv_refinement` bounds every output within `tq_output_budget` of the source chain under the device premise (experiment_phase.py, evidence/tf32-original.json; 16 `mma.sync`, 166 registers, 46496 B shared, grid 323 x 128 threads; fresh-process replay byte-identical).

| seed | KDSL TF32 (ms) | eager (ms) | compile (ms) | vs the faster | allclose violations (TF32 ref) | max distance / budget |
|---|---|---|---|---|---|---|
| 20261026 | 2.84 | 1.81 | 1.91 | 0.64x | 0 | 0.0054 |
| 20261027 | 2.86 | 1.81 | 1.88 | 0.63x | 0 | 0.0054 |

- Checks at full, one batch plus one row, and zero active rows: every output within `tq_output_budget` of the TF32 source chain (device oracle: the source chain term by term on the strided output slices each flipped tap reaches), the pinned allclose against the pinned eager reference, sampled outputs exactly against the host contract mirror, every input byte (regenerated), weight byte, 4096-byte guard and inactive output.
- Small native geometries of the phase forms, sanitizers: tf32-phase-small-checks.json.

On main (`8f0357f8`) `contraction.tf32_mma` was refused, blocked by:
- the transposed weight address `channel*TAPS + ic*(OC/G*TAPS) + (TAPS-1-tap)`; the #427 template reads `channel*TERMS + t`
- padding (the equivalent convolution pads the input by `P = d*(K-1)-p`); #427 has none, #430 is adding it
- dilation (#430 is adding it)
- stride: the gather form reads a zero-inserted input; it needs a stride-congruence (sub-pixel) decomposition

### Live-phase pipeline (#454)

Every dilation is a multiple of its stride, so every tap has the same residue `P mod s` = [1, 1, 1] per axis: only one phase class of outputs (`[16, 32, 32]` per row) has terms, and every other output is the source's +0. On the live class `o = r + s*q` the source reads input `q + kp*(d/s) - (P-r)/s`, so the live outputs are the padded direct convolution (padding [1, 1, 1], dilation [1, 1, 1]) of the input with the pre-laid weight, with the same terms in the same order: the same declared source chain word for word (modeled on small shapes in test_tf32_live_phase_pipeline_api.py). A checked mixed `SourcePipeline` of registered passes ([livephase.py](../conv_transpose_common/livephase.py), experiment_livephase.py, evidence/tf32-livephase-original.json):
- stage 0 (`exact`, `loop.parallelize [12] [216, 256]`): the #443 weight pre-layout, writing `tf32-rna/v1` of every word (#454) (relation `bitwise/v1`);
- stage 1 (`a100-tf32-mma/v1`, `contraction.tf32_mma [216]`): the direct convolution of the live class into a dense workspace, its weight view declared as produced by stage 0 (relation `tf32-conv-output-budget/v1`, `Tf32PipelineStage.tg_mixed_stage_sound`); the split-class kernel of `emit/Tf32ConvPrinter.v`: 256 `mma.sync`, 253 registers, 47540 B shared, grid 216 x 128 threads;
- stage 2 (`exact`, `loop.parallelize [16] [3456, 256]`): the interleave, `select(live, dense[j], +0)` with `remui`-wrapped dense indices (relation `bitwise/v1`); its loop bound is the shared caller's output count, and the pipeline's caller check (`LivePhasePipeline`) refuses every caller whose count is not `rows * out_plane`.
- The three verified stage cubins run in order in one device-event scope; the pipeline checker validates the caller at the actual device addresses for every activity; fresh-process replay of the pipeline record and the three emissions.

| seed | KDSL pipeline (ms) | eager (ms) | compile (ms) | vs the faster | allclose violations (TF32 ref) | max distance / budget |
|---|---|---|---|---|---|---|
| 20261026 | 1.10 | 1.80 | 1.87 | 1.63x | 0 | 0.0054 |
| 20261027 | 1.11 | 1.81 | 1.93 | 1.64x | 0 | 0.0054 |

- Checks at full, one batch plus one row, and zero active rows: the workspace bitwise the pre-laid weight; every live output within `tg_output_budget` of the TF32 source chain; the output bitwise the interleave of the dense words (+0 in every empty class); the pinned allclose; sampled live outputs exactly against the host contract mirror; every input, weight and workspace byte, every 4096-byte guard, every inactive output and dense byte.
- Small native pipelines and stage-1 geometries of this form, sanitizers: tf32-livephase-small-checks.json.

**Ceiling (#454, measurement only, tf32-round-ceilings.json):** the registered stride-1 split-class kernel on the dense live class, a zero fill of the output and a strided scatter take 1.14 ms / 1.19 ms (1.59x / 1.53x of the faster baseline), bitwise equal to the phase kernel.

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py --backend native
CUDA_VISIBLE_DEVICES= python3 bench/problems/kernelbench_conv_transpose_common/run.py --problem 77 --output OUT/checks
CUDA_VISIBLE_DEVICES=1 flock /tmp/kcert-gpu.lock python3 bench/problems/kernelbench_conv_transpose_common/reference_kernels.py --problem 77 --output OUT/kernels
PYTHONPATH=. python3 -m unittest discover -s test/local -p test_conv_transpose_packages.py
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_livephase.py --problem 77 --grid 216 --interleave-grid 3456 --seed 20261026 --label livephase-s20261026 --output OUT/live77 --rounded-prelayout
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_livephase.py --problem 77 --grid 216 --interleave-grid 3456 --seed 20261027 --label livephase-s20261027 --output OUT/live77 --rounded-prelayout
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/livephase_small.py --output OUT/livesmall
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_phase.py --problem 77 --grids 323 --seed 20261026 --label seed20261026 --output OUT/77
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_phase.py --problem 77 --grids 323 --seed 20261027 --label seed20261027 --output OUT/77
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/tf32_phase_small.py --native --unlimited-stack --output OUT/small
```
