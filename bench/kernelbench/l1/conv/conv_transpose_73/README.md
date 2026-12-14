# KernelBench FP32 transposed convolution, L1 #73

Part of [campaign #264](https://github.com/ut-infraai/kcert/issues/264) and [#431](https://github.com/ut-infraai/kcert/issues/431), following the conventions of [#234](https://github.com/ut-infraai/kcert/issues/234) and the standard-convolution packages (#423).
The pinned upstream model (SHA-256 `4622db3c59f819c43af8ac286c1e5b52d5464d0a502745688fe07c5cac087a9a`) applies `ConvTranspose3d(32, 32, kernel_size=(3, 3, 3), stride=(2, 2, 2), padding=(1, 1, 1), bias=False)` to an FP32 input `[4, 32, 32, 64, 128]` (0.12 GiB).
The output is `[4, 32, 63, 127, 255]` (0.97 GiB). Each output has 864 source terms; 27.95 G terms are present over the whole output.

**Label: win 1.44x.** seed 20261026: KDSL 4.24 ms, eager 6.10, compile 6.17; seed 20261027: KDSL 4.28 ms, eager 6.15, compile 6.30.

| stride | padding | output_padding | dilation | groups | bias |
|---|---|---|---|---|---|
| [2, 2, 2] | [1, 1, 1] | [0, 0, 0] | [1, 1, 1] | 1 | False |

`get_init_inputs()` is `[32, 32, 3, 2, 1, 4]`; the `4` binds the `output_padding` parameter, which `Model.__init__` does not pass on, so the module has `groups=1` (checked on the module, reference-settings.json).

## Pinned reference

The pinned evaluator compares with `torch.allclose(atol=1e-4, rtol=1e-4)` and sets no precision flags, so `cudnn.allow_tf32=True`.
On GPU 1 (reference-kernels.json), eager runs `void xmma__5x_cudnn::implicit_gemm::strided_dgrad_indexed::kernel_helper_stage_0<xmma__5x_cudnn::implicit_gemm::strided_dgrad_indexed::Params_pre_hopper>(xmma__5x_cudnn::implicit_gemm::strided_dgrad_i` (**TF32 tensor core**); warmed `torch.compile` runs **TF32 tensor core**.
Allclose violations against the pinned eager reference (viability.json, seed 20261028): TF32-rounded relation 0, strict FP32 relation 1,190,275 of 261,152,640.
The relation for this problem is the **TF32 source**.
The weight comes from the default initialization after `eval.set_seed(42)` on the CPU (`[32, 32, 3, 3, 3]`, SHA-256 `b8c4bf3f923a5a43…`); the source takes it as a runtime input in the original layout.

## Source

The [small source](source-tf32.mlir), [contract](contract.json) and [witness](witness.json) come from the shared [generator](../conv_transpose_common/workload.py); `ConvTranspose.original(73)` gives the full shape and `source(g, rounded=False)` the strict source.
Each output is the gather form of the transposed convolution: the direct convolution of the flipped kernel over the stride-[2, 2, 2] zero-inserted input padded by `P = d*(K-1)-p = [1, 1, 1]`. It starts from `+0` and applies `acc = fma(rna(w), rna(x), acc)` (the strict source: `fma(w, x, acc)`) over `ic` in the group (outer) and the flipped taps (inner); an absent term is skipped with `select(inside, fma, acc)` and a `remui`-wrapped address.

## CPU checks

evidence/checks.json.gz records run.py with the native compiler (`source_core` `53f055ef31b36a10…`):
- **Original-shape intake:** admitted under `a100-tf32-mma/v1` (source SHA-256 `988dd111e40f863f…`). `contraction.tf32_mma [108]` is refused (`unproved-premise`) by that compiler (main `8f0357f8`; see Mapping).
- Capacity 4x2x2x2x2x2 (rows×OC×IC×spatial), smoke families at rows [0, 1, 3, 4]: 12 complete callers match the integer-rational [oracle](../conv_transpose_common/reference.py) on the modeled source; on the `loop.map_output_folds_tiled` candidate 12 pass; fresh replay passes.
- Capacity 6x3x3x2x2x3 (rows×OC×IC×spatial), smoke families at rows [0, 1, 5, 6]: 12 complete callers match the integer-rational [oracle](../conv_transpose_common/reference.py) on the modeled source; on the `loop.map_output_folds_tiled` candidate 12 pass; fresh replay passes.

## Mapping

The TF32 source maps with the registered `contraction.tf32_mma [323]` through its phase plan (#442): the template admits the strided axis form (`remui` phase, `cmpi eq`, `divui`), and native emission selects the persistent sub-pixel kernel of `emit/Tf32PhaseConvPrinter.v`. A tile holds outputs of one depth/height phase class with every width phase as a sub-block; each output contracts over the present terms of its phase only, in source order, with `ceil(|terms(phase)|/8)` `m16n8k8` steps (`Tf32PhaseConvContraction.v`). The source chain skips absent terms with `select`, so the decomposition is exact for every value (no `0*inf` term is introduced). `Tf32PhaseConvNativeRefinement.source_api_tf32_phase_conv_refinement` bounds every output within `tq_output_budget` of the source chain under the device premise (experiment_phase.py, evidence/tf32-original.json; 16 `mma.sync`, 163 registers, 26656 B shared, grid 323 x 128 threads; fresh-process replay byte-identical).

| seed | KDSL TF32 (ms) | eager (ms) | compile (ms) | vs the faster | allclose violations (TF32 ref) | max distance / budget |
|---|---|---|---|---|---|---|
| 20261026 | 4.24 | 6.10 | 6.17 | 1.44x | 0 | 0.0090 |
| 20261027 | 4.28 | 6.15 | 6.30 | 1.44x | 0 | 0.0090 |

- Checks at full, one batch plus one row, and zero active rows: every output within `tq_output_budget` of the TF32 source chain (device oracle: the source chain term by term on the strided output slices each flipped tap reaches), the pinned allclose against the pinned eager reference, sampled outputs exactly against the host contract mirror, every input byte (regenerated), weight byte, 4096-byte guard and inactive output.
- Small native geometries of the phase forms, sanitizers: tf32-phase-small-checks.json.

On main (`8f0357f8`) `contraction.tf32_mma` was refused, blocked by:
- the transposed weight address `channel*TAPS + ic*(OC/G*TAPS) + (TAPS-1-tap)`; the #427 template reads `channel*TERMS + t`
- padding (the equivalent convolution pads the input by `P = d*(K-1)-p`); #427 has none, #430 is adding it
- stride: the gather form reads a zero-inserted input; it needs a stride-congruence (sub-pixel) decomposition

## Hopper wgmma form (GH200)

On `h100@v0` #73 runs as the 3D phase route of L2 #20 ([wgmma_volume.py](../../../l2/common/wgmma_volume.py))
onto the volumetric im2col wgmma conv, with one change of layout: the two width phases of each depth/height parity are
stacked as `2*OC = 64` output channels ([wgmma_phase3d.py](../conv_transpose_common/wgmma_phase3d.py)).
The printed volumetric plans take OC 64 or 128 and #73 has 32; output channels do not interact, so channel
`aw*32 + oc` of the stacked conv is channel `oc` of phase `(ad, ah, aw)`, the same chain. For the two width phases to
share one window, the 1-tap width phase takes the extended 2-tap form (a zero tap in front, padding 1: one exact zero
product and one spare output per row; #38's phase 0 uses it). The four stacked convs (kernels 1x1x2, 1x2x2, 2x1x2,
2x2x2; K = 64 to 256) are each in the volumetric form's class (`wgmma_volume.fits`).

Stages (9): the rounded NDHWC transpose, three rounded stacked KRSC gathers (one per weight count),
`contraction.tf32_wgmma [grid] ["conv-premised"]` on each of the four stacked convs (the guard-free volumetric kernel,
320 threads, rank-5 TMA im2col; relation `tf32-wgmma-conv-output-budget/v1`), and the exact gather of the logical
NCDHW output (`out[i]` from plane `2*(d mod 2) + (h mod 2)`, row `b*64 + (w mod 2)*32 + oc`). No new pass, printer,
premise. The conv stages' input-range precondition is proved from the caller premises on the model input and weight
The stacked gather is recognized by `RoundedGather` (every word it writes is tf32-rna/v1 of a weight word or
+0) and the prefix walk `WgmmaPhasePremiseRange.wpr_prefix_checkedb` marks all four convs. The description reports
`prefix_check` on each conv and the runner checks the caller premises host side with `proved=True`. (The runs recorded
earlier runs were labelled `premised`: then the precondition itself was the hypothesis.)

The runner, experiment_wgmma_phase3d.py, is the
shared pipeline runner of the Level 2 packages (construction, fresh replay, receipt-bound build, every stage oracle at
three activities with `--full-checks`, eager and `torch.compile`, device events and, with `--graph-timing`, CUDA
graphs); the model gate is allclose 1e-4 against the pinned eager (cuDNN TF32), else 1e-2 flagged. Memory estimate:
about 3.5 GB moved (transpose, 1.03 GiB of stacked planes written and read, 0.97 GiB output), against 1.91 ms for
the faster torch in the w80 window and 3.15 ms for the current mma.sync phase plan.

The CPU checks are in
test_tf32_wgmma_conv3d_transpose_api.py: the stacked
decomposition is `conv_transpose3d` exactly in FP64, the original shape is admitted and composes, and on a small shape
(fed the exact prefix stages' words, as #64's test) the 1x1x2 stacked conv and the output gather executed on their
modeled kernels are bitwise their sources, every stacked word is bitwise the integer-rational oracle of the conv
stage's chain, and every output is that chain's word and within the TF32 budget of the #73 source chain. The GH200 window (control vs candidate, both pinned
seeds, full checks) is gh200_runs.txt. It has not been run yet.

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py --backend native
CUDA_VISIBLE_DEVICES= python3 bench/problems/kernelbench_conv_transpose_common/run.py --problem 73 --output OUT/checks
CUDA_VISIBLE_DEVICES=1 flock /tmp/kcert-gpu.lock python3 bench/problems/kernelbench_conv_transpose_common/reference_kernels.py --problem 73 --output OUT/kernels
PYTHONPATH=. python3 -m unittest discover -s test/local -p test_conv_transpose_packages.py
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_phase.py --problem 73 --grids 323 --seed 20261026 --label seed20261026 --output OUT/73
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_phase.py --problem 73 --grids 323 --seed 20261027 --label seed20261027 --output OUT/73
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/tf32_phase_small.py --native --unlimited-stack --output OUT/small
```
