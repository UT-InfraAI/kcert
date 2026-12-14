# KernelBench FP32 transposed convolution, L1 #64

Part of [campaign #264](https://github.com/ut-infraai/kcert/issues/264) and [#431](https://github.com/ut-infraai/kcert/issues/431), following the conventions of [#234](https://github.com/ut-infraai/kcert/issues/234) and the standard-convolution packages (#423).
The pinned upstream model (SHA-256 `0ad1a7811c8916691ae516c366a1ac888b011cf5699dd8b2e2a569cbef697c75`) applies `ConvTranspose1d(128, 128, kernel_size=(3,), stride=(1,), bias=False)` to an FP32 input `[64, 128, 65536]` (2.00 GiB).
The output is `[64, 128, 65538]` (2.00 GiB). Each output has 384 source terms; 206.16 G terms are present over the whole output.

**Label: win 1.03x.** seed 20261026: KDSL 9.76 ms, eager 10.17, compile 10.41; seed 20261027: KDSL 9.86 ms, eager 10.21, compile 10.46.

| stride | padding | output_padding | dilation | groups | bias |
|---|---|---|---|---|---|
| [1] | [0] | [0] | [1] | 1 | False |

## Pinned reference

The pinned evaluator compares with `torch.allclose(atol=1e-4, rtol=1e-4)` and sets no precision flags, so `cudnn.allow_tf32=True`.
On GPU 1 (reference-kernels.json), eager runs `sm80_xmma_dgrad_implicit_gemm_tf32f32_tf32f32_f32_nhwckrsc_nhwc_tilesize128x128x16_stage4_warpsize2x2x1_g1_tensor16x8x8_execute_kernel__5x_cudnn` (**TF32 tensor core**); warmed `torch.compile` runs **TF32 tensor core**.
Allclose violations against the pinned eager reference (viability.json, seed 20261028): TF32-rounded relation 0, strict FP32 relation 85,929,968 of 536,887,296.
The relation for this problem is the **TF32 source**.
The weight comes from the default initialization after `eval.set_seed(42)` on the CPU (`[128, 128, 3]`, SHA-256 `fc151ed0fe3201d3…`); the source takes it as a runtime input in the original layout.

## Source

The [small source](source-tf32.mlir), [contract](contract.json) and [witness](witness.json) come from the shared [generator](../conv_transpose_common/workload.py); `ConvTranspose.original(64)` gives the full shape and `source(g, rounded=False)` the strict source.
Each output is the gather form of the transposed convolution: the direct convolution of the flipped kernel over the stride-[1] zero-inserted input padded by `P = d*(K-1)-p = [2]`. It starts from `+0` and applies `acc = fma(rna(w), rna(x), acc)` (the strict source: `fma(w, x, acc)`) over `ic` in the group (outer) and the flipped taps (inner); an absent term is skipped with `select(inside, fma, acc)` and a `remui`-wrapped address.
With stride 1 and one group, the source is the #423 padded-conv source of `Conv(padding=[2], dilation=[1])` except the weight address (tested in [test_conv_transpose_packages.py](../../../../../test/local/test_conv_transpose_packages.py)).

## CPU checks

evidence/checks.json.gz records run.py with the native compiler (`source_core` `53f055ef31b36a10…`):
- **Original-shape intake:** admitted under `a100-tf32-mma/v1` (source SHA-256 `3238fdeb188a986b…`). `contraction.tf32_mma [108]` is refused (`unproved-premise`) by that compiler (main `8f0357f8`; see Mapping).
- Capacity 4x2x2x2 (rows×OC×IC×spatial), all families at rows [0, 1, 3, 4]: 52 complete callers match the integer-rational [oracle](../conv_transpose_common/reference.py) on the modeled source; on the `loop.map_output_folds_tiled` candidate 52 pass; fresh replay passes.
- Capacity 6x3x3x3 (rows×OC×IC×spatial), all families at rows [0, 1, 5, 6]: 52 complete callers match the integer-rational [oracle](../conv_transpose_common/reference.py) on the modeled source; on the `loop.map_output_folds_tiled` candidate 52 pass; fresh replay passes.

## Mapping

The TF32 source maps with the registered `contraction.tf32_mma [216]` (#431). The TF32 conv pass reads the weight in its original transposed layout through the flipped weight-layout field (`Tf32ConvContraction.tg_weight_flipped`: `(ic*OC + oc)*TAPS + (TAPS-1-tap)`), with the #430 padding; native emission selects the looped tensor-core kernel of `emit/Tf32ConvPrinter.v`, covered by `Tf32ConvNativeRefinement.source_api_tf32_conv_refinement` under the device premise (experiment_tf32.py, evidence/tf32-original.json; 256 `mma.sync`, 255 registers, 39860 B shared, grid 216 x 128 threads; fresh-process replay byte-identical).

| seed | KDSL TF32 (ms) | eager (ms) | compile (ms) | vs the faster | allclose violations (TF32 ref) | max distance / budget |
|---|---|---|---|---|---|---|
| 20261026 | 9.76 | 10.17 | 10.41 | 1.04x | 0 | 0.0090 |
| 20261027 | 9.86 | 10.21 | 10.46 | 1.03x | 0 | 0.0090 |

- Checks at full, one batch plus one row, and zero active rows: every output within `tg_output_budget` of the TF32 source chain (device oracle on the equivalent direct convolution with a flipped weight copy), the pinned allclose against the pinned eager reference, sampled outputs exactly against the host contract mirror, every input byte (regenerated), weight byte, 4096-byte guard and inactive output.
- Small native geometries of the same forms, sanitizers: tf32-small-checks.json.

On main (`8f0357f8`) `contraction.tf32_mma` was refused, blocked by:
- the transposed weight address `channel*TAPS + ic*(OC/G*TAPS) + (TAPS-1-tap)`; the #427 template reads `channel*TERMS + t`
- padding (the equivalent convolution pads the input by `P = d*(K-1)-p`); #427 has none, #430 is adding it
- a 1D window: the #366 Conv1d template has no padding or dilation

**Ceiling proxy (not a result):** the registered #427 kernel on the pre-padded, flipped-weight equivalent convolution runs in 6.28 ms against eager 9.85 and compile 10.12 (1.57x); its caller is narrower (padded and flipped copies outside the scope), so it only bounds what the in-pass mapping can reach.

## Hopper wgmma form (GH200)

On `h100@v0` the 1-D transposed conv runs on the direct TF32 wgmma conv runner of the 2-D problems
([wgmma_conv.py](../conv_standard/wgmma_conv.py), `LIFTED`): `lift_1d` states it as the 2-D form with a unit
height (input `[64, 128, 1, 65536]`, weight `[128, 128, 1, 3]`, the same words in the same order), whose equivalent direct
convolution pads the width by 2 and the height by nothing. The pipeline is the fused one of #69: the rounded NHWC
transpose (64-pixel tiles: at IC = 128 the 128-pixel tile exceeds the transpose printer's static 48 KiB), the flipped
rounded KRSC gather, and `contraction.tf32_wgmma [grid] ["conv"]`, which prints the TMA im2col wgmma kernel (lower
corner `[-2, 0]`) under `tf32-wgmma-conv-output-budget/v1` (`Tf32PipelineStage.wc_mixed_stage_sound`). It uses existing
sources, passes and proofs; nothing new is proved. The CPU checks are in
test_tf32_wgmma_conv1d_transpose_api.py: the original
shape is admitted and composes, and on a small shape of the same form the modeled pipeline is bitwise its source pipeline
and the integer-rational oracle of the conv stage's chain.
The GH200 window (control vs candidate, both pinned seeds, full checks) is gh200_runs.txt. It has not
been run yet.

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py --backend native
CUDA_VISIBLE_DEVICES= python3 bench/problems/kernelbench_conv_transpose_common/run.py --problem 64 --output OUT/checks
CUDA_VISIBLE_DEVICES=1 flock /tmp/kcert-gpu.lock python3 bench/problems/kernelbench_conv_transpose_common/reference_kernels.py --problem 64 --output OUT/kernels
PYTHONPATH=. python3 -m unittest discover -s test/local -p test_conv_transpose_packages.py
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_tf32.py --problem 64 --seed 20261026 --label seed20261026 --output OUT/64
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_tf32.py --problem 64 --seed 20261027 --label seed20261027 --output OUT/64
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/tf32_small.py --native --output OUT/small
```
