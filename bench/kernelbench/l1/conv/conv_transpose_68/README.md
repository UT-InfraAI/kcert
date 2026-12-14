# KernelBench FP32 transposed convolution, L1 #68

Part of [campaign #264](https://github.com/ut-infraai/kcert/issues/264) and [#431](https://github.com/ut-infraai/kcert/issues/431), following the conventions of [#234](https://github.com/ut-infraai/kcert/issues/234) and the standard-convolution packages (#423).
The pinned upstream model (SHA-256 `eb318ee386ec2d3581938f4099366a8872936949104eabe312ec325ffdc0abbc`) applies `ConvTranspose3d(32, 64, kernel_size=(3, 5, 5), stride=(1, 1, 1), bias=False)` to an FP32 input `[16, 32, 64, 64, 64]` (0.50 GiB).
The output is `[16, 64, 66, 68, 68]` (1.16 GiB). Each output has 2400 source terms; 644.25 G terms are present over the whole output.

**Label: win 1.54x.** seed 20261026: KDSL 30.96 ms, eager 47.74, compile 47.92; seed 20261027: KDSL 31.03 ms, eager 47.74, compile 48.06.

| stride | padding | output_padding | dilation | groups | bias |
|---|---|---|---|---|---|
| [1, 1, 1] | [0, 0, 0] | [0, 0, 0] | [1, 1, 1] | 1 | False |

## Pinned reference

The pinned evaluator compares with `torch.allclose(atol=1e-4, rtol=1e-4)` and sets no precision flags, so `cudnn.allow_tf32=True`.
On GPU 1 (reference-kernels.json), eager runs `sm80_xmma_dgrad_implicit_gemm_indexed_tf32f32_tf32f32_f32_nhwckrsc_nhwc_tilesize64x64x64_stage4_warpsize2x2x1_g1_tensor16x8x8_execute_kernel__5x_cudnn` (**TF32 tensor core**); warmed `torch.compile` runs **TF32 tensor core**.
Allclose violations against the pinned eager reference (viability.json, seed 20261028): TF32-rounded relation 0, strict FP32 relation 12,390,970 of 312,508,416.
The relation for this problem is the **TF32 source**.
The weight comes from the default initialization after `eval.set_seed(42)` on the CPU (`[32, 64, 3, 5, 5]`, SHA-256 `d3bde2960b627ba2…`); the source takes it as a runtime input in the original layout.

## Source

The [small source](source-tf32.mlir), [contract](contract.json) and [witness](witness.json) come from the shared [generator](../conv_transpose_common/workload.py); `ConvTranspose.original(68)` gives the full shape and `source(g, rounded=False)` the strict source.
Each output is the gather form of the transposed convolution: the direct convolution of the flipped kernel over the stride-[1, 1, 1] zero-inserted input padded by `P = d*(K-1)-p = [2, 4, 4]`. It starts from `+0` and applies `acc = fma(rna(w), rna(x), acc)` (the strict source: `fma(w, x, acc)`) over `ic` in the group (outer) and the flipped taps (inner); an absent term is skipped with `select(inside, fma, acc)` and a `remui`-wrapped address.
With stride 1 and one group, the source is the #423 padded-conv source of `Conv(padding=[2, 4, 4], dilation=[1, 1, 1])` except the weight address (tested in [test_conv_transpose_packages.py](../../../../../test/local/test_conv_transpose_packages.py)).

## CPU checks

evidence/checks.json.gz records run.py with the native compiler (`source_core` `53f055ef31b36a10…`):
- **Original-shape intake:** admitted under `a100-tf32-mma/v1` (source SHA-256 `1a88bf0ad1225bbf…`). `contraction.tf32_mma [108]` is refused (`unproved-premise`) by that compiler (main `8f0357f8`; see Mapping).
- Capacity 4x2x2x1x1x2 (rows×OC×IC×spatial), smoke families at rows [0, 1, 4]: 9 complete callers match the integer-rational [oracle](../conv_transpose_common/reference.py) on the modeled source; on the `loop.map_output_folds_tiled` candidate 9 pass; fresh replay passes.
- Capacity 6x3x3x1x1x3 (rows×OC×IC×spatial), smoke families at rows [0, 1, 6]: 9 complete callers match the integer-rational [oracle](../conv_transpose_common/reference.py) on the modeled source; on the `loop.map_output_folds_tiled` candidate 9 pass; fresh replay passes.

## Mapping

The TF32 source maps with the registered `contraction.tf32_mma [216]` (#431). The TF32 conv pass reads the weight in its original transposed layout through the flipped weight-layout field (`Tf32ConvContraction.tg_weight_flipped`: `(ic*OC + oc)*TAPS + (TAPS-1-tap)`), with the #430 padding; native emission selects the looped tensor-core kernel of `emit/Tf32ConvPrinter.v`, covered by `Tf32ConvNativeRefinement.source_api_tf32_conv_refinement` under the device premise (experiment_tf32.py, evidence/tf32-original.json; 256 `mma.sync`, 255 registers, 42140 B shared, grid 216 x 128 threads; fresh-process replay byte-identical).

| seed | KDSL TF32 (ms) | eager (ms) | compile (ms) | vs the faster | allclose violations (TF32 ref) | max distance / budget |
|---|---|---|---|---|---|---|
| 20261026 | 30.96 | 47.74 | 47.92 | 1.54x | 0 | 0.0037 |
| 20261027 | 31.03 | 47.74 | 48.06 | 1.54x | 0 | 0.0037 |

- Checks at full, one batch plus one row, and zero active rows: every output within `tg_output_budget` of the TF32 source chain (device oracle on the equivalent direct convolution with a flipped weight copy), the pinned allclose against the pinned eager reference, sampled outputs exactly against the host contract mirror, every input byte (regenerated), weight byte, 4096-byte guard and inactive output.
- Small native geometries of the same forms, sanitizers: tf32-small-checks.json.

On main (`8f0357f8`) `contraction.tf32_mma` was refused, blocked by:
- the transposed weight address `channel*TAPS + ic*(OC/G*TAPS) + (TAPS-1-tap)`; the #427 template reads `channel*TERMS + t`
- padding (the equivalent convolution pads the input by `P = d*(K-1)-p`); #427 has none, #430 is adding it

**Ceiling proxy (not a result):** the registered #427 kernel on the pre-padded, flipped-weight equivalent convolution runs in 26.87 ms against eager 46.96 and compile 47.17 (1.75x); its caller is narrower (padded and flipped copies outside the scope), so it only bounds what the in-pass mapping can reach.

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py --backend native
CUDA_VISIBLE_DEVICES= python3 bench/problems/kernelbench_conv_transpose_common/run.py --problem 68 --output OUT/checks
CUDA_VISIBLE_DEVICES=1 flock /tmp/kcert-gpu.lock python3 bench/problems/kernelbench_conv_transpose_common/reference_kernels.py --problem 68 --output OUT/kernels
PYTHONPATH=. python3 -m unittest discover -s test/local -p test_conv_transpose_packages.py
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_tf32.py --problem 68 --seed 20261026 --label seed20261026 --output OUT/68
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_tf32.py --problem 68 --seed 20261027 --label seed20261027 --output OUT/68
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/tf32_small.py --native --output OUT/small
```
