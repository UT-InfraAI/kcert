# KernelBench FP32 transposed convolution, L1 #74

Part of [campaign #264](https://github.com/ut-infraai/kcert/issues/264) and [#431](https://github.com/ut-infraai/kcert/issues/431), following the conventions of [#234](https://github.com/ut-infraai/kcert/issues/234) and the standard-convolution packages (#423).
The pinned upstream model (SHA-256 `25c5106ef9f520916e0d8e778aad984fc6e88008951f0c9458f90dec80976e5e`) applies `ConvTranspose1d(32, 64, kernel_size=(5,), stride=(1,), dilation=(3,), bias=False)` to an FP32 input `[32, 32, 131072]` (0.50 GiB).
The output is `[32, 64, 131084]` (1.00 GiB). Each output has 160 source terms; 42.95 G terms are present over the whole output.

**Label: win 2.08x.** seed 20261026: KDSL 1.93 ms, eager 4.03, compile 4.29; seed 20261027: KDSL 1.93 ms, eager 4.04, compile 4.30.

| stride | padding | output_padding | dilation | groups | bias |
|---|---|---|---|---|---|
| [1] | [0] | [0] | [3] | 1 | False |

## Pinned reference

The pinned evaluator compares with `torch.allclose(atol=1e-4, rtol=1e-4)` and sets no precision flags, so `cudnn.allow_tf32=True`.
On GPU 1 (reference-kernels.json), eager runs `void cutlass__5x_cudnn::Kernel<cutlass_tensorop_s1688dgrad_optimized_tf32_128x64_32x3_nhwc_unity_stride_align4>(cutlass_tensorop_s1688dgrad_optimized_tf32_128x64_32x3_nhwc_unity_stride_align4::Params)` (**TF32 tensor core**); warmed `torch.compile` runs **TF32 tensor core**.
Allclose violations against the pinned eager reference (viability.json, seed 20261028): TF32-rounded relation 0, strict FP32 relation 15,680,357 of 268,460,032.
The relation for this problem is the **TF32 source**.
The weight comes from the default initialization after `eval.set_seed(42)` on the CPU (`[32, 64, 5]`, SHA-256 `7902fdc9e74530e6…`); the source takes it as a runtime input in the original layout.

## Source

The [small source](source-tf32.mlir), [contract](contract.json) and [witness](witness.json) come from the shared [generator](../conv_transpose_common/workload.py); `ConvTranspose.original(74)` gives the full shape and `source(g, rounded=False)` the strict source.
Each output is the gather form of the transposed convolution: the direct convolution of the flipped kernel over the stride-[1] zero-inserted input padded by `P = d*(K-1)-p = [12]`. It starts from `+0` and applies `acc = fma(rna(w), rna(x), acc)` (the strict source: `fma(w, x, acc)`) over `ic` in the group (outer) and the flipped taps (inner); an absent term is skipped with `select(inside, fma, acc)` and a `remui`-wrapped address.
With stride 1 and one group, the source is the #423 padded-conv source of `Conv(padding=[12], dilation=[3])` except the weight address (tested in [test_conv_transpose_packages.py](../../../../../test/local/test_conv_transpose_packages.py)).

## CPU checks

evidence/checks.json.gz records run.py with the native compiler (`source_core` `53f055ef31b36a10…`):
- **Original-shape intake:** admitted under `a100-tf32-mma/v1` (source SHA-256 `bafc2bbd6a4c0acb…`). `contraction.tf32_mma [108]` is refused (`unproved-premise`) by that compiler (main `8f0357f8`; see Mapping).
- Capacity 4x2x2x2 (rows×OC×IC×spatial), all families at rows [0, 1, 3, 4]: 52 complete callers match the integer-rational [oracle](../conv_transpose_common/reference.py) on the modeled source; on the `loop.map_output_folds_tiled` candidate 52 pass; fresh replay passes.
- Capacity 6x3x3x3 (rows×OC×IC×spatial), all families at rows [0, 1, 5, 6]: 52 complete callers match the integer-rational [oracle](../conv_transpose_common/reference.py) on the modeled source; on the `loop.map_output_folds_tiled` candidate 52 pass; fresh replay passes.

## Mapping

The TF32 source maps with the registered `contraction.tf32_mma [216]` (#431). The TF32 conv pass reads the weight in its original transposed layout through the flipped weight-layout field (`Tf32ConvContraction.tg_weight_flipped`: `(ic*OC + oc)*TAPS + (TAPS-1-tap)`), with the #430 padding and dilation; native emission selects the looped tensor-core kernel of `emit/Tf32ConvPrinter.v`, covered by `Tf32ConvNativeRefinement.source_api_tf32_conv_refinement` under the device premise (experiment_tf32.py, evidence/tf32-original.json; 256 `mma.sync`, 255 registers, 29724 B shared, grid 216 x 128 threads; fresh-process replay byte-identical).

| seed | KDSL TF32 (ms) | eager (ms) | compile (ms) | vs the faster | allclose violations (TF32 ref) | max distance / budget |
|---|---|---|---|---|---|---|
| 20261026 | 1.93 | 4.03 | 4.29 | 2.08x | 0 | 0.0190 |
| 20261027 | 1.93 | 4.04 | 4.30 | 2.09x | 0 | 0.0190 |

- Checks at full, one batch plus one row, and zero active rows: every output within `tg_output_budget` of the TF32 source chain (device oracle on the equivalent direct convolution with a flipped weight copy), the pinned allclose against the pinned eager reference, sampled outputs exactly against the host contract mirror, every input byte (regenerated), weight byte, 4096-byte guard and inactive output.
- Small native geometries of the same forms, sanitizers: tf32-small-checks.json.

On main (`8f0357f8`) `contraction.tf32_mma` was refused, blocked by:
- the transposed weight address `channel*TAPS + ic*(OC/G*TAPS) + (TAPS-1-tap)`; the #427 template reads `channel*TERMS + t`
- padding (the equivalent convolution pads the input by `P = d*(K-1)-p`); #427 has none, #430 is adding it
- a 1D window: the #366 Conv1d template has no padding or dilation
- dilation (#430 is adding it)

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py --backend native
CUDA_VISIBLE_DEVICES= python3 bench/problems/kernelbench_conv_transpose_common/run.py --problem 74 --output OUT/checks
CUDA_VISIBLE_DEVICES=1 flock /tmp/kcert-gpu.lock python3 bench/problems/kernelbench_conv_transpose_common/reference_kernels.py --problem 74 --output OUT/kernels
PYTHONPATH=. python3 -m unittest discover -s test/local -p test_conv_transpose_packages.py
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_tf32.py --problem 74 --seed 20261026 --label seed20261026 --output OUT/74
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_tf32.py --problem 74 --seed 20261027 --label seed20261027 --output OUT/74
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/tf32_small.py --native --output OUT/small
```
