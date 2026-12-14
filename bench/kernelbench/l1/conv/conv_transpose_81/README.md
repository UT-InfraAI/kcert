# KernelBench FP32 transposed convolution, L1 #81

Part of [campaign #264](https://github.com/ut-infraai/kcert/issues/264) and [#431](https://github.com/ut-infraai/kcert/issues/431), following the conventions of [#234](https://github.com/ut-infraai/kcert/issues/234) and the standard-convolution packages (#423).
The pinned upstream model (SHA-256 `8f292796522673552a00abd3f89843964ea9e60b06770c4554c9cba602c3499e`) applies `ConvTranspose2d(32, 64, kernel_size=(3, 3), stride=(5, 5), padding=(1, 1), dilation=(2, 2), bias=False)` to an FP32 input `[16, 32, 64, 128]` (0.02 GiB).
The output is `[16, 64, 318, 638]` (0.77 GiB). Each output has 288 source terms; 2.38 G terms are present over the whole output.

**Label: win 1.90x.** seed 20261026: KDSL 1.09 ms, eager 2.09, compile 2.17; seed 20261027: KDSL 1.10 ms, eager 2.09, compile 2.18.

| stride | padding | output_padding | dilation | groups | bias |
|---|---|---|---|---|---|
| [5, 5] | [1, 1] | [0, 0] | [2, 2] | 1 | False |

## Pinned reference

The pinned evaluator compares with `torch.allclose(atol=1e-4, rtol=1e-4)` and sets no precision flags, so `cudnn.allow_tf32=True`.
On GPU 1 (reference-kernels.json), eager runs `void xmma__5x_cudnn::implicit_gemm::strided_dgrad_indexed::kernel_helper_stage_0<xmma__5x_cudnn::implicit_gemm::strided_dgrad_indexed::Params_pre_hopper>(xmma__5x_cudnn::implicit_gemm::strided_dgrad_i` (**TF32 tensor core**); warmed `torch.compile` runs **TF32 tensor core**.
Allclose violations against the pinned eager reference (viability.json, seed 20261028): TF32-rounded relation 0, strict FP32 relation 415 of 207,753,216.
The relation for this problem is the **TF32 source**.
The weight comes from the default initialization after `eval.set_seed(42)` on the CPU (`[32, 64, 3, 3]`, SHA-256 `fe98ee41ae1cc39f…`); the source takes it as a runtime input in the original layout.

## Source

The [small source](source-tf32.mlir), [contract](contract.json) and [witness](witness.json) come from the shared [generator](../conv_transpose_common/workload.py); `ConvTranspose.original(81)` gives the full shape and `source(g, rounded=False)` the strict source.
Each output is the gather form of the transposed convolution: the direct convolution of the flipped kernel over the stride-[5, 5] zero-inserted input padded by `P = d*(K-1)-p = [3, 3]`. It starts from `+0` and applies `acc = fma(rna(w), rna(x), acc)` (the strict source: `fma(w, x, acc)`) over `ic` in the group (outer) and the flipped taps (inner); an absent term is skipped with `select(inside, fma, acc)` and a `remui`-wrapped address.

## CPU checks

evidence/checks.json.gz records run.py with the native compiler (`source_core` `53f055ef31b36a10…`):
- **Original-shape intake:** admitted under `a100-tf32-mma/v1` (source SHA-256 `b9b482e0aaf9ed9e…`). `contraction.tf32_mma [108]` is refused (`unproved-premise`) by that compiler (main `8f0357f8`; see Mapping).
- Capacity 4x2x2x2x2 (rows×OC×IC×spatial), all families at rows [0, 1, 3, 4]: 52 complete callers match the integer-rational [oracle](../conv_transpose_common/reference.py) on the modeled source; on the `loop.map_output_folds_tiled` candidate 52 pass; fresh replay passes.
- Capacity 6x3x3x2x3 (rows×OC×IC×spatial), smoke families at rows [0, 1, 5, 6]: 12 complete callers match the integer-rational [oracle](../conv_transpose_common/reference.py) on the modeled source; on the `loop.map_output_folds_tiled` candidate 12 pass; fresh replay passes.

## Mapping

The TF32 source maps with the registered `contraction.tf32_mma [324]` through its phase plan (#442): the template admits the strided axis form (`remui` phase, `cmpi eq`, `divui`), and native emission selects the persistent sub-pixel kernel of `emit/Tf32PhaseConvPrinter.v`. A tile holds outputs of one depth/height phase class with every width phase as a sub-block; each output contracts over the present terms of its phase only, in source order, with `ceil(|terms(phase)|/8)` `m16n8k8` steps (`Tf32PhaseConvContraction.v`). The source chain skips absent terms with `select`, so the decomposition is exact for every value (no `0*inf` term is introduced). `Tf32PhaseConvNativeRefinement.source_api_tf32_phase_conv_refinement` bounds every output within `tq_output_budget` of the source chain under the device premise (experiment_phase.py, evidence/tf32-original.json; 24 `mma.sync`, 128 registers, 23584 B shared, grid 324 x 128 threads; fresh-process replay byte-identical).

| seed | KDSL TF32 (ms) | eager (ms) | compile (ms) | vs the faster | allclose violations (TF32 ref) | max distance / budget |
|---|---|---|---|---|---|---|
| 20261026 | 1.09 | 2.09 | 2.17 | 1.91x | 0 | 0.0269 |
| 20261027 | 1.10 | 2.09 | 2.18 | 1.90x | 0 | 0.0269 |

- Checks at full, one batch plus one row, and zero active rows: every output within `tq_output_budget` of the TF32 source chain (device oracle: the source chain term by term on the strided output slices each flipped tap reaches), the pinned allclose against the pinned eager reference, sampled outputs exactly against the host contract mirror, every input byte (regenerated), weight byte, 4096-byte guard and inactive output.
- Small native geometries of the phase forms, sanitizers: tf32-phase-small-checks.json.

On main (`8f0357f8`) `contraction.tf32_mma` was refused, blocked by:
- the transposed weight address `channel*TAPS + ic*(OC/G*TAPS) + (TAPS-1-tap)`; the #427 template reads `channel*TERMS + t`
- padding (the equivalent convolution pads the input by `P = d*(K-1)-p`); #427 has none, #430 is adding it
- dilation (#430 is adding it)
- stride: the gather form reads a zero-inserted input; it needs a stride-congruence (sub-pixel) decomposition

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py --backend native
CUDA_VISIBLE_DEVICES= python3 bench/problems/kernelbench_conv_transpose_common/run.py --problem 81 --output OUT/checks
CUDA_VISIBLE_DEVICES=1 flock /tmp/kcert-gpu.lock python3 bench/problems/kernelbench_conv_transpose_common/reference_kernels.py --problem 81 --output OUT/kernels
PYTHONPATH=. python3 -m unittest discover -s test/local -p test_conv_transpose_packages.py
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_phase.py --problem 81 --grids 324 --seed 20261026 --label seed20261026 --output OUT/81
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_phase.py --problem 81 --grids 324 --seed 20261027 --label seed20261027 --output OUT/81
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/tf32_phase_small.py --native --unlimited-stack --output OUT/small
```
