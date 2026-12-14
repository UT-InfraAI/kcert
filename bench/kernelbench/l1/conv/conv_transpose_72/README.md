# KernelBench FP32 transposed convolution, L1 #72

Part of [campaign #264](https://github.com/ut-infraai/kcert/issues/264) and [#431](https://github.com/ut-infraai/kcert/issues/431), following the conventions of [#234](https://github.com/ut-infraai/kcert/issues/234) and the standard-convolution packages (#423).
The pinned upstream model (SHA-256 `e157db716a0915aa5ce7a23dc4c4b249e856cba1980cfd21c335630577382dc1`) applies `ConvTranspose3d(32, 32, kernel_size=(3, 5, 7), stride=(2, 2, 2), padding=(1, 2, 3), output_padding=(1, 1, 1), groups=4, bias=False)` to an FP32 input `[8, 32, 12, 24, 48]` (0.01 GiB).
The output is `[8, 32, 24, 48, 96]` (0.11 GiB). Each output has 840 source terms; 2.77 G terms are present over the whole output.

**Label: win 8.19x.** seed 20261026: KDSL 0.56 ms, eager 4.60, compile 4.91; seed 20261027: KDSL 0.53 ms, eager 4.33, compile 4.40.

| stride | padding | output_padding | dilation | groups | bias |
|---|---|---|---|---|---|
| [2, 2, 2] | [1, 2, 3] | [1, 1, 1] | [1, 1, 1] | 4 | False |

## Pinned reference

The pinned evaluator compares with `torch.allclose(atol=1e-4, rtol=1e-4)` and sets no precision flags, so `cudnn.allow_tf32=True`.
On GPU 1 (reference-kernels.json), eager runs `void cudnn::engines_precompiled::setTensor5d_kernel<float, float, 8, 8, 8>(cudnnTensorStruct, float*, float); void convolveNd_dgrad_float_engine<float, 3, 128, 6, 8, 3, 3, 5, false>(int, int, int, flo` (**FP32 (no TF32 marker)**); warmed `torch.compile` runs **FP32 (no TF32 marker)**.
Allclose violations against the pinned eager reference (viability.json, seed 20261028): TF32-rounded relation 65,888, strict FP32 relation 0 of 28,311,552.
The relation for this problem is the **strict FP32 source**.
The weight comes from the default initialization after `eval.set_seed(42)` on the CPU (`[32, 8, 3, 5, 7]`, SHA-256 `a6cbd12ad9b89092…`); the source takes it as a runtime input in the original layout.

## Source

The [small source](source-tf32.mlir), [contract](contract.json) and [witness](witness.json) come from the shared [generator](../conv_transpose_common/workload.py); `ConvTranspose.original(72)` gives the full shape and `source(g, rounded=False)` the strict source.
Each output is the gather form of the transposed convolution: the direct convolution of the flipped kernel over the stride-[2, 2, 2] zero-inserted input padded by `P = d*(K-1)-p = [1, 2, 3]`. It starts from `+0` and applies `acc = fma(rna(w), rna(x), acc)` (the strict source: `fma(w, x, acc)`) over `ic` in the group (outer) and the flipped taps (inner); an absent term is skipped with `select(inside, fma, acc)` and a `remui`-wrapped address.

## CPU checks

evidence/checks.json.gz records run.py with the native compiler (`source_core` `53f055ef31b36a10…`):
- **Original-shape intake:** admitted under `a100-tf32-mma/v1` (source SHA-256 `55770152131fade5…`). `contraction.tf32_mma [108]` is refused (`unproved-premise`) by that compiler (main `8f0357f8`; see Mapping).
- Capacity 8x4x4x2x2x2 (rows×OC×IC×spatial), smoke families at rows [0, 1, 8]: 9 complete callers match the integer-rational [oracle](../conv_transpose_common/reference.py) on the modeled source; on the `loop.map_output_folds_tiled` candidate 9 pass; fresh replay passes.
- Capacity 16x8x8x2x2x3: not run (beyond the CPU check budget (150000 modeled terms per capacity)).

## Mapping

`contraction.tf32_mma` is blocked by:
- groups
- the pinned reference runs FP32 (cuDNN picks no TF32 kernel), so a TF32 relation fails the pinned criterion

### Exact phase schedule (#453)

The strict source under the exact policy maps with the registered `contraction.ordered_fp32_conv [8, 48, 8, 96, 9216]` (`[MB, C, TR, NT, grid]`): the strict grouped phase template (`analyses/ordered_phase/OrderedPhaseTemplate.v`) and native emission of the persistent CUDA-core kernel of `emit/OrderedPhaseConvPrinter.v`. A tile is `MB` output channels of one group, one batch, one phase class `o mod s` and a `TR x C` rectangle of one phase-domain plane; each output runs the source's own `select(inside, fma(w, x, acc), acc)` over the terms of its phase class only, in source order, so the decomposition is exact for every value (`OrderedPhaseShape.xq_phase_chain_source`). `OrderedPhaseConvRefinement.source_api_ordered_phase_conv_refinement` is exact and has no device premise (experiment_phase_exact.py, evidence/exact-phase-construction.json; 64 registers, 9216 B shared, grid 9216 x 96 threads; fresh-process replay byte-identical).

| seed | KDSL exact (ms) | eager (ms) | compile (ms) | vs the faster | outputs differing from the source chain | allclose violations |
|---|---|---|---|---|---|---|
| 20261026 | 0.56 | 4.60 | 4.91 | 8.20x | 0 | 0 |
| 20261027 | 0.53 | 4.33 | 4.40 | 8.19x | 0 | 0 |

- Checks at full, one batch plus one row, and zero active rows: every output bitwise equal to the strict source chain (device oracle: exact FP64 product, TwoSum, round-to-odd, one FP32 rounding, per term in source order on the strided output slices each flipped tap reaches), the pinned allclose against the pinned eager reference, every input byte (regenerated), weight byte, 4096-byte guard and inactive output (evidence).
- Small native geometries of the #72 and #75 forms, 1D, stride 3 and output padding, refusals: exact-phase-small-checks.json; compute-sanitizer: exact-phase-sanitizer.json.

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py --backend native
CUDA_VISIBLE_DEVICES= python3 bench/problems/kernelbench_conv_transpose_common/run.py --problem 72 --output OUT/checks
CUDA_VISIBLE_DEVICES=1 flock /tmp/kcert-gpu.lock python3 bench/problems/kernelbench_conv_transpose_common/reference_kernels.py --problem 72 --output OUT/kernels
PYTHONPATH=. python3 -m unittest discover -s test/local -p test_conv_transpose_packages.py
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_phase_exact.py --problem 72 --launches 8:16:24:96:9216,8:48:8:96:9216 --seed 20261026 --label original-72-seed20261026 --output OUT/72
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_phase_exact.py --problem 72 --launches 8:16:24:96:9216,8:48:8:96:9216 --seed 20261027 --label original-72-seed20261027 --output OUT/72
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/phase_exact_small.py --native --output OUT/small
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/phase_exact_sanitize.py --prepare OUT/sanitize
CUDA_VISIBLE_DEVICES=1 timeout 3600 flock /tmp/kcert-gpu.lock compute-sanitizer --tool memcheck --launch-timeout 0 --target-processes application-only python3 bench/problems/kernelbench_conv_transpose_common/phase_exact_sanitize.py --launch OUT/sanitize
```
