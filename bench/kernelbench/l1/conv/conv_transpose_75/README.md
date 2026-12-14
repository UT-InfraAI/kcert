# KernelBench FP32 transposed convolution, L1 #75

Part of [campaign #264](https://github.com/ut-infraai/kcert/issues/264) and [#431](https://github.com/ut-infraai/kcert/issues/431), following the conventions of [#234](https://github.com/ut-infraai/kcert/issues/234) and the standard-convolution packages (#423).
The pinned upstream model (SHA-256 `1926419776cf1be2030acb76de1e4a78d3cb8b8f172ffa74786bf3947a4c2bca`) applies `ConvTranspose2d(32, 64, kernel_size=(3, 5), stride=(2, 3), padding=(1, 2), dilation=(2, 1), groups=4, bias=False)` to an FP32 input `[16, 32, 128, 256]` (0.06 GiB).
The output is `[16, 64, 257, 766]` (0.75 GiB). Each output has 120 source terms; 3.99 G terms are present over the whole output.

**Label: win 26.07x.** seed 20261026: KDSL 1.91 ms, eager 49.84, compile 49.98; seed 20261027: KDSL 1.91 ms, eager 49.90, compile 50.09.

| stride | padding | output_padding | dilation | groups | bias |
|---|---|---|---|---|---|
| [2, 3] | [1, 2] | [0, 0] | [2, 1] | 4 | False |

## Pinned reference

The pinned evaluator compares with `torch.allclose(atol=1e-4, rtol=1e-4)` and sets no precision flags, so `cudnn.allow_tf32=True`.
On GPU 1 (reference-kernels.json), eager runs `void cudnn::cnn::dgrad2d_grouped_direct_kernel<float, int, float, float, false, true, 0, 0>(cudnn::cnn::DgradGroupedDirectParams, float const*, float const*, float*, float, float)` (**FP32 (no TF32 marker)**); warmed `torch.compile` runs **FP32 (no TF32 marker)**.
Allclose violations against the pinned eager reference (viability.json, seed 20261028): TF32-rounded relation 383,723, strict FP32 relation 0 of 201,586,688.
The relation for this problem is the **strict FP32 source**.
The weight comes from the default initialization after `eval.set_seed(42)` on the CPU (`[32, 16, 3, 5]`, SHA-256 `88d34783fda60d90…`); the source takes it as a runtime input in the original layout.

## Source

The [small source](source-tf32.mlir), [contract](contract.json) and [witness](witness.json) come from the shared [generator](../conv_transpose_common/workload.py); `ConvTranspose.original(75)` gives the full shape and `source(g, rounded=False)` the strict source.
Each output is the gather form of the transposed convolution: the direct convolution of the flipped kernel over the stride-[2, 3] zero-inserted input padded by `P = d*(K-1)-p = [3, 2]`. It starts from `+0` and applies `acc = fma(rna(w), rna(x), acc)` (the strict source: `fma(w, x, acc)`) over `ic` in the group (outer) and the flipped taps (inner); an absent term is skipped with `select(inside, fma, acc)` and a `remui`-wrapped address.

## CPU checks

evidence/checks.json.gz records run.py with the native compiler (`source_core` `53f055ef31b36a10…`):
- **Original-shape intake:** admitted under `a100-tf32-mma/v1` (source SHA-256 `4edf356162ce387a…`). `contraction.tf32_mma [108]` is refused (`unproved-premise`) by that compiler (main `8f0357f8`; see Mapping).
- Capacity 8x4x4x2x2 (rows×OC×IC×spatial), all families at rows [0, 1, 7, 8]: 52 complete callers match the integer-rational [oracle](../conv_transpose_common/reference.py) on the modeled source; on the `loop.map_output_folds_tiled` candidate 52 pass; fresh replay passes.
- Capacity 16x8x8x2x3 (rows×OC×IC×spatial), smoke families at rows [0, 1, 15, 16]: 12 complete callers match the integer-rational [oracle](../conv_transpose_common/reference.py) on the modeled source; on the `loop.map_output_folds_tiled` candidate 12 pass; fresh replay passes.
- **Strict source** (evidence/strict-checks.json.gz): intake admitted under `exact`; 52 callers on the modeled source and the mapped candidate; 12 callers on the modeled source and the mapped candidate; fresh replay passes.

## Mapping

The strict source under the exact policy, mapped with the registered `loop.map_output_folds_tiled [rows, block, 1]` (experiment_strict.py, evidence/strict-original.json):
- every original-shape output is bitwise equal to an independent device source chain at full, OC+1 and 0 active rows; 0 pinned-allclose violations; every input byte (regenerated), weight byte, inactive output and 4096-byte guard checked; fresh-process replay byte-identical;
- native small callers (evidence/native-small-strict.json): 104 complete cases against the strict oracle; compute-sanitizer memcheck: ERROR SUMMARY: 0 errors, racecheck: RACECHECK SUMMARY: 0 hazards displayed (0 errors, 0 warnings), synccheck: ERROR SUMMARY: 0 errors.
`contraction.tf32_mma` is blocked by:
- groups
- the pinned reference runs FP32 (cuDNN picks no TF32 kernel), so a TF32 relation fails the pinned criterion

### Exact phase schedule (#453)

The strict source under the exact policy maps with the registered `contraction.ordered_fp32_conv [8, 64, 12, 192, 33792]` (`[MB, C, TR, NT, grid]`): the strict grouped phase template (`analyses/ordered_phase/OrderedPhaseTemplate.v`) and native emission of the persistent CUDA-core kernel of `emit/OrderedPhaseConvPrinter.v`. A tile is `MB` output channels of one group, one batch, one phase class `o mod s` and a `TR x C` rectangle of one phase-domain plane; each output runs the source's own `select(inside, fma(w, x, acc), acc)` over the terms of its phase class only, in source order, so the decomposition is exact for every value (`OrderedPhaseShape.xq_phase_chain_source`). `OrderedPhaseConvRefinement.source_api_ordered_phase_conv_refinement` is exact and has no device premise (experiment_phase_exact.py, evidence/exact-phase-construction.json; 70 registers, 2304 B shared, grid 33792 x 192 threads; fresh-process replay byte-identical).

| seed | KDSL exact (ms) | eager (ms) | compile (ms) | vs the faster | outputs differing from the source chain | allclose violations |
|---|---|---|---|---|---|---|
| 20261026 | 1.91 | 49.84 | 49.98 | 26.11x | 0 | 0 |
| 20261027 | 1.91 | 49.90 | 50.09 | 26.07x | 0 | 0 |

- Checks at full, one batch plus one row, and zero active rows: every output bitwise equal to the strict source chain (device oracle: exact FP64 product, TwoSum, round-to-odd, one FP32 rounding, per term in source order on the strided output slices each flipped tap reaches), the pinned allclose against the pinned eager reference, every input byte (regenerated), weight byte, 4096-byte guard and inactive output (evidence).
- Small native geometries of the #72 and #75 forms, 1D, stride 3 and output padding, refusals: exact-phase-small-checks.json; compute-sanitizer: exact-phase-sanitizer.json.
- compute-sanitizer on this module at the registered tile, reduced batch and extent (evidence/exact-phase-sanitizer.json, `phase_exact_sanitize.py --shapes 75`, 20 cases per tool): memcheck ERROR SUMMARY: 0 errors, racecheck RACECHECK SUMMARY: 0 hazards displayed (0 errors, 0 warnings), synccheck ERROR SUMMARY: 0 errors.
- This replaces the `loop.map_output_folds_tiled` schedule above as the label (23.12 ms, 23.16 ms).

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py --backend native
CUDA_VISIBLE_DEVICES= python3 bench/problems/kernelbench_conv_transpose_common/run.py --problem 75 --output OUT/checks
CUDA_VISIBLE_DEVICES=1 flock /tmp/kcert-gpu.lock python3 bench/problems/kernelbench_conv_transpose_common/reference_kernels.py --problem 75 --output OUT/kernels
PYTHONPATH=. python3 -m unittest discover -s test/local -p test_conv_transpose_packages.py
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_phase_exact.py --problem 75 --launches 8:64:12:192:33792,8:32:24:192:36864 --seed 20261026 --label original-75-seed20261026 --output OUT/75
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_phase_exact.py --problem 75 --launches 8:64:12:192:33792,8:32:24:192:36864 --seed 20261027 --label original-75-seed20261027 --output OUT/75
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/phase_exact_small.py --native --output OUT/small
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/phase_exact_sanitize.py --prepare OUT/sanitize
CUDA_VISIBLE_DEVICES=1 timeout 3600 flock /tmp/kcert-gpu.lock compute-sanitizer --tool memcheck --launch-timeout 0 --target-processes application-only python3 bench/problems/kernelbench_conv_transpose_common/phase_exact_sanitize.py --launch OUT/sanitize
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/phase_exact_sanitize.py --shapes 75 --prepare OUT/sanitize-75
CUDA_VISIBLE_DEVICES=1 timeout 3600 flock /tmp/kcert-gpu.lock compute-sanitizer --tool memcheck --launch-timeout 0 --target-processes application-only python3 bench/problems/kernelbench_conv_transpose_common/phase_exact_sanitize.py --launch OUT/sanitize-75
CUDA_VISIBLE_DEVICES= python3 bench/problems/kernelbench_conv_transpose_common/run.py --strict --problem 75 --output OUT/checks
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_strict.py --problem 75 --plans 256:1,128:1,512:1 --seed 20261026 --output OUT/strict
CUDA_VISIBLE_DEVICES=1 flock /tmp/kcert-gpu.lock python3 bench/problems/kernelbench_conv_transpose_common/native_small_strict.py --problem 75 --output OUT/native
```
