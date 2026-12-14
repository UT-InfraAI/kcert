# KernelBench FP32 transposed convolution, L1 #71

Part of [campaign #264](https://github.com/ut-infraai/kcert/issues/264) and [#431](https://github.com/ut-infraai/kcert/issues/431), following the conventions of [#234](https://github.com/ut-infraai/kcert/issues/234) and the standard-convolution packages (#423).
The pinned upstream model (SHA-256 `02bb0b2e7744eb4c7d6576e135400b03da21efa4b999cef2ab4e5a44f49fd295`) applies `ConvTranspose2d(32, 32, kernel_size=(3, 3), stride=(1, 1), bias=False)` to an FP32 input `[8, 32, 512, 1024]` (0.50 GiB).
The output is `[8, 32, 514, 1026]` (0.50 GiB). Each output has 288 source terms; 38.65 G terms are present over the whole output.

**Label: win 1.02x.** seed 20261026: KDSL 3.12 ms, eager 3.20, compile 4.19; seed 20261027: KDSL 3.13 ms, eager 3.20, compile 4.19.

| stride | padding | output_padding | dilation | groups | bias |
|---|---|---|---|---|---|
| [1, 1] | [0, 0] | [0, 0] | [1, 1] | 1 | False |

## Pinned reference

The pinned evaluator compares with `torch.allclose(atol=1e-4, rtol=1e-4)` and sets no precision flags, so `cudnn.allow_tf32=True`.
On GPU 1 (reference-kernels.json), eager runs `void cudnn::winograd::generateWinogradTilesKernel<0, float, float>(cudnn::winograd::GenerateWinogradTilesParams<float, float>); _5x_cudnn_ampere_scudnn_winograd_128x128_ldg1_ldg4_relu_tile148t_nt_v1` (**FP32 (no TF32 marker)**); warmed `torch.compile` runs **TF32 tensor core**.
Allclose violations against the pinned eager reference (viability.json, seed 20261028): TF32-rounded relation 21,743,479, strict FP32 relation 0 of 135,005,184.
The relation for this problem is the **strict FP32 source**.
The weight comes from the default initialization after `eval.set_seed(42)` on the CPU (`[32, 32, 3, 3]`, SHA-256 `5301352f7700567f…`); the source takes it as a runtime input in the original layout.

## Source

The [small source](source-tf32.mlir), [contract](contract.json) and [witness](witness.json) come from the shared [generator](../conv_transpose_common/workload.py); `ConvTranspose.original(71)` gives the full shape and `source(g, rounded=False)` the strict source.
Each output is the gather form of the transposed convolution: the direct convolution of the flipped kernel over the stride-[1, 1] zero-inserted input padded by `P = d*(K-1)-p = [2, 2]`. It starts from `+0` and applies `acc = fma(rna(w), rna(x), acc)` (the strict source: `fma(w, x, acc)`) over `ic` in the group (outer) and the flipped taps (inner); an absent term is skipped with `select(inside, fma, acc)` and a `remui`-wrapped address.
With stride 1 and one group, the source is the #423 padded-conv source of `Conv(padding=[2, 2], dilation=[1, 1])` except the weight address (tested in [test_conv_transpose_packages.py](../../../../../test/local/test_conv_transpose_packages.py)).

## CPU checks

evidence/checks.json.gz records run.py with the native compiler (`source_core` `53f055ef31b36a10…`):
- **Original-shape intake:** admitted under `a100-tf32-mma/v1` (source SHA-256 `063ab05079c4245c…`). `contraction.tf32_mma [108]` is refused (`unproved-premise`) by that compiler (main `8f0357f8`; see Mapping).
- Capacity 4x2x2x2x2 (rows×OC×IC×spatial), all families at rows [0, 1, 3, 4]: 52 complete callers match the integer-rational [oracle](../conv_transpose_common/reference.py) on the modeled source; on the `loop.map_output_folds_tiled` candidate 52 pass; fresh replay passes.
- Capacity 6x3x3x2x3 (rows×OC×IC×spatial), all families at rows [0, 1, 5, 6]: 52 complete callers match the integer-rational [oracle](../conv_transpose_common/reference.py) on the modeled source; on the `loop.map_output_folds_tiled` candidate 52 pass; fresh replay passes.

## Mapping

`contraction.tf32_mma` is blocked by:
- the pinned reference runs FP32 (cuDNN picks no TF32 kernel), so a TF32 relation fails the pinned criterion

### Fused FP32 Winograd (#466)

The [Winograd source](../conv_transpose_common/winograd.py) states the algorithm with its operation order: every output computes the input transform `B^T d B` of its tile's 4x4 patch, the weight transform `G g G^T`, the 16 transformed-domain FMA chains over `ic` ascending from `+0`, and the output transform `A^T M A`, each one FP32 operation in the written order. Under the exact policy it maps with the registered `contraction.ordered_fp32_conv [2, 1, 216]` (`[TR, groups, grid]`), and native emission selects the fused kernel of `emit/WinogradConvPrinter.v`: a tile is a `TR x 32/TR` block of 2x2 output tiles of one batch for all 32 output channels, computed once for its outputs. `WinogradConvRefinement.source_api_winograd_conv_refinement` is exact and has no device premise; `WinogradValueError.wg_value_error` bounds every declared word against the exact convolution (`PolicyWinograd.winograd_output_error`) (evidence/winograd-construction.json; 128 registers, 46592 B static shared, 0 B dynamic, grid 216 x 256 threads; fresh-process replay byte-identical).

| seed | KDSL Winograd (ms) | eager (ms) | compile (ms) | vs the faster | outputs differing from the source word | allclose violations |
|---|---|---|---|---|---|---|
| 20261026 | 3.12 | 3.20 | 4.19 | 1.03x | 0 | 0 |
| 20261027 | 3.13 | 3.20 | 4.19 | 1.02x | 0 | 0 |

- Checks at full, one batch plus one row, and zero active rows: every output bitwise equal to the source word (device oracle: the transforms as FP32 torch operations in source order, each FMA an exact FP64 product, TwoSum, round-to-odd and one FP32 rounding), the pinned allclose against the pinned eager reference, every input byte (regenerated), weight byte, 4096-byte guard and inactive output (winograd/native_check.py).
- Small native geometries (pad0, pad1, pad2: equivalent paddings 0, 1 and 2): evidence/winograd-native-small.json; compute-sanitizer (evidence/winograd-sanitizer.json, 2023.3.1.0): memcheck ERROR SUMMARY: 0 errors (48 cases), racecheck RACECHECK SUMMARY: 0 hazards displayed (0 errors, 0 warnings) (48 cases), synccheck ERROR SUMMARY: 0 errors (48 cases), initcheck ERROR SUMMARY: 0 errors (48 cases).
- The feasibility prototypes and the bound calculator are in winograd/ (hand-written, unverified, never a result).
- **Certified against the pinned criterion.** `NumericalPolicy.cv71_allclose` ([NumericalPolicy.v](../../../../../src/policies/kernelbench_conv_transpose_71/NumericalPolicy.v)) proves `|v - exact| <= 1e-4` (hence `<= 1e-4 + 1e-4 |exact|`) against the exact real convolution for every output whose words are finite with magnitude at most 2^20 and whose four transform envelopes (`sum Vb Ub`, `sum |partial sums|`, `sum Vb`, `|M|` over the output footprint) are at most 42, 53, 700 and 3. The envelopes are properties of the pinned inputs, not of the contract: winograd/certify_bound.py evaluates them in FP64 with slack on every output of both seeds (maxima 41.16, 52.04, 697.2, 2.744); the proved per-output bound is at most 0.204 of the criterion (winograd-bound-seed20261026.json, winograd-bound-seed20261027.json). The two seeds share 7 of their 8 per-batch generator seeds (seed + batch). The weights are signed, so the relative term gives nothing near cancelling outputs; the certificate uses the absolute `1e-4` alone.

## Direct FP32 source through Winograd

The numerical pass accepts the explicit-phase spelling of the direct FP32 gather and emits the #466 fused kernel. On an A100 it passed the pinned eager gate on all 135,005,184 outputs per seed. Against a strict direct FP32 FMA oracle, the largest absolute differences were 1.25e-6 and 1.31e-6. On both seeds every difference was below 2% of a downward-rounded lower bound on the per-output budget. The runner also checks the input, weights, and guard bytes after launch. Seed 20261026 · Seed 20261027 · [Pass contract](../../../../../src/forms/winograd_f2x2_3x3/README.md)

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py --backend native
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_71/winograd/direct_check.py --output OUT/direct-winograd
CUDA_VISIBLE_DEVICES= python3 bench/problems/kernelbench_conv_transpose_common/run.py --problem 71 --output OUT/checks
CUDA_VISIBLE_DEVICES=1 flock /tmp/kcert-gpu.lock python3 bench/problems/kernelbench_conv_transpose_common/reference_kernels.py --problem 71 --output OUT/kernels
PYTHONPATH=. python3 -m unittest discover -s test/local -p test_conv_transpose_packages.py
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_71/winograd/native_check.py --launches 2:1:216,4:1:216 --seed 20261026 --label winograd-original-seed20261026 --output OUT/winograd
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_71/winograd/native_check.py --launches 2:1:216,4:1:216 --seed 20261027 --label winograd-original-seed20261027 --output OUT/winograd
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_71/winograd/native_check.py --small pad0 --launches 2:1:4,8:1:1 --label small-pad0 --output OUT/winograd-pad0
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_71/winograd/native_check.py --small pad1 --launches 2:1:5,4:1:2 --label small-pad1 --output OUT/winograd-pad1
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_71/winograd/native_check.py --small pad2 --launches 2:1:3,4:1:7 --label small-pad2 --output OUT/winograd-pad2
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_71/winograd/sanitize.py --prepare OUT/sanitize
CUDA_VISIBLE_DEVICES=1 timeout 3600 flock /tmp/kcert-gpu.lock compute-sanitizer --tool TOOL --launch-timeout 0 --target-processes application-only python3 bench/problems/kernelbench_conv_transpose_71/winograd/sanitize.py --launch OUT/sanitize
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_71/winograd/certify_bound.py --seed 20261026 --out OUT/bound
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_71/winograd/certify_bound.py --seed 20261027 --out OUT/bound
PYTHONPATH=. python3 test/local/test_winograd_source.py
python3 test/compiler/test_winograd_conv_source_api.py
```
