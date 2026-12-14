# KernelBench FP32 transposed convolution, L1 #69

Part of [campaign #264](https://github.com/ut-infraai/kcert/issues/264) and [#431](https://github.com/ut-infraai/kcert/issues/431), following the conventions of [#234](https://github.com/ut-infraai/kcert/issues/234) and the standard-convolution packages (#423).
The pinned upstream model (SHA-256 `6014891f7ba7a66ef05c012ab98e086b042fc10ec8a2d6af4f89b00f95861095`) applies `ConvTranspose2d(64, 128, kernel_size=(3, 5), stride=(1, 1), bias=False)` to an FP32 input `[64, 64, 128, 256]` (0.50 GiB).
The output is `[64, 128, 130, 260]` (1.03 GiB). Each output has 960 source terms; 257.70 G terms are present over the whole output.

**Label: parity, 0.976–0.977× (#475).** The NHWC TF32 pipeline in [kernelbench_conv_standard](../conv_standard/README.md) runs 7.14 ms against eager 6.97 ms (evidence). Refer to [KernelBench results](../../../../../docs/KERNELBENCH_RESULTS.md).

The earlier #468 label follows; #475 supersedes it. **Earlier label: below 0.57x.** seed 20261026: KDSL pipeline 11.73 ms, eager 6.66, compile 7.44; seed 20261027: KDSL pipeline 11.65 ms, eager 6.67, compile 7.45.

| stride | padding | output_padding | dilation | groups | bias |
|---|---|---|---|---|---|
| [1, 1] | [0, 0] | [0, 0] | [1, 1] | 1 | False |

## Pinned reference

The pinned evaluator compares with `torch.allclose(atol=1e-4, rtol=1e-4)` and sets no precision flags, so `cudnn.allow_tf32=True`.
On GPU 1 (reference-kernels.json), eager runs `sm80_xmma_dgrad_implicit_gemm_tf32f32_tf32f32_f32_nhwckrsc_nhwc_tilesize128x128x16_stage4_warpsize2x2x1_g1_tensor16x8x8_execute_kernel__5x_cudnn` (**TF32 tensor core**); warmed `torch.compile` runs **TF32 tensor core**.
Allclose violations against the pinned eager reference (viability.json, seed 20261028): TF32-rounded relation 0, strict FP32 relation 23,373,637 of 276,889,600.
The relation for this problem is the **TF32 source**.
The weight comes from the default initialization after `eval.set_seed(42)` on the CPU (`[64, 128, 3, 5]`, SHA-256 `4300bc637c5990f2…`); the source takes it as a runtime input in the original layout.

## Source

The [small source](source-tf32.mlir), [contract](contract.json) and [witness](witness.json) come from the shared [generator](../conv_transpose_common/workload.py); `ConvTranspose.original(69)` gives the full shape and `source(g, rounded=False)` the strict source.
Each output is the gather form of the transposed convolution: the direct convolution of the flipped kernel over the stride-[1, 1] zero-inserted input padded by `P = d*(K-1)-p = [2, 4]`. It starts from `+0` and applies `acc = fma(rna(w), rna(x), acc)` (the strict source: `fma(w, x, acc)`) over `ic` in the group (outer) and the flipped taps (inner); an absent term is skipped with `select(inside, fma, acc)` and a `remui`-wrapped address.
With stride 1 and one group, the source is the #423 padded-conv source of `Conv(padding=[2, 4], dilation=[1, 1])` except the weight address (tested in [test_conv_transpose_packages.py](../../../../../test/local/test_conv_transpose_packages.py)).

## CPU checks

evidence/checks.json.gz records run.py with the native compiler (`source_core` `53f055ef31b36a10…`):
- **Original-shape intake:** admitted under `a100-tf32-mma/v1` (source SHA-256 `c522d8812979c875…`). `contraction.tf32_mma [108]` is refused (`unproved-premise`) by that compiler (main `8f0357f8`; see Mapping).
- Capacity 4x2x2x2x2 (rows×OC×IC×spatial), all families at rows [0, 1, 3, 4]: 52 complete callers match the integer-rational [oracle](../conv_transpose_common/reference.py) on the modeled source; on the `loop.map_output_folds_tiled` candidate 52 pass; fresh replay passes.
- Capacity 6x3x3x2x3 (rows×OC×IC×spatial), smoke families at rows [0, 1, 5, 6]: 12 complete callers match the integer-rational [oracle](../conv_transpose_common/reference.py) on the modeled source; on the `loop.map_output_folds_tiled` candidate 12 pass; fresh replay passes.

## Mapping

The TF32 source maps with the registered `contraction.tf32_mma [216]` (#431). The TF32 conv pass reads the weight in its original transposed layout through the flipped weight-layout field (`Tf32ConvContraction.tg_weight_flipped`: `(ic*OC + oc)*TAPS + (TAPS-1-tap)`), with the #430 padding; native emission selects the looped tensor-core kernel of `emit/Tf32ConvPrinter.v`, covered by `Tf32ConvNativeRefinement.source_api_tf32_conv_refinement` under the device premise (experiment_tf32.py, evidence/tf32-original.json; 256 `mma.sync`, 255 registers, 39452 B shared, grid 216 x 128 threads; fresh-process replay byte-identical).

| seed | KDSL TF32 (ms) | eager (ms) | compile (ms) | vs the faster | allclose violations (TF32 ref) | max distance / budget |
|---|---|---|---|---|---|---|
| 20261026 | 14.08 | 6.62 | 7.51 | 0.47x | 0 | 0.0062 |
| 20261027 | 14.03 | 6.68 | 7.61 | 0.48x | 0 | 0.0062 |

- Checks at full, one batch plus one row, and zero active rows: every output within `tg_output_budget` of the TF32 source chain (device oracle on the equivalent direct convolution with a flipped weight copy), the pinned allclose against the pinned eager reference, sampled outputs exactly against the host contract mirror, every input byte (regenerated), weight byte, 4096-byte guard and inactive output.
- Small native geometries of the same forms, sanitizers: tf32-small-checks.json.

On main (`8f0357f8`) `contraction.tf32_mma` was refused, blocked by:
- the transposed weight address `channel*TAPS + ic*(OC/G*TAPS) + (TAPS-1-tap)`; the #427 template reads `channel*TERMS + t`
- padding (the equivalent convolution pads the input by `P = d*(K-1)-p`); #427 has none, #430 is adding it

### Weight pre-layout pipeline (#443)

A checked mixed `SourcePipeline` ([prelayout.py](../conv_transpose_common/prelayout.py), experiment_pipeline.py, evidence/tf32-pipeline-original.json):
- stage 0 (`exact`, `loop.parallelize [12] [480, 256]`): the pre-layout, a pure gather of the caller's `[IC, OC, K...]` weight into a `[OC, IC, K...]` reversed-tap workspace, writing `tf32-rna/v1` of every word (#454; stage 1 rounds its weight words again, and the rounding is idempotent, so the composed source chain is unchanged) (relation `bitwise/v1`);
- stage 1 (`a100-tf32-mma/v1`, `contraction.tf32_mma [216]`): the padded direct convolution on the pre-laid weight, whose weight view the pipeline declares as produced by stage 0 (relation `tf32-conv-output-budget/v1`, `Tf32PipelineStage.tg_mixed_stage_sound`). Native emission selects the split-class kernel of `emit/Tf32ConvPrinter.v` (16-byte A copies, aligned input staging, interior tiles without the per-chunk row test, fitted slots; #454: B fragments rounded in registers, and no A rounding when every weight is a TF32 word, as stage 0 makes them): 256 `mma.sync`, 255 registers, 39452 B shared, grid 216 x 128 threads.
- Both verified stage cubins run in order in one device-event scope; the pipeline checker validates the caller at the actual device addresses for every activity; fresh-process replay of the pipeline record and both emissions.

| seed | KDSL pipeline (ms) | eager (ms) | compile (ms) | vs the faster | allclose violations (TF32 ref) | max distance / budget |
|---|---|---|---|---|---|---|
| 20261026 | 11.73 | 6.66 | 7.44 | 0.57x | 0 | 0.0062 |
| 20261027 | 11.65 | 6.67 | 7.45 | 0.57x | 0 | 0.0062 |

- Checks at full, one batch plus one row, and zero active rows: the workspace bitwise the pre-laid weight; every output within `tg_output_budget` of the TF32 source chain; the pinned allclose; sampled outputs exactly against the host contract mirror; every input, weight and workspace byte, every 4096-byte guard and every inactive output.

**Ceiling (#443, measurement only, tf32-s1b-ceilings.json):** the pre-padded all-interior proxy reaches 0.66x of the faster baseline, and 0.66x with the in-place rounding removed (an unreachable bound); the #443 direct split-class kernel reaches 0.60x. Below 0.95x either way, so #443 stops on this problem.

**Ceiling proxy (not a result):** the registered #427 kernel on the pre-padded, flipped-weight equivalent convolution runs in 9.88 ms against eager 6.54 and compile 7.50 (0.66x); its caller is narrower (padded and flipped copies outside the scope), so it only bounds what the in-pass mapping can reach.

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py --backend native
CUDA_VISIBLE_DEVICES= python3 bench/problems/kernelbench_conv_transpose_common/run.py --problem 69 --output OUT/checks
CUDA_VISIBLE_DEVICES=1 flock /tmp/kcert-gpu.lock python3 bench/problems/kernelbench_conv_transpose_common/reference_kernels.py --problem 69 --output OUT/kernels
PYTHONPATH=. python3 -m unittest discover -s test/local -p test_conv_transpose_packages.py
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_pipeline.py --problem 69 --grid 216 --seed 20261026 --label pipeline-s20261026 --output OUT/pipe69 --rounded-prelayout
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_pipeline.py --problem 69 --grid 216 --seed 20261027 --label pipeline-s20261027 --output OUT/pipe69 --rounded-prelayout
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_tf32.py --problem 69 --seed 20261026 --label seed20261026 --output OUT/69
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_tf32.py --problem 69 --seed 20261027 --label seed20261027 --output OUT/69
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/tf32_small.py --native --output OUT/small
```
