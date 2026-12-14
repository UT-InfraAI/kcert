# KernelBench FP32 transposed convolution, L1 #70

Part of [campaign #264](https://github.com/ut-infraai/kcert/issues/264) and [#431](https://github.com/ut-infraai/kcert/issues/431), following the conventions of [#234](https://github.com/ut-infraai/kcert/issues/234) and the standard-convolution packages (#423).
The pinned upstream model (SHA-256 `8b56475485149dc43e7475f12434b687dbd9f05fa10738cf7595337aff7adff3`) applies `ConvTranspose3d(48, 24, kernel_size=(3, 3, 3), stride=(1, 1, 1), bias=False)` to an FP32 input `[8, 48, 96, 96, 96]` (1.27 GiB).
The output is `[8, 24, 98, 98, 98]` (0.67 GiB). Each output has 1296 source terms; 220.15 G terms are present over the whole output.

**Label: win 1.15x.** seed 20261026: KDSL pipeline 17.13 ms, eager 19.72, compile 19.85; seed 20261027: KDSL pipeline 17.14 ms, eager 19.72, compile 19.81.

| stride | padding | output_padding | dilation | groups | bias |
|---|---|---|---|---|---|
| [1, 1, 1] | [0, 0, 0] | [0, 0, 0] | [1, 1, 1] | 1 | False |

## Pinned reference

The pinned evaluator compares with `torch.allclose(atol=1e-4, rtol=1e-4)` and sets no precision flags, so `cudnn.allow_tf32=True`.
On GPU 1 (reference-kernels.json), eager runs `sm80_xmma_dgrad_implicit_gemm_tf32f32_tf32f32_f32_nhwckrsc_nhwc_tilesize256x64x32_stage3_warpsize4x2x1_g1_tensor16x8x8_execute_kernel__5x_cudnn` (**TF32 tensor core**); warmed `torch.compile` runs **TF32 tensor core**.
Allclose violations against the pinned eager reference (viability.json, seed 20261028): TF32-rounded relation 0, strict FP32 relation 52,053,830 of 180,708,864.
The relation for this problem is the **TF32 source**.
The weight comes from the default initialization after `eval.set_seed(42)` on the CPU (`[48, 24, 3, 3, 3]`, SHA-256 `446b380164789a92…`); the source takes it as a runtime input in the original layout.

## Source

The [small source](source-tf32.mlir), [contract](contract.json) and [witness](witness.json) come from the shared [generator](../conv_transpose_common/workload.py); `ConvTranspose.original(70)` gives the full shape and `source(g, rounded=False)` the strict source.
Each output is the gather form of the transposed convolution: the direct convolution of the flipped kernel over the stride-[1, 1, 1] zero-inserted input padded by `P = d*(K-1)-p = [2, 2, 2]`. It starts from `+0` and applies `acc = fma(rna(w), rna(x), acc)` (the strict source: `fma(w, x, acc)`) over `ic` in the group (outer) and the flipped taps (inner); an absent term is skipped with `select(inside, fma, acc)` and a `remui`-wrapped address.
With stride 1 and one group, the source is the #423 padded-conv source of `Conv(padding=[2, 2, 2], dilation=[1, 1, 1])` except the weight address (tested in [test_conv_transpose_packages.py](../../../../../test/local/test_conv_transpose_packages.py)).

## CPU checks

evidence/checks.json.gz records run.py with the native compiler (`source_core` `53f055ef31b36a10…`):
- **Original-shape intake:** admitted under `a100-tf32-mma/v1` (source SHA-256 `60b30eee78be0f8d…`). `contraction.tf32_mma [108]` is refused (`unproved-premise`) by that compiler (main `8f0357f8`; see Mapping).
- Capacity 4x2x2x2x2x2 (rows×OC×IC×spatial), smoke families at rows [0, 1, 3, 4]: 12 complete callers match the integer-rational [oracle](../conv_transpose_common/reference.py) on the modeled source; on the `loop.map_output_folds_tiled` candidate 12 pass; fresh replay passes.
- Capacity 6x3x3x2x2x3 (rows×OC×IC×spatial), smoke families at rows [0, 1, 6]: 9 complete callers match the integer-rational [oracle](../conv_transpose_common/reference.py) on the modeled source; on the `loop.map_output_folds_tiled` candidate 9 pass; fresh replay passes.

## Mapping

On main (`8f0357f8`) `contraction.tf32_mma` was refused, blocked by:
- the transposed weight address `channel*TAPS + ic*(OC/G*TAPS) + (TAPS-1-tap)`; the #427 template reads `channel*TERMS + t`
- padding (the equivalent convolution pads the input by `P = d*(K-1)-p`); #427 has none, #430 is adding it
- OC not a multiple of 16
#431 resolved all but OC 24; #443 adds inactive A rows (a 32-row channel block, rows 24 to 31 zero and never stored) for the direct layout, so #70 maps through the weight pre-layout pipeline below.

### Weight pre-layout pipeline (#443)

A checked mixed `SourcePipeline` ([prelayout.py](../conv_transpose_common/prelayout.py), experiment_pipeline.py, evidence/tf32-pipeline-original.json):
- stage 0 (`exact`, `loop.parallelize [12] [122, 256]`): the pre-layout, a pure gather of the caller's `[IC, OC, K...]` weight into a `[OC, IC, K...]` reversed-tap workspace, writing `tf32-rna/v1` of every word (#454; stage 1 rounds its weight words again, and the rounding is idempotent, so the composed source chain is unchanged) (relation `bitwise/v1`);
- stage 1 (`a100-tf32-mma/v1`, `contraction.tf32_mma [324]`): the padded direct convolution on the pre-laid weight, whose weight view the pipeline declares as produced by stage 0 (relation `tf32-conv-output-budget/v1`, `Tf32PipelineStage.tg_mixed_stage_sound`). Native emission selects the split-class kernel of `emit/Tf32ConvPrinter.v` (16-byte A copies, aligned input staging, interior tiles without the per-chunk row test, fitted slots, one 32-row channel block with 8 inactive A rows; #454: B fragments rounded in registers, and no A rounding when every weight is a TF32 word, as stage 0 makes them): 64 `mma.sync`, 168 registers, 26036 B shared, grid 324 x 128 threads.
- Both verified stage cubins run in order in one device-event scope; the pipeline checker validates the caller at the actual device addresses for every activity; fresh-process replay of the pipeline record and both emissions.

| seed | KDSL pipeline (ms) | eager (ms) | compile (ms) | vs the faster | allclose violations (TF32 ref) | max distance / budget |
|---|---|---|---|---|---|---|
| 20261026 | 17.13 | 19.72 | 19.85 | 1.15x | 0 | 0.0051 |
| 20261027 | 17.14 | 19.72 | 19.81 | 1.15x | 0 | 0.0051 |

- Checks at full, one batch plus one row, and zero active rows: the workspace bitwise the pre-laid weight; every output within `tg_output_budget` of the TF32 source chain; the pinned allclose; sampled outputs exactly against the host contract mirror; every input, weight and workspace byte, every 4096-byte guard and every inactive output.

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py --backend native
CUDA_VISIBLE_DEVICES= python3 bench/problems/kernelbench_conv_transpose_common/run.py --problem 70 --output OUT/checks
CUDA_VISIBLE_DEVICES=1 flock /tmp/kcert-gpu.lock python3 bench/problems/kernelbench_conv_transpose_common/reference_kernels.py --problem 70 --output OUT/kernels
PYTHONPATH=. python3 -m unittest discover -s test/local -p test_conv_transpose_packages.py
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_pipeline.py --problem 70 --grid 324 --seed 20261026 --label pipeline-s20261026 --output OUT/pipe70 --rounded-prelayout
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_pipeline.py --problem 70 --grid 324 --seed 20261027 --label pipeline-s20261027 --output OUT/pipe70 --rounded-prelayout
```
