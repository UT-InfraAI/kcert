# AWQ groupwise dequantization

Status: FP16/FP32 admission, grouped mapping, fresh replay, complete modeled/native checks, and kernel timing pass.
The wide FP16 packet study has a matched optimized-reference comparison.
The [intake checks](intake-checks.json) record actual parser and compiler results.
Read the [AWQ workflow](../../../docs/AWQ_WORKFLOW.md) and [optimization report](../../../docs/AWQ_OPTIMIZATION_REPORT.md) for the completed study.
The next source is [ordered AWQ GEMV](../awq_gemv/README.md).

## Operation and format

The source decodes packed unsigned INT4 weights and zero points, then multiplies their signed difference by a group scale.
The first case has 256 rows, eight columns, and a group size of 128.
The [format record](format.json) pins the packing layout to a vLLM source revision.
The primary [source](source.mlir) uses FP16 scales and output.
The [FP32 variant](fp32/source.mlir) isolates arithmetic admission from FP16 text support.
Each source uses one thread and has an explicit operation order.

For logical column `c`, the packed nibble position is `[0, 4, 1, 5, 2, 6, 3, 7][c]`.
For row `k`, the group is `k // 128`.
The output is `round_format((q[k,c] - zero[group,c]) * scale[group,c])`.
The zero point is stored directly; this case has no zero-point encoding offset.
No fused matrix multiplication is part of this source.

## Files and caller domain

- `source.mlir`, `contract.json`, `witness.json`: prepared FP16 input package.
- `fp32/`: the same operation with FP32 scales and output.
- `suite.py`: packing, finite reference computation, and framed observations.
- `preflight.py`: minimal compiler probes and full-source checks.
- `intake-checks.json`: results for the compiler build identified in that file.
- `run.py`: complete modeled source and candidate checks with fresh replay; optional receipt-bound native execution.
- `native-validation.json`, `fp32/native-validation.json`: six passing finite native observations for each format.
- `native-conformance.json`: both formats, 12 finite cases, and four arithmetic edge cases.
- `validation.json`, `fp32/validation.json`: six passing complete modeled observations for each format.

The caller selects zero through 256 active rows.
All input capacities require readable, initialized storage.
The output requires writable storage and separation from each input allocation.
Witnesses exercise two different zero-point groups, every unsigned INT4 value, negative differences, tails, and guard bytes.
The contract uses the floating model's input domain.
The independent numerical tests use finite scales.
Separate modeled/native edge cases use the documented arithmetic NaN relation and preserve inactive payload bytes.

## Run the checkpoint

From the repository root:

```sh
python3 test/local/test_awq_reference.py
python3 bench/problems/awq_dequantize/preflight.py
python3 bench/problems/awq_dequantize/run.py --format f32
python3 bench/problems/awq_dequantize/run.py --format f16
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/awq_dequantize/run.py --format f16 --native
CUDA_VISIBLE_DEVICES=1 python3 test/differential/test_awq_serial.py
```

The preflight requires the pinned MLIR parser and built public compiler.
It saves minimal source, contract, and witness files under `outputs/awq-dequantize-intake/`.
It verifies all seven sources with MLIR, checks 12 independent finite reference cases, and executes five admitted control sources with fresh replay.
Its successful exit confirms the recorded intake status.
The report explicitly states whether the full AWQ sources pass admission.

Safe constant shifts pass shared source admission, modeled execution, and fresh replay.
Integer-to-float conversion also passes shared admission, modeled execution, replay, and 24 A100 comparisons.
The full FP32 source passes total admission and all six complete modeled observations.
The [shared output-group checker](../../../docs/ARITHMETIC_OUTPUT_GROUPS.md) derives complete coverage of all eight output lanes.
Both formats pass six complete native finite cases and two arithmetic edge cases each.
FP16 public intake now passes; its full source also passes all six complete modeled observations.
The [FP16 guide](../../../docs/FP16_PUBLIC_GUIDE.md) records shared storage, arithmetic, mapping, and native checks.
The grouped study records the accepted `2 x 128` plan, complete native checks, and resident timing.
[Output-group mapping #5](https://github.com/ut-infraai/kcert/issues/5) now has the shared `loop.output-group/v1` implementation.
The shared extension request records the completed admission and mapping checkpoints.

Track this study in [kernel issue #1](https://github.com/ut-infraai/kcert/issues/1) and its capability and pass subissues.

## Grouped mapping study

The shared `loop.output-group/v1` pass maps each packed weight row to a grid-stride owner.
The source and caller contract stay fixed.
Use `run.py --map-output-group 1 128 --format f16` for complete modeled checks.
Add `--native` for receipt-bound A100 checks.
The optimization runner validates both formats and measures three launch choices against the serial baseline.
The [mapping guide](../../../docs/GROUPED_OUTPUT_MAPPING.md) explains the shared proofs and checked premises.

## Wider performance package

The [wide FP16 package](wide/README.md) evaluates `K=4096`, `N=4096`, and `G=128`.
It uses a separate immutable source, contract, and compact witness.
The source adds a packed-column remainder expression and reuses the existing grouped mapping pass.
Its report compares the selected launch with the pinned vLLM Triton kernel.
