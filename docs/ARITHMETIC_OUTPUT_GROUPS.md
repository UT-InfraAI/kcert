# Complete arithmetic output groups

A serial iteration can produce several adjacent floating-point results.
The shared observation checker derives their native comparison scope from the immutable source.
It supports FP16 and FP32 output groups with one through 1024 lanes.
The [AWQ source](../bench/problems/awq_dequantize/source.mlir) produces eight lanes per row.

## Two-lane example

This body produces two adjacent output elements for each active row.
The surrounding source defines index constants zero, one, and two.
The caller contract bounds the row count and supplies initialized inputs and writable output.

```mlir
scf.for %row = %zero to %rows step %one {
  %base = arith.muli %row, %two : index
  %index0 = arith.addi %base, %zero : index
  %x0 = memref.load %left[%index0] : memref<8xf32>
  %y0 = memref.load %right[%index0] : memref<8xf32>
  %value0 = arith.mulf %x0, %y0 : f32
  memref.store %value0, %out[%index0] : memref<8xf32>
  %index1 = arith.addi %base, %one : index
  %x1 = memref.load %left[%index1] : memref<8xf32>
  %y1 = memref.load %right[%index1] : memref<8xf32>
  %value1 = arith.mulf %x1, %y1 : f32
  memref.store %value1, %out[%index1] : memref<8xf32>
}
```

The source-derived output addresses are `row * 2 + 0` and `row * 2 + 1`.
For each output argument, the checker requires exactly one store for every lane.
It also finds the stored arithmetic result in the instruction prefix before that store.
Both stores use the selected floating-point format and nearest-even binary arithmetic.
Changing multiplication to addition remains within this shared fragment.

For four active rows, the output span contains eight complete cells.
For one active row, it contains two cells.
A zero row count leaves every output byte inactive.
The output argument's view offset determines the first cell's allocation address.

## Descriptor and comparison

An FP16 source with row count argument three and output argument two produces this descriptor:

```json
{
  "schema": "arithmetic-nan-outputs/v3",
  "format": "f16",
  "count_argument": 3,
  "elements_per_count": 2,
  "output_arguments": [2]
}
```

FP32 uses the existing `arithmetic-nan-outputs/v2` schema.
The descriptor comes from the checked source and stays bound to emission and replay.
Changing its count argument, group width, or output arguments causes replay rejection.

A modeled arithmetic NaN permits a documented native NaN encoding in an active arithmetic result cell.
The comparison checks all other initialized bytes exactly.
These include non-NaN results, zero signs, inputs, inactive output, guards, and unrelated allocations.
A store of a loaded value retains its actual payload bits and requires exact transport comparison.
The group descriptor refuses a body containing such a transport store.

## Shared proof structure

[ArithmeticOutputGroups.v](../src/analyses/base/ArithmeticOutputGroups.v) contains the checker and its shared proofs.
The checker uses affine facts from each actual source prefix.
The proofs connect lane coverage to those source instructions.

| Theorem | Established property |
| --- | --- |
| `collected_arithmetic_group_store_source` | Each collected store occurs after its retained prefix; that prefix supplies its index expression and arithmetic result |
| `complete_arithmetic_group_lane_member` | Each output view has one unique store for every lane |
| `complete_arithmetic_group_lane_provenance` | Each covered lane comes from an actual store and a preceding binary arithmetic definition |
| `arithmetic_group_actual_index` | Under the affine environment and capacity premises, the actual SSA index equals `row * width + lane` |
| `group_arithmetic_observation_outputs` | Descriptor format, positive bounded group width, and floating output argument types agree |

Total source admission supplies execution completion, access bounds, initialization, and framing under the caller contract.
These observation proofs establish descriptor structure and arithmetic-result provenance under their stated premises.
Finite native comparisons retain external parser, compiler, ABI, driver, and physical-target correspondence premises.
The [refinement guide](SOURCE_REFINEMENT_MODEL.md) describes the full correctness boundary.

## Supported source form

Use one result-free serial loop with lower bound zero and step one.
Its upper bound must be an index argument.
A constant prefix supplies loop bounds and source index constants.
The loop body must be a straight instruction sequence with an empty yield.

Each output store uses one rank-one index of the form `row * width + lane`.
Every store has the same positive width.
Each lane lies between zero and `width - 1`.
All lanes occur exactly once for each output view.
Stored values must be results of nearest-even binary arithmetic in the selected format.
Other accepted body instructions include scalar operations, rank-one loads, floating constants, and integer-to-floating conversion.
Source admission checks their definedness separately.

Missing lanes, duplicate lanes, mixed widths, loaded-value stores, and mismatched result formats cause native observation refusal.
Nested control, carried results, and other floating operations require further shared observation rules.
The checker examines source instructions and lanes with work bounded by the instruction sequence and group width.
Deriving this descriptor preserves the serial launch and source operation order.
Parallel ownership and refinement require a separate proved transformation.

## Reproduce the evidence

Build the public compiler with the [pinned toolchain](REPRODUCTION_GUIDE.md#environment).
Run these commands from the repository root:

```sh
python3 test/compiler/test_output_group_source_api.py
CUDA_VISIBLE_DEVICES=1 python3 test/differential/test_output_group_arithmetic.py
CUDA_VISIBLE_DEVICES=1 python3 test/differential/test_awq_serial.py
```

Four public tests cover both formats, addition and multiplication, refusal cases, source binding, AWQ coverage, and fresh replay.
The group conformance record contains 12 complete A100 comparisons for two-lane programs.
The [AWQ conformance record](../bench/problems/awq_dequantize/native-conformance.json) contains 12 finite cases and four arithmetic edge cases.
AWQ finite row counts are zero, one, 127, 128, 129, and 256 in each format.
Edge cases include NaNs, infinities, signed zeros, subnormals, overflow, and inactive NaN payloads.
All observations include allocation framing.
Kernel latency remains unmeasured.
