# FP16 through the source compiler

The public workflow accepts static rank-one FP16 buffers and typed FP16 operations.
It uses the existing Binary16 machine semantics and total admission rules.
The [AWQ package](../bench/problems/awq_dequantize/README.md) supplies a complete serial dequantization example.
The [shared tests](../test/compiler/test_fp16_source_api.py) supply smaller transport, arithmetic, and conversion examples.

## Storage and arithmetic

An FP16 value occupies two bytes.
Caller allocations contain its little-endian storage bits.
For example, `0x3c00` stores one, `0x8000` stores negative zero, and `0x0001` stores the smallest positive subnormal.
Loads and stores retain these actual bits, including NaN payloads.

```mlir
%x = memref.load %left[%i] : memref<16xf16>
%y = memref.load %right[%i] : memref<16xf16>
%value = arith.mulf %x, %y : f16
memref.store %value, %out[%i] : memref<16xf16>
```

Addition and multiplication use nearest-even rounding and empty fast-math flags.
Their deterministic reference semantics include zeros, subnormals, infinities, overflow, and NaNs.
The public converter also accepts positive zero, ordered less-or-equal comparison, selection, and signed or unsigned integer conversion.
Conversions retain the declared integer width and signedness.
General integer conversion can round or overflow even when dequantization's small integer differences convert exactly.

```mlir
%difference = arith.subi %q, %zero_point : i32
%floating = arith.sitofp %difference : i32 to f16
%value = arith.mulf %floating, %scale : f16
```

Caller contracts require readable inputs, complete input initialization, writable output, suitable alignment, and bounded active counts.
Parallel mapping also needs the applicable separation and iteration-independence facts.
The [mixed-precision guide](MIXED_PRECISION_FOLDS.md) describes admitted `arith.extf` and `arith.truncf`.
Strict FP16 FMA has [direct native support](FP16_FMA_GUIDE.md).
Scalar floating caller arguments need further public integration.
The [packet guide](FP16_PACKET_TRANSPORT.md) describes the supported eight-lane transport path.

## Passes and replay

The existing `loop.parallelize/v1` pass accepts the tested direct-index FP16 pointwise bodies.
The tests apply a `2 x 8` launch to both addition and multiplication.
Accepted modeled observations remain exact and fresh replay reconstructs the emitted source.
The existing public vector pass rejects these FP16 bodies; adjacent FP16 packet transport is handled separately (see [FP16 packet transport](FP16_PACKET_TRANSPORT.md)).
A new workload must satisfy each pass's checked source fragment and premises.

The typed loop interface also accepts one FP16 scalar carry.
A test accumulates `2048, 1, -2048, 1` with one FP16 addition per step.
The result is one because the second step rounds `2049` to `2048`.
This preserves the source accumulation order.
Its native arithmetic observation remains unsupported.
Input aliasing is permitted when the caller contract allows it.
An output alias outside the separation contract rejects caller validation.
A serial alias contract can also lack the premises needed by the current parallel pass.

## Native comparisons

Transport and integer conversion use `exact-initialized-bytes/v1`.
Supported flat FP16 binary arithmetic has this source-derived descriptor:

```json
{
  "schema": "arithmetic-nan-outputs/v3",
  "format": "f16",
  "count_argument": 3,
  "elements_per_count": 1,
  "output_arguments": [2]
}
```

The native runner compares complete two-byte output cells.
A modeled arithmetic NaN can match a permitted native NaN encoding in an active arithmetic output cell.
Non-NaN results, zero signs, inputs, inactive output, guards, and unrelated allocations remain exact.
A direct store of a loaded value keeps its payload bits exact.
An unsupported arithmetic descriptor causes native refusal.
Observation windows must contain complete active result cells.
The descriptor stays bound to the immutable source and replay record.

[ArithmeticObservation.v](../src/analyses/base/ArithmeticObservation.v) checks the result format, output argument types, direct store indices, and arithmetic-result provenance.
Its shared format theorems cover Binary16 and Binary32.
The byte comparator consumes the checked format to select its cell width and NaN masks.
These finite comparisons retain the external compiler and physical-target correspondence premises.

## Validation

```sh
python3 test/compiler/test_fp16_source_api.py
CUDA_VISIBLE_DEVICES=1 python3 test/differential/test_fp16_source.py
python3 bench/problems/awq_dequantize/preflight.py
python3 bench/problems/awq_dequantize/run.py --format f16
```

The commands require the pinned parser and built public compiler.
The native command also requires the pinned CUDA tools, driver, and a visible A100.
The conformance record contains 24 complete A100 observations across four source bodies and serial or mapped execution.
The [AWQ record](../bench/problems/awq_dequantize/validation.json) contains six complete modeled observations and fresh replay.
The shared [output-group checker](ARITHMETIC_OUTPUT_GROUPS.md) now supports all eight AWQ lanes.
Its [native record](../bench/problems/awq_dequantize/native-conformance.json) contains six finite and two arithmetic edge cases for each format.
The shared [grouped-output pass](GROUPED_OUTPUT_MAPPING.md) also maps the full FP16 AWQ row body.
No AWQ latency is reported at this checkpoint.
