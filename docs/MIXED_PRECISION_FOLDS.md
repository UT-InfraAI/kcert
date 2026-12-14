# Mixed precision and ordered arithmetic folds

The source compiler admits FP16-to-FP32 extension, FP32-to-FP16 truncation, and integer shifts with checked source bounds.
It can derive native output coverage for a rectangular program that contains an ordered FP32 arithmetic fold.
The [AWQ GEMV package](../bench/problems/awq_gemv/README.md) uses all three capabilities.
These capabilities apply through shared compiler rules.
A kernel package supplies source MLIR, a caller contract, and a witness.

## Floating format conversion

An extension changes a value from FP16 to FP32.
Every finite FP16 value is exactly representable in FP32.
Truncation changes a value from FP32 to FP16 with nearest-even rounding.
It can round a value, produce a subnormal, or overflow to infinity.
The modeled operations also define results for zeros, infinities, and NaNs.

```mlir
%half = memref.load %input[%i] : memref<16xf16>
%single = arith.extf %half : f16 to f32
%product = arith.mulf %single, %single : f32
%result = arith.truncf %product : f32 to f16
memref.store %result, %output[%i] : memref<16xf16>
```

The registered `floating.format-conversion/v1` rule checks the operand format, defined-value fact, result format, and fresh SSA name.
Its completion theorem retains the same memory and establishes a defined result for every admitted input bit pattern.
Serial loops, typed folds, and mapped loops use this rule through the common registry.
The emitter retains the conversion instructions.
Public text uses nearest-even truncation and empty fast-math flags.
The shared numerical model supplies conversion semantics and its existing A100 correspondence premises.

Read [FloatingFormatAdmission.v](../src/analyses/admission/FloatingFormatAdmission.v) for the instruction certificate.
Read [FloatingConversionTotality.v](../src/spec/ir/FloatingConversionTotality.v) for totality.
Floating-to-integer conversion and FMA require separate admission work.

## Source bounds for variable shifts

A shift amount must be less than the operand bit width.
For example, `arith.shrui` on `i32` permits amounts zero through 31.
A caller sample alone cannot establish this condition for the complete caller domain.
The compiler derives intervals from the source and checked operand facts.

```mlir
%lane = arith.remui %column, %eight : index
%parity = arith.remui %lane, %two : index
%half_lane = arith.divui %lane, %two : index
%high = arith.muli %parity, %sixteen : index
%low = arith.muli %half_lane, %four : index
%offset = arith.addi %high, %low : index
%amount = arith.index_castui %offset : index to i32
%decoded = arith.shrui %packed, %amount : i32
```

With constants 8, 2, 16, and 4, the source bounds establish `0 <= offset < 29`.
The `integer.index-cast-range/v1` rule retains this interval as `AdmissionIntegerRange W32 0 29`.
The fact refers to canonical unsigned storage bits.
The rule retains a range only when every source value fits the destination width.
A wrapping cast receives no range from this rule.
The existing primitive cast can still admit it when its other conditions hold.

The `integer.bounded-shift/v1` rule checks matching integer types, supported attributes, defined operands, and a range contained in `[0, bit_width)`.
It covers left shift, signed right shift, and unsigned right shift.
It proves a defined result for every input modeled by the facts.
The existing constant-shift rule stays available.
The range rule runs before primitive cast admission so useful evidence survives.

Read [IntegerRangeAdmission.v](../src/analyses/admission/IntegerRangeAdmission.v) and [ScalarShiftAdmission.v](../src/analyses/admission/ScalarShiftAdmission.v) for the proofs.
These facts do not add a caller restriction to AWQ GEMV.
The shift bounds follow from its source column arithmetic.

## Ordered folds and native observations

An ordered fold carries one FP32 scalar through rows in increasing order.
The current observation checker accepts a positive-zero initial value and a readonly straight fold body with an FP32 binary arithmetic yield.
The enclosing output loops start at zero and advance by one.
Their output address must be the checked row-major position.
Each output view must have exactly one store per output iteration.
The stored result can be the FP32 fold result or its nearest-even FP16 truncation.

```mlir
%sum = scf.for %k = %zero to %rows step %one
    iter_args(%acc = %initial) -> (f32) {
  // Load values and perform the source arithmetic.
  %term = arith.mulf %x, %weight : f32
  %next = arith.addf %acc, %term : f32
  scf.yield %next : f32
}
%result = arith.truncf %sum : f32 to f16
memref.store %result, %output[%output_index] : memref<16xf16>
```

For GEMV, the checked output policy is:

```json
{
  "schema": "arithmetic-nan-outputs/v3",
  "format": "f16",
  "count_argument": 6,
  "elements_per_count": 16,
  "output_arguments": [4]
}
```

Argument 6 counts active vectors.
Each active vector writes 16 FP16 output cells to argument 4.
A modeled arithmetic NaN can match a permitted native NaN in these cells.
Non-NaN results, zero signs, input bytes, inactive output bytes, and guard bytes stay exact.
Zero active vectors produce no relaxed cells.
A raw loaded yield, an unknown initial carry, duplicate stores, and an unproved output address do not receive this descriptor.
The native wrapper refuses a source with an unsupported arithmetic descriptor.

[OrderedFoldObservation.v](../src/analyses/ordered/OrderedFoldObservation.v) proves readonly fold structure, binary-yield provenance, zero initialization, output uniqueness, checked store positions, and output types.
Existing affine facts connect checked positions to execution.
Total source admission separately establishes completion on the contract domain.
Accepted mapping preserves the exact modeled computation and its accumulation order.

Native comparison supplies finite evidence for the recorded compiler and device pipeline.
The external compiler, ABI, instruction, and device correspondence premises remain in the end-to-end claim.
This extension changes no target capability or numerical policy.

## Validation and use

```sh
make admission-rules-regression
python3 test/compiler/test_format_range_source_api.py
python3 test/compiler/test_ordered_fold_observation_api.py
python3 bench/problems/awq_gemv/preflight.py --require-full-admission
python3 bench/problems/awq_gemv/run.py --stage model
CUDA_VISIBLE_DEVICES=0 python3 bench/problems/awq_gemv/run.py --stage native
CUDA_VISIBLE_DEVICES=0 python3 bench/problems/awq_gemv/run.py --stage benchmark
```

Use the pinned toolchain and the built public compiler.
The native commands require the selected A100 and its pinned driver.
Benchmark events cover 128 resident kernel launches in a CUDA graph and divide the interval by 128.
The separate host measurement covers one driver launch through synchronization.
Both exclude compilation, allocation, transfers, and correctness checks.
The full kernel has 256 rows and all 16 output columns.
The saved report gives raw samples and device conditions.
