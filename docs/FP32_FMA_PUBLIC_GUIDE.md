# FP32 fused multiply-add

The public compiler accepts `math.fma` with three FP32 operands and one FP32 result.
The operation rounds the complete product-plus-sum once, with nearest-even rounding.
All operands must have defined FP32 storage bits. The result has defined FP32 storage bits.
The shared completion proof includes finite values, signed zero, infinity, and NaN.

```mlir
%x = memref.load %left[%i] : memref<256xf32>
%y = memref.load %right[%i] : memref<256xf32>
%z = memref.load %bias[%i] : memref<256xf32>
%result = math.fma %x, %y, %z : f32
memref.store %result, %output[%i] : memref<256xf32>
```

The caller contract supplies initialized input views, output permission, and access bounds.
The primitive admission rule checks the three operand facts and the fresh result identity.
Source-bound arithmetic observations permit documented NaN encodings at covered arithmetic outputs.
Other output values, input bytes, and guard bytes retain their existing comparison requirements.
The existing loop mapping rules can carry this operation through a supported independent elementwise loop.
Replay reconstructs its exact source and emitted operation.

## Admission and fusion

Admission establishes that an FMA source operation completes for every caller allowed by the contract.
A fusion pass must also establish that replacing a source multiply and addition preserves observations.
General FP32 contraction can change a result because the source multiply rounds before the addition.
The shared [widened-half fusion pass](HALF_DOT_FMA_GUIDE.md) accepts an FP32 multiply/add tail when both product operands come from FP16 extension.
Every finite product fits exactly in FP32.
The proof connects this fact to raw-bit semantics and covers exceptional values and zero signs.
The preceding FP16 weight rounding and source accumulator order remain in place.
General FP32 contraction requires a separate numerical proof.

## FP16 support

The public compiler also accepts strict FP16 FMA.
The [FP16 FMA guide](FP16_FMA_GUIDE.md) explains the direct native intrinsic, the repaired double-rounding counterexample, and complete native checks.
The machine operation has one FP16 rounding.

## Proofs and checks

- [FloatingArithmeticTotality.v](../src/spec/ir/FloatingArithmeticTotality.v) proves FMA completion from defined operands.
- [ArithmeticObservation.v](../src/analyses/base/ArithmeticObservation.v) and [OrderedFoldObservation.v](../src/analyses/ordered/OrderedFoldObservation.v)
  describe covered arithmetic output cells.
- [FloatingFMAAdmissionRegression.v](../test/problem/FloatingFMAAdmissionRegression.v) checks types, arity,
  result freshness, zero signs, fused rounding, and FP16 completion.
- [test_fma_source_api.py](../test/compiler/test_fma_source_api.py) exercises the extracted compiler, mapping, and replay.
- [fma_source_conformance.py](../test/differential/fma_source_conformance.py) checks emitted FP32 FMA through native receipts. Ten serial and mapped native cases passed.
  Saved results identify their receipts and native comparison scope.

Run the formal and extracted checks with the pinned toolchain:

```sh
make fma-admission-regression
python3 test/compiler/test_fma_source_api.py
python3 test/differential/fma_source_conformance.py
```
