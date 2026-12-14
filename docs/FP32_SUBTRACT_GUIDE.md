# Strict FP32 subtraction

The source compiler accepts `arith.subf` with two FP32 operands and one FP32
result, nearest-even rounding, and empty fast-math flags.
FP16, FP64, nonempty flags (including `nsz`), explicit rounding overrides and
mismatched operand types are refused.

```mlir
%difference = arith.subf %x, %y : f32
```

## Semantics

[The integer computation](../src/spec/ir/FloatingCompute.v) defines
`floating_compute_subtract f mode x y` as `floating_compute_add f mode x (SFopp y)`.
This is the IEEE 754 definition of subtraction (section 5.4.1: `x - y` is
`x + (-y)`). The opposite `SFopp` flips only the sign of a zero, infinity or
finite value; NaN stays NaN. Every other rule comes from the existing strict
addition:

- Finite results are rounded once, with gradual underflow and overflow to infinity.
- An exact zero difference is `+0` in nearest-even, so `x - x = +0` for every finite `x`, including `-0 - -0`. Only `-0 - +0` gives `-0`.
- `inf - inf` (same sign) is NaN. `inf - -inf` is `inf`. A finite value minus an infinity is that infinity with its sign flipped.
- A NaN operand gives a NaN result. As for the other arithmetic operations, the deterministic model chooses the canonical NaN `0x7fc00000`. The arithmetic result relation permits native NaN payload differences only in output cells identified by shared source provenance. Input, inactive output and unrelated bytes remain exact.

## Proofs

[The subtraction laws](../src/spec/numerics/FloatingSubtraction.v) and
[the reference bridge](../src/spec/numerics/FloatingComputeBridge.v) prove:

- `compute_subtract_reference`: the computation equals Flocq's independently defined `Bminus` for every valid representation pair and every rounding mode, including NaNs, infinities and both zero signs. `floating_compute_binary_reference` therefore covers `FloatingSubtract`.
- `compute_subtract_flip_sign`: at the bit level, `x - y` equals `x + y'`, where `y'` is `y` with only its sign bit flipped. This holds for every valid `y`, including NaN payloads. The theorem and its decode lemma are closed under the global context.
- `compute_subtract_finite_rounded` and `compute_subtract_overflow`: the rounded real result, finiteness and sign, from `Bminus_correct`.
- `compute_subtract_exact_zero_nearest`: an exact zero difference has sign `sx && !sy` in nearest-even.

`ComputeSubtract` joins the existing totality, valid-storage and NaN-congruence
proofs of `floating_compute_binary` without new cases. Only FP32 has an A100
capability (`a100_half_subtraction_excluded`, `a100_single_subtraction_rounding`).
The executable definition, profile theorems and the sign-flip law are in the
strict zero-axiom audit. The real-reference laws use exactly the four existing
[reviewed mathematical foundations](FLOATING_FOUNDATIONS.md). No axiom or
compiler/device correspondence premise is added. Native correspondence remains
the existing external premise: finite checks and inspected `sub.rn.f32` PTX
support it but do not prove hardware semantics.

## Passes and emission

The normalized printer emits `arith.subf` unchanged, in both the general and
the readonly primitive lists. Typed admission, initialization, readonly regions,
mapping, unrolling, narrowing, tiled output folds, exact replay and arithmetic
output provenance treat `FloatBinary` generically, so FP32 subtraction is
accepted wherever FP32 division already is, under the same proofs.
Pass rules that match `ComputeAdd` by name (half-dot, packed half2, reduction
trees and FMA contraction) do not accept subtraction; their proofs cover
addition only.

## Validation

```sh
make floating-subtraction-regression
python3 test/compiler/test_fp32_subtract_source_api.py
CUDA_VISIBLE_DEVICES=1 python3 test/differential/fp32_subtract_source_conformance.py \
  --output outputs/fp32-subtract-native
```

The Python oracle in [the fixtures](../test/compiler/fp32_subtract_fixtures.py)
subtracts exact rationals and states the IEEE special cases directly; it does
not reuse `x + (-y)`. The Rocq regression checks 37 boundary pairs against it.
The native check compares 65,536 operand pairs on GPU 1 for serial and mapped
schedules: every non-NaN result bitwise, including zero signs, subnormals and
infinities, and NaN results by class.
The [MSE-loss package](../bench/problems/kernelbench_mse_loss/README.md) is the first consumer.
