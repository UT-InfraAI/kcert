# Pure floating-point computation model

Date: 2026-10-05. This checkpoint supplies arithmetic computations and a NaN result relation.
Primitive instruction dispatch, normalized admission, target contracts, and end-to-end integration remain open.

## Arithmetic computation

[FloatingCompute.v](../src/spec/ir/FloatingCompute.v) computes FP16 and FP32 addition, multiplication, and FMA through integer-only definitions.
The shared [rounding attributes](../src/spec/ir/FloatingMode.v) select nearest-even, toward-zero, toward-negative, toward-positive, or nearest-away rounding.
FMA has one final rounding step.
Separate multiplication and addition retain two rounding steps.

The computations decode raw bits into the library's specification values.
They use the pinned Flocq rounding and dyadic arithmetic components.
The result encoder bounds the stored representation to its format capacity.
Invalid input representations cause rejection.
Every valid input tuple has a valid result representation.

These computation definitions have zero global axioms.
They do not call the proof-carrying mathematical reference evaluator.
The existing integer and scheduling proof group retains its strict assumption policy.

## Reference correspondence

[FloatingComputeBridge.v](../src/spec/numerics/FloatingComputeBridge.v) proves universal correspondence with the existing numerical reference.
The proofs cover both formats, all five rounding modes, all raw inputs, and exceptional values.
Invalid-input outcomes also agree.

`floating_compute_binary_reference` proves exact equality between the pure and reference addition or multiplication computations.
`floating_compute_fma_reference` proves exact equality between the pure and reference FMA computations.
The intermediate proofs connect decoding, encoding, normalization, and each specification operation.
Output bounding does not change a valid reference result.

These correspondence proofs remain under the [numerical foundation policy](FLOATING_FOUNDATIONS.md).
The policy still permits only the same four reviewed mathematical foundations.
The new numerical module adds 11 audit entries.
Two entries have zero global axioms.
Nine entries use the four reviewed foundations.

## Arithmetic NaN outcomes

The accepted [NaN contract decision](FLOATING_NAN_CONTRACT.md) uses an explicit result relation.
[FloatingResult.v](../src/spec/ir/FloatingResult.v) implements `floating_result_equiv` and its checked boolean form.
The relation requires valid representations on both sides.
It requires exact bits unless both values represent NaN.

The relation is reflexive for valid values, symmetric, and transitive.
Its checker has an equivalence proof.
Both zero signs remain exact.
Different finite values, infinity signs, and invalid representations do not satisfy the relation.

`floating_compute_decode_equiv` proves that related inputs have equal decoded specification values.
`floating_compute_binary_congruent` and `floating_compute_fma_congruent` prove arithmetic compatibility with the relation.
Changing an input NaN sign or payload cannot change the deterministic reference arithmetic result.
These proofs use zero global axioms.

The deterministic computation still selects the reference's positive quiet NaN.
The target contract must permit the documented arithmetic NaN results through the result relation.
This checkpoint does not implement that target contract or its acceptance proof.

Loads, stores, views, and SSA selection must preserve their actual operand bits.
The arithmetic result relation does not authorize a transport operation to select different bits.
Non-output framing remains exact.
Any output-memory relation must identify the affected typed values and locations.

## Validation

The strict audit adds all 45 constants from the three new shared modules.
All 45 constants have zero global axioms.
The strict audit retains all 1,259 prior entries and now checks 1,304 results.
The numerical audit checks 61 constants with exact recorded dependency sets.
Twenty-three numerical entries are closed.
Thirty-eight use reviewed mathematical foundations.

The [regression file](../test/ir/FloatingComputeRegression.v) has 64 examples.
It runs the 49 existing arithmetic cases through the pure computation path.
Another 15 examples check permitted NaNs, exact finite and zero results, invalid encodings, and NaN operands in FMA.
The arithmetic cases cover rounding ties, overflow, gradual underflow, signed zeros, infinities, and transformation counterexamples.
These examples do not prove physical GPU conformance.

Run the focused check:

```sh
make floating-compute-regression
```

## Next integration

Connect these computations to checked primitive operation schemas and the existing structured executor.
Add comparison, conversion, and selection semantics.
Integrate typed floating-point memrefs with actual instruction dispatch and access events.
Then complete normalized MLIR admission, A100 mode contracts, scheduling, and conditional acceptance.
The [roadmap](COMPILER_REFERENCE.md) retains the complete initial baseline gate.


## Strict FP32 division (2026-10-17)

The shared integer engine now also implements division. It retains the integer
quotient, exponent and remainder location from `SFdiv_core_binary`, then rounds
once with gradual underflow. It never multiplies by a rounded reciprocal.
`ComputeDivide` participates in the existing totality, valid-storage and NaN
congruence proofs. [The numerical bridge](../src/spec/numerics/FloatingComputeBridge.v)
proves exact correspondence for every valid input pair and rounding mode,
including zero divisors, infinities and NaNs.
[The division laws](../src/spec/numerics/FloatingDivision.v) connect finite results
and overflow to the pinned reference round and prove the result sign.

Public `arith.divf` admission accepts FP32 with nearest-even and empty fast-math
attributes. FP16 division is explicitly refused by normalized construction and
target support. Its mathematical integer computation is defined, but no FP16
native division capability is claimed. Existing typed admission, initialization,
readonly regions, mapping, exact replay and arithmetic output provenance apply
to FP32 division without a kernel-specific rule.

The original strict audit remains unchanged. A supplemental
[division audit](../test/check_division_assumptions.v) checks the shared strict
endpoints; the numerical registry records the exact dependencies of the new
bridge and division laws under the same four reviewed foundations. Native
compiler/device correspondence remains an explicit external premise. Finite
checks and inspected `div.rn.f32` code support that premise rather than proving
physical hardware semantics.

Run `make floating-division-regression`,
`python3 test/compiler/test_division_source_api.py`, and the commands in the
shared capability request.

## Strict FP32 square root

The [shared unary computation](../src/spec/ir/FloatingUnary.v) and
[Flocq correspondence](../src/spec/numerics/FloatingSqrt.v) extend the same layers
with square root. The source checker admits FP32 nearest-even `math.sqrt`,
retains complete caller-memory obligations and refuses unsupported formats or
flags. A checked printer selector uses the direct rounded NVVM intrinsic because
ordinary lowering in the pinned backend selects approximate square root.
The [sqrt guide](FP32_SQRT_GUIDE.md) states its special-value policy,
proof dependencies, native correspondence boundary and reproduction commands.

## Strict FP32 subtraction (2026-10-24)

`ComputeSubtract` is addition of the exact opposite, `x + SFopp y`, which is the
IEEE 754 definition of subtraction. It reuses the addition engine, so rounding,
cancellation to `+0`, infinities and the canonical NaN choice are those of
addition. The bridge proves equality with Flocq `Bminus` for every valid input
pair and rounding mode, and a closed bit-level law shows that subtraction is
addition of the operand with only its sign bit flipped. FP16 subtraction is
refused by normalized construction and target support. See the
[subtraction guide](FP32_SUBTRACT_GUIDE.md).
