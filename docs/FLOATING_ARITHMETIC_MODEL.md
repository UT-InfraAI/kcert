# FP16 and FP32 reference arithmetic

Date: 2026-10-04.
The numerical reference now implements addition, multiplication, and fused multiply-add for binary16 and binary32.
Its proofs use the [scoped foundation policy](FLOATING_FOUNDATIONS.md).
The integer fragment and public registry retain their existing instruction admission.

## Representation bridge

[FlocqBridge.v](../src/spec/numerics/FlocqBridge.v) connects portable raw bits to Flocq values.
Binary16 uses precision 11 and maximum exponent 16.
Binary32 uses precision 24 and maximum exponent 128.
The bridge proves both inverse directions and the output bit range.
A storage theorem connects every reference value to the existing typed byte codec.
The inverse proofs preserve signed zeros and stored NaN signs and payloads.

## Arithmetic and modes

[FloatingArithmetic.v](../src/spec/numerics/FloatingArithmetic.v) supplies a guarded raw-bit API.
Each operation rejects operands outside its selected format's bit range.
Valid operands always produce valid result bits.
Decoded results equal the selected Flocq operation.
FMA performs multiplication and addition with one final rounding step.

| Reference mode | Behavior |
| --- | --- |
| `NearestEven` | Round to nearest; select an even significand for a tie |
| `TowardZero` | Round toward zero |
| `TowardNegative` | Round toward negative infinity |
| `TowardPositive` | Round toward positive infinity |
| `NearestAway` | Round to nearest; select the result farther from zero for a tie |

These are reference modes.
A GPU capability must specify which modes its instructions support.
The reference's mode list does not establish A100 instruction support.
Subnormal results use gradual underflow.
The definitions include signed zeros, infinities, and NaNs.

Arithmetic selects one positive quiet NaN for a NaN result.
Its bits are `0x7e00` for binary16 and `0x7fc00000` for binary32.
This reference choice does not establish a GPU's NaN propagation policy.
Raw storage continues to preserve the complete original NaN representation.
A target contract must relate its outcomes to the selected numerical observation relation.

## Proved properties

The two modules add 25 named lemmas and theorems.
The audit covers these proofs, their definitions, the two operation types, and six Flocq results.

| Property | Scope |
| --- | --- |
| Bit inverse | Every valid raw representation and every Flocq reference value |
| Typed storage inverse | Every reference value and either byte order |
| Argument admission | Exact operand validity conditions for each successful operation |
| Totality and output validity | Every valid operand combination |
| Decoded operation correspondence | Every successful raw-bit operation |
| Correct rounding | Finite operands whose rounded result is below the overflow threshold |
| Overflow result | Finite operands whose rounded result reaches the overflow threshold |

The rounding theorems state the real-number result and result finiteness.
The overflow theorems state the complete Flocq overflow representation for the selected mode and sign.
Finite-result conditions include gradual underflow and zero results.
The raw-bit correspondence also covers nonfinite operands through the executable reference definitions.
The model does not use a real-number value alone to identify signed zeros or NaNs.

## Transformation counterexamples

The regression suite shows that separate multiplication and addition can differ from FMA.
For binary16, use `x = y = 1 + 2^-10` and `z = -(1 + 2^-9)`.
FMA produces `2^-20`, with result bits `0x0010`.
Separate rounded operations produce positive zero.
A binary32 example gives the same difference at its own precision.

Another binary32 example uses `x = 2^24`, `y = 1`, and `z = -2^24`.
The expression `(x + y) + z` produces zero.
The expression `x + (y + z)` produces one.
A legality proof must justify the permitted numerical relation before it accepts either transformation.

## Validation and next work

[FloatingArithmeticRegression.v](../test/ir/FloatingArithmeticRegression.v) contains 49 examples.
They cover both formats, rounding ties, subnormal boundaries, signed zeros, infinities, NaNs, overflow, invalid operands, and transformation counterexamples.
The local audit tests check dependency changes, type changes, omitted coverage, invalid versions, incomplete output, and strict-group isolation.
These tests validate the reference and audit boundaries.
They do not establish physical GPU floating-point conformance.

Run the focused checks:

```sh
make floating-arithmetic-regression
python3 ci/check_assumptions.py
python3 -m unittest discover -s test/local -v
```

The [typed memory model](TYPED_MEMORY_MODEL.md) now supplies checked interpreted loads, stores, views, events, and visible-byte reconstruction.
Integrate those components into SSA values and structured instruction execution next.
Then add checked floating-point instruction schemas and explicit numerical attributes.
Supply per-GPU mode, subnormal, and NaN contracts before target admission.
Comparisons, conversions, BF16, numerical error bounds, and quantization laws remain separate work.
The parser, compiler, ABI, device, and physical progress obligations remain explicit external premises.
