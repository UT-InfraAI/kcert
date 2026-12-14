# Scalar rounding proofs for numerical passes

The shared numerical library connects finite storage bits to real values and proves local nearest-even error bounds.
These proofs use the existing scalar floating-point engine.
A transformation can use them to establish an accumulation trace and its error budget.

The proofs add 32 audited declarations and 25 Rocq regression examples.

## From bits to values

The compiler preserves floating-point storage as raw bits.
The existing integer decoder assigns units to each finite value:

| Format | Smallest-subnormal unit | Precision |
| --- | --- | --- |
| FP16 | `2^-24` | 11 bits |
| FP32 | `2^-149` | 24 bits |

For example, FP16 bit pattern `0x0001` has one unit.
Pattern `0x8001` has minus one unit.
Both zero patterns have zero units.
NaNs, infinities, and invalid raw encodings return `None`.
The original bits remain available for exact storage observations.

`finite_units_reference` proves the mathematical meaning of the decoder:

```text
floating_finite_units(format, bits) = Some units
    => decoded value is finite
    => reference value = units * 2^unit_exponent
```

`finite_units_complete` proves that every valid finite reference value has decoded units.
The [implementation](../src/spec/numerics/FloatingUnits.v) derives these results from the existing bit decoder and audited reference.

## Product units

The dot-product profiles use units of `2^-48`.
Two finite FP16 values have an exact real product on this grid.
If their decoded units are `a` and `b`, the exact product has `a*b` product units.

`floating_product_units` converts a stored value to this common scale.
An FP16 value with `u` storage units has `2^24*u` product units.
An FP32 value has product units when its storage-unit count is divisible by `2^101`.
The checked decoder returns `None` for an FP32 value outside this grid.
For example, FP32 `2^-48` has one product unit; FP32 `2^-149` fails this check.

`product_units_reference` proves the meaning of every successful result.
The subsequent [dot arithmetic checkpoint](HALF_DOT_ARITHMETIC_PROOFS.md) proves exact FP16 widening, FP32 products, and accumulation-grid preservation.
Complete numerical source-trace assembly remains required.

## Local rounding bounds

Let `x` be the exact input to a nearest-even rounding operation.
Let `p` be the format precision and `emin` its smallest-subnormal exponent.
`reference_nearest_error` proves:

```text
abs(round(x) - x) <= 2^-p * abs(x) + 2^(emin-1)
```

The second term permits gradual underflow.
For FP16, it is `2^-25`.
For FP32, it is `2^-150`.

If `x` lies on the smallest-subnormal grid or a coarser grid, a stronger theorem removes the absolute term.
This condition applies to FP32 accumulation in product units because `-48 >= -149`.
`reference_nearest_scaled_lattice_error` proves this result for every integer input on the selected grid.

The [scalar consumers](../src/spec/numerics/FloatingRounding.v) connect the pure engine to these bounds:

| Theorem | Operation and result |
| --- | --- |
| `compute_add_nearest_error` | Finite nearest-even addition and its real error bound |
| `compute_multiply_nearest_error` | Finite nearest-even multiplication and its real error bound |
| `compute_fma_nearest_error` | Finite fused multiply-add and its real error bound |
| `compute_add_units_error` | Addition bound in the format's storage units; constructs finite result units |
| `compute_add_product_error` | FP32 addition bound in product units; requires checked result-grid membership |
| `compute_half_fma_product_error` | FP16 fused accumulation bound in product units; constructs finite result units |

Each arithmetic consumer retains a condition that the rounded result stays below the overflow threshold.
This condition is a theorem premise.
The checkpoint does not supply an executable guard or a candidate completion proof.

## Connect one operation to an accumulation trace

For FP16 fused accumulation, let `a` and `b` be the input storage units.
Let `c` be the accumulator storage units and `r` the result storage units.
The proved integer bound is:

```text
2048 * abs(2^24*r - (a*b + 2^24*c))
    <= abs(a*b + 2^24*c) + 2048*2^23
```

These constants match the existing FP16 rounded-dot profile.
`half_fma_accumulation_step` uses this bound to construct a `RoundedAccumulationStep`.
The caller supplies the previous trace and a bound on the next ideal prefix sum.
The operation theorem supplies the local rounding condition.

The proof chain is:

```text
actual modeled FMA result + finite operands + overflow headroom
    -> compute_half_fma_product_error
    -> half_fma_accumulation_step
    -> rounded_accumulation_error
    -> input-derived candidate error budget
```

### Underflow example

Consider FP16 `fma(2^-24, 0.5, 0)`.
Its exact real result is `2^-25`, halfway between zero and the smallest positive FP16 subnormal.
Nearest-even rounding produces zero.
The error is `2^23` product units.
The absolute allowance permits this result.
A relative-only error bound would fail for this example.

The [regression file](../test/ir/FloatingRoundingRegression.v) specializes the operation and trace-constructor theorems for this case.
It also checks normal ties, cancellation, overflow, signed zero, NaNs, and grid rejection.

## Source and target integration

The [source-dot analysis](HALF_DOT_SOURCE_COUPLING.md) supplies actual source operands and ordered scalar operation equations.
The [exact product and grid laws](HALF_DOT_ARITHMETIC_PROOFS.md) now consume the underlying scalar operation equations.
The next shared proof must connect them to the complete source error trace.
Candidate transformations also need schedule correspondence, total admission, output framing, and full-source exact fallback.

The scalar FP16 FMA theorem describes the modeled operation; see [FP16 FMA guide](FP16_FMA_GUIDE.md) for the repaired native lowering.
The theorem adds no target capability.

MMA uses the separately [reviewed A100 envelope](A100_MMA_NUMERICAL_ENVELOPE.md).
Its pass must supply target conformance and compose the instruction envelopes into a complete candidate budget.
The nearest-even scalar proofs do not supply that target premise.

## Audit and reproduction

The [mathematical foundation policy](FLOATING_FOUNDATIONS.md) records every new declaration's exact dependency set.
All dependencies come from the same four reviewed mathematical foundations.
The scalar rounding checkpoint retained the strict audit source digest.
The subsequent prefix checkpoint adds nine entries under the same zero-axiom rule.
The source contains no new global assumption declaration.

Run from the repository root with the pinned toolchain:

```sh
make floating-rounding-regression
python3 ci/check_assumptions.py
python3 docs/check_manual.py
```

The validation record records source hashes, compiler identity, regression coverage, and audit results.
