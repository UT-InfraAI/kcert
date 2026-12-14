# Declared FP32 natural logarithm and log1p

The source spellings are:

```mlir
%y = math.log %x {kcert.arithmetic = "fp32-log-approx/v1"} : f32
%z = math.log1p %x {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
```

Each annotation selects a fixed graph of already-admitted strict primitives:
nearest-even FP32 FMA, addition and multiplication, exact 32-bit integer
operations (including an arithmetic right shift), bitcasts and selections.
The source semantics of each operation is the reference execution of its graph
(`fp32_log_approx` and `fp32_log1p_approx` in
[FloatingLogSoftware.v](../src/spec/ir/FloatingLogSoftware.v)). No device premise
is added; no `lg2.approx` or other approximate instruction is used or assumed.

The following are refused:

- unannotated `math.log` and `math.log1p`;
- unknown versions, and a profile on the other logarithm, on `math.exp` or on any other operation;
- extra attributes, nonempty fast-math flags and rounding overrides;
- FP16 operands.

As for the other declared profiles, an explicit empty fast-math attribute is accepted.

## Algorithms

Both graphs share one reduction and one kernel.

1. Split: `e = (bits(u) - 0x3f3504f3) >>s 23` and `bits(m) = bits(u) - (e << 23)`.
   Then `m` lies in `[0x3f3504f3, 2*0x3f3504f3)`, about `[0.7071, 1.4142)`. The
   float `e` is read back exactly as `bits(1.5*2^23 + e) - 1.5*2^23`.
2. `f = m - 1`. This is exact by Sterbenz.
3. Kernel `p = f + f^2*Q(f)`, where `Q` has degree 7. It takes seven Horner FMAs, one
   square and one FMA. The coefficients are the FP32 words `0xbefffffb 0x3eaaab75
   0xbe800303 0x3e4c6bfa 0xbe298f6b 0x3e18882b 0xbe13457e 0x3db60889`.
4. `r = fma(e, ln2, p)` with `ln2 = 0x3f317218`.

`fp32-log-approx/v1` takes `u = x` and has 55 operations, 13 of them FP32 arithmetic.
Subnormal inputs are first scaled by `2^23`, which is exact, and the exponent
bias is shifted by 23. The exact selections are:

- `log(+inf) = +inf`;
- canonical NaN for NaN inputs and for every input `< 0`, including `-inf` and negative subnormals;
- `log(+-0) = -inf`.

`fp32-log1p-approx/v1` computes `u = x + 1` and has 58 operations, 13 of them FP32 arithmetic.
When the exponent of `u` is zero, the kernel argument is `x` itself rather
than `m - 1`. This is a genuine near-zero construction: tiny and subnormal
`x` return results accurate relative to `ln(1+x)`, and every subnormal `x`
returns `x` itself. The exact selections are:

- `log1p(+inf) = +inf`;
- `log1p(-1) = -inf`;
- canonical NaN for NaN inputs and for every input `< -1`, including `-inf`;
- `log1p(-0) = -0`.

## Proved bounds

[FloatingLogAccuracy.v](../src/spec/numerics/FloatingLogAccuracy.v) proves two bounds. Neither has an additive term.

- `fp32_log_approx_finite_accuracy`: for every finite input `x > 0`, the result `y`
  is finite and `|y - ln x| <= 2^-21 |ln x|`. Near `x = 1`, the absolute error is
  therefore at most `2^-21 |ln x|`, and `log(1) = +0` exactly.
- `fp32_log1p_approx_finite_accuracy`: for every finite input `x > -1`, the result
  is finite and `|y - ln(1+x)| <= 2^-20 |ln(1+x)|`. This includes `x` near 0
  and subnormal `x`.

`fp32_log_approx_choice_exact` and `fp32_log1p_approx_choice_exact` prove
that every per-site arithmetic choice gives the reference result.

The proof has four parts:

- **Kernel approximation** ([FloatingLogApproximation.v](../src/spec/numerics/FloatingLogApproximation.v)).
  The exact-coefficient kernel is within `2^-24` relative error of `ln(1+f)`
  on `[0x3f3504f3 - 1 - 2^-24, 2*0x3f3504f3 - 1 + 2^-23]`. The proof compares
  it with the degree-28 Taylor polynomial of `ln(1+f)`; the Taylor remainder
  follows from `MVT_abs` and the closed-form derivative `(-f)^28/(1+f)`. The
  comparison uses two polynomial positivity checks, computed by the certified
  integer interval checker of
  [FloatingPolynomialCheck.v](../src/spec/numerics/FloatingPolynomialCheck.v)
  (dyadic bisection with exact Taylor shifts).
- **Kernel rounding** ([FloatingLogBound.v](../src/spec/numerics/FloatingLogBound.v)).
  Horner envelopes, a relative square, and a tiny-argument case cover the
  rounding. The tiny case uses nearest rounding against the representable `f`.
  Together they give `3.1*2^-24` relative error.
- **Reduction.** An integer lemma covers the split, the read-back of `e`, the
  exact `m - 1`, and the exact subnormal scaling.
- **Final FMA.** `ln 2` is bounded by Taylor bounds of `exp`, and
  `-ln 0x3f3504f3 <= 0.3465737`. With these, `|e ln2 + ln m| >= 0.3465734 |e|`,
  so the final FMA adds at most `1.1*2^-24` relative error.

  For log1p, the rounding of `1 + x` changes the logarithm by at most
  `1.0000001*2^-24`, and `|ln(1+x)| >= 0.3465` whenever the exponent is nonzero.

| Profile | Proved | Measured (all 2^32 inputs) |
| --- | --- | --- |
| `fp32-log-approx/v1` | `2^-21` | `2^-23.26` (9.99e-8 at 1.32006121) |
| `fp32-log1p-approx/v1` | `2^-20` | `2^-22.19` (2.09e-7 at -0.293035418) |

The exhaustive host check
finds no special-class or bound violation. Its result is in the
evidence.

## Expansion, native coupling and contract

The printer emits each operation as its fixed expansion inside a private
`scf.if %__kcert_software_true` scope (`normalized_print_fp32_software_loga`
and `..._log1pa`). [FP32LogExpansion.v](../src/analyses/software/FP32LogExpansion.v)
proves three facts about the decoded graphs:

- their execution under every per-site choice;
- the reference region execution;
- the wrapper frame.

[SoftwareLogNativeCoupling.v](../src/analyses/numerics/SoftwareLogNativeCoupling.v)
lifts this to every permitted and every alpha-renamed trace.
`expanded_software_native_instruction_refinement` in
[SoftwareUnaryNative.v](../src/analyses/numerics/SoftwareUnaryNative.v) covers
both new constructors. As before, the ordinary native premise is false on all
software constructors. The documented backend correspondence boundary is
unchanged: the strict primitives of the expansion lower to `fma.rn`, `add.rn`
and `mul.rn` and to integer PTX.

The lazy guarded form also accepts both logarithms:
`scf.if %c -> (f32) { %l = math.log1p %x {...}; scf.yield %l } else { scf.yield %x }`
decodes as `FloatGuardedSoftwareUnary`. Its native relation uses
`software_loga_macro_exact` and `software_log1pa_macro_exact`, which state that
each expansion's native result equals the reference bits exactly. The
syntactic shape used by the straight-body passes
(`normalized_guarded_software_shape`) accepts `math.log` and `math.log1p`.

`numerical_contract.arithmetic_profiles` gets one entry per declared site,
derived in Rocq from the decoded source. The entry has the following fields:

- `finite_input_outcomes.domain.condition`: `finite input > 0` or `finite input > -1`;
- `finite_relative_error`: numerator, denominator and `additive_term: none`;
- the special-value description.

The contract data in
[SoftwareArithmeticContract.v](../src/spec/problem/SoftwareArithmeticContract.v)
carries a reference-function tag, so that
`software_scalar_contract_bound` states the logarithm bounds on their domains
and leaves the exponential bounds unchanged. `declared_software_scalar_contract_sound` proves the data.

## Consumers

The declared profiles compose with the declared exponential and with strict
arithmetic. A consumer's whole-expression policy follows from the scalar
bounds. Two small consumer stages are checked in the public API tests and in
native conformance:

- **Softplus**: `x > 20 ? x : log1p(exp(x))` with `fp32-exp-approx/v1`. The
  select form evaluates both sides. Every discarded lane is finite or
  infinite and never traps, so lazy guarded decoding is not required.
  The relative errors `2^-20` of exp and log1p give a whole-expression error
  far inside `atol = rtol = 1e-4`. The public API test also checks the lazy
  guarded `x <= 20 ? log(x) : x` and `log1p` forms through parallelize and vectorize.
- **LogSoftmax log(sum) stage**: `(x - m) - log(z)` for a row maximum `m`
  and row sum `z`.

Native conformance has 781 guarded A100 cases across 11 sources (log, log1p and
Softplus serial, parallel and vector; the LogSoftmax stage serial and
parallel). All are bitwise equal to the independent trace, with NaNs compared
by class.

At [4096, 393216] (12 GiB moved), the registered `loop.parallelize` +
`loop.vectorize` pipeline runs log, log1p and Softplus in 7.81–7.82 ms. That
equals the same pipeline's `x + x` reference kernel, so the arithmetic is
hidden behind memory traffic. See the
evidence.

## Validation

```sh
make floating-log-software-regression
python3 test/compiler/test_fp32_log_source_api.py
```

The [fixtures](../test/compiler/fp32_log_fixtures.py) hold independent
numpy/`fmaf` traces and a high-precision oracle (exact rational inputs and
100-digit decimal `ln`), and check the stated bounds on boundary and random
words. The Rocq regression checks both engines against the independent trace
on 243 log and 234 log1p boundary words, together with the decoder refusals.
