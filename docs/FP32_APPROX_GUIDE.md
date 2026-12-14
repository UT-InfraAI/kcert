# Declared approximate FP32 exponential and division

The explicit source spellings are:

```mlir
%y = math.exp %x {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
%q = arith.divf %a, %b {kcert.arithmetic = "fp32-div-approx/v1"} : f32
```

Each annotation selects a fixed graph of already-admitted strict primitives:
nearest-even FP32 FMA, addition and multiplication, exact 32-bit integer
operations, bitcasts and selections. The source semantics of each operation
is the reference execution of its graph (`fp32_exp_approx` and
`fp32_div_approx` in [FloatingApproxSoftware.v](../src/spec/ir/FloatingApproxSoftware.v)).
No device premise is added: no `ex2.approx`, `rcp.approx` or `div.approx`
instruction is used or assumed. Unannotated `math.exp` stays refused and
unannotated `arith.divf` keeps its strict IEEE meaning. Unknown versions,
extra attributes, nonempty fast-math flags, rounding overrides, FP16 operands,
and the profile on any other operation are refused. An explicit empty
fast-math attribute is accepted, as for the version-two exponential.

## Algorithms

`fp32-exp-approx/v1` (40 operations, 9 FP32 arithmetic):

1. `t = fma(x, log2e, 1.5*2^23)`; `t` is the integer `1.5*2^23+K` with `|K-x*log2e| <= 1/2`.
2. `k = t + (-1.5*2^23)` (exact) and `r = fma(k, -ln2, x)`, `|r| <= 0.3466`.
3. Degree-six Taylor polynomial in Horner form (six FMAs; coefficients are the
   nearest FP32 values of `1/n!`).
4. `bits(y) = bits(p) + (bits(t) << 23)`: integer exponent scaling.
5. Selections: canonical NaN for NaN inputs; `+0` when `x < -87`; `+inf`
   when `x >= 88.72283935546875`.

`fp32-div-approx/v1` (30 operations, 7 FP32 arithmetic):

1. Seed `r0 = bitcast(0x7ef311c3 - bits(b))`, `|1-b*r0| <= 0.050512`.
2. `e0 = fma(-b, r0, 1)`, `r1 = fma(r0, e0, r0)` (quadratic step).
3. `e1 = fma(-b, r1, 1)`, `t1 = fma(e1, e1, e1)`, `r2 = fma(r1, t1, r1)` (cubic step).
4. Reciprocal classes: `+/-inf` for zero or subnormal `b`, `+/-0` for
   `|b| >= 2^125` or infinite `b`, otherwise `r2`.
5. `q = a * reciprocal` (strict) and a canonical NaN for NaN divisors.

## Proved bounds

[FloatingExpApproxBound.v](../src/spec/numerics/FloatingExpApproxBound.v),
`fp32_exp_approx_finite_accuracy`: for every finite input word `x` the result
`y` satisfies one of

- `y` is finite and `|y - exp(x)| <= 2^-20 * exp(x) + 2^-125`;
- `y = +inf` and `exp(x) >= 2^128`.

For `-87 <= x < 88.72283935546875` the absolute term is not used: the result
is finite and within relative error `2^-20` (`expa_graph_core`). Below `-87`
the result is `+0` and `exp(x) < 2^-125`. NaN inputs return `0x7fc00000`,
`+inf` returns `+inf`, `-inf` returns `+0` and both zeros return `1`.

[FloatingDivApproxBound.v](../src/spec/numerics/FloatingDivApproxBound.v),
`fp32_div_approx_finite_accuracy`: for a finite numerator `a` and a finite
divisor with `2^-126 <= |b| < 2^125`, either the result is finite and
`|q - a/b| <= 2^-21 * |a/b| + 2^-149`, or it is an infinity and
`|a/b| >= 2^128 * (1 - 2^-21)`. The Newton residual is `|1-b*r2| <= 7.8e-8`
(`diva_newton`). `fp32_div_approx_nan_divisor`, `fp32_div_approx_small_divisor`
and `fp32_div_approx_large_divisor` state the other classes exactly: NaN
divisors give the canonical NaN, zero or subnormal divisors give the strict
product `a * (+/-inf)`, and `|b| >= 2^125` gives the strict product `a * (+/-0)`.
For an in-range divisor, `fp32_div_approx_normal_divisor` states every numerator
class (zero, subnormal, infinity, NaN) as the strict product `a * r2` with the
refined reciprocal.

Exhaustive host evaluation of all 2^32 exponential inputs measured a maximum
relative error of `4.5e-7` (`2^-21.08`); all in-range divisors with `a = 1`
measured `7.6e-8`, and sampled numerators `1.3e-7`.

The proofs use only the existing reviewed real-number foundations and Flocq.
`ln 2 <= 0.693147182464599609375` and `exp(-87) <= 2^-125` are proved with
Taylor bounds. The Horner chain, the reduction, the exponent-field scaling, the
seed (a quadratic in the divisor fraction on two bit-field pieces) and both
Newton steps are proved with explicit rounding envelopes. Each declaration has
an exact dependency set in [the policy](../ci/floating_foundation_policy.json).

## Expansion, native coupling and contract

The printer emits each operation as its fixed expansion inside a private
`scf.if %__kcert_software_true` scope, exactly as for the version-two
exponential (`normalized_print_fp32_software_expa`, `..._diva`).
[FP32ExpApproxExpansion.v](../src/analyses/software/FP32ExpApproxExpansion.v) and
[FP32DivApproxExpansion.v](../src/analyses/software/FP32DivApproxExpansion.v) prove
the decoded graphs' choice execution, the reference region execution and the
wrapper frame. `software_reference_region` in
[SoftwareApproxSteps.v](../src/analyses/software/SoftwareApproxSteps.v) derives the
ordinary region execution of any straight realizable sequence from its
reference-choice execution.

`fp32_exp_approx_choice_exact` proves that every per-site arithmetic choice
gives the reference result: reached core intermediates are finite, and the
exact guards mask the rest. For division, `fp32_div_approx_choice_equiv`
relates every choice to the reference by the arithmetic NaN relation (only
the final strict product can be a NaN).
[SoftwareExpApproxNativeCoupling.v](../src/analyses/numerics/SoftwareExpApproxNativeCoupling.v)
and [SoftwareDivApproxNativeCoupling.v](../src/analyses/numerics/SoftwareDivApproxNativeCoupling.v)
lift this to every permitted and every alpha-renamed trace, and to the
renamed wrapper. `expanded_software_native_instruction_refinement` in
[SoftwareUnaryNative.v](../src/analyses/numerics/SoftwareUnaryNative.v) now covers
the three software constructors; its ordinary native premise is false on all
of them.

`numerical_contract.arithmetic_profiles` gets one entry per declared site,
derived in Rocq from the decoded source (`software_sites_region` and
`software_binary_sites_region`): profile, version, source path, operands, the
bound data of [SoftwareArithmeticContract.v](../src/spec/problem/SoftwareArithmeticContract.v)
and the special-value description. `declared_software_scalar_contract_sound`
and `declared_software_binary_contract_sound` prove the data. The division
entry also records the divisor domain powers `-126` and `125`.

## Validation

```sh
make floating-approx-software-regression
python3 test/compiler/test_fp32_approx_source_api.py
```

The [fixtures](../test/compiler/fp32_approx_fixtures.py) hold independent
numpy/`fmaf` traces and a high-precision oracle: exact rationals for `a/b` and
80-digit decimal `exp`. The tests check the stated bounds on boundary and
random words. The Rocq regression checks both engines against the
independent trace on 52 exponential boundary words and 546 division pairs.
[Swish](../bench/problems/kernelbench_swish/README.md) is the first consumer.
