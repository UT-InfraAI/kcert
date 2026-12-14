# Declared FP32 error function

The source spelling is:

```mlir
%y = math.erf %x {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
```

The annotation selects a fixed graph of already-admitted strict primitives:
nearest-even FP32 FMA, addition and multiplication, exact 32-bit integer
operations (`andi`, `addi`, unsigned compares), bitcasts and selections.
The source semantics of the operation is the reference execution of the graph
(`fp32_erf_approx` in [FloatingErfSoftware.v](../src/spec/ir/FloatingErfSoftware.v)).
No device premise is added. No approximate instruction is used or assumed:
there is no `ex2.approx`, and the hardware approximation model (`config_hardware`) is not involved.

The following are refused:

- unannotated `math.erf`;
- unknown versions, and the profile on any other operation (`math.exp`, `math.log`, `math.log1p`, ...);
- another profile on `math.erf`, including `fp32-exp-hw/v1`;
- extra attributes, nonempty fast-math flags and rounding overrides;
- FP16 operands.

As for the other declared profiles, an explicit empty fast-math attribute is accepted.

## Algorithm

Let `a = bits(x) & 0x7fffffff`, so that `|x|` is the float with bits `a`.

1. **Small path, `|x| < 1`** (`a < 0x3f800000`).
   - Compute `s = x*x` and a degree-6 Horner polynomial `p(s)`: six FMAs on the words
     `0x38a4b519 0xba51fb80 0x3baa02d9 0xbcdbfc87 0x3de7167c 0xbec0939f 0x3e0375d4`
     (highest degree first).
   - Then `y = fma(p, x, x)`. This is odd and exact at `±0`.
2. **Large path, `1 <= |x| < 4`.**
   - Compute `v = |x| - 2.5`, which is exact on `1, 4)`.
   - A degree-14 Horner polynomial `N(v)` for `-erfc(|x|)`: fourteen FMAs on the words
     `0x35708dfd 0x3508b914 0xb7844584 0x3794533b 0x38aa6850 0xb98dc439 0x398784b3 0x3a12d147
     0xbb3753ba 0x3bc8308c 0xbc0d462b 0x3c08d5a2 0xbbb271a3 0x3b0ebff4 0xb9d55c4c`.
   - Then `r = N(v) + 1`. The sign of `x` is added back as an integer: `bits(y) = bits(r) + (bits(x) & 0x80000000)`.
3. **Exact selections.**
   - `|x| >= 4`, including `±inf`, gives exactly `±1`.
   - NaN inputs give the canonical NaN `0x7fc00000`.
   - The result is exactly odd: `y(-x) = -y(x)`.

The graph has 66 SSA operations: a shared prefix of 5, a small body of 15 and a large body of 46.

The printed expansion is the prefix, then `scf.if` on the prefix flag `a < 0x3f800000`: the small body in the then-region and the large body in the else-region. So a lane runs only one path. All of this sits inside the usual private `scf.if %__kcert_software_true` scope.

### Operation count against libdevice `erff`

CUDA 12.3 libdevice `erff`, the code eager PyTorch and `torch.compile` call, has the following structure (see the [evidence):

- One branchless polynomial evaluation: `abs`, two compares, `mul`, seven coefficient `selp`, six `fma` and one final `fma`. That is 20 instructions, 8 of them FP32 arithmetic.
- For `|x| >= 1.0029`, a branch to `ex2.approx.ftz.f32`, `sub`, `and` and `or`.

| Path | `fp32-erf-approx/v1` | libdevice `erff` |
| --- | --- | --- |
| Small (`|x| < 1` / `< 1.0029`) | 8 FP32 arithmetic (1 mul, 7 FMA), plus `and`, compare and branch | 8 FP32 arithmetic plus 7 selects, `abs`, `neg`, 3 compares |
| Large | 16 FP32 arithmetic (2 add, 14 FMA), plus 2 integer and 2 compare/select pairs | 9 FP32 arithmetic plus `ex2.approx` (one MUFU), `and`, `or` |

The common small path does no more FP32 arithmetic than libdevice and fewer instructions overall.

The large path trades the hardware `ex2.approx` for a longer pure polynomial. It is software only, and its proof needs only polynomial checks. A software `exp2` would cost about as many operations (rounding, a degree-5 polynomial and an exponent insertion), and its proof would compose two approximations.

## Proved bound

[FloatingErfAccuracy.v](../src/spec/numerics/FloatingErfAccuracy.v) proves the bound:

- `fp32_erf_approx_finite_accuracy`: for every finite input `x`, the result `y` is finite and
  `|y - erf x| <= 2^-22 |erf x| + 2^-150`.
  - The additive term is the subnormal rounding of the final operation near zero. It cannot be avoided: a correctly rounded erf has the same term.
- `fp32_erf_approx_choice_exact` proves that every per-site arithmetic choice gives the reference result.

The real error function is `erf x = 2/sqrt(PI) * RiemannInt (exp(-t^2)) 0 x`. It is defined in [FloatingErfFunction.v](../src/spec/numerics/FloatingErfFunction.v) with the Stdlib Riemann integral, so the reference does not depend on the approximation.

The proof has four parts:

- **The real function** ([FloatingErfFunction.v](../src/spec/numerics/FloatingErfFunction.v)).
  - The derivative `erf' = 2/sqrt(PI) exp(-x^2)` follows from the fundamental theorem of calculus (`RiemannInt_P28`), with the integral rewritten locally as a primitive.
  - It also proves oddness, monotonicity, and the tail inequality `erf t <= erf 4 + 2/sqrt(PI) exp(-16)/8` for `t >= 4`.
  - Taylor remainders of `exp` hold on the whole real line: `|exp w - T_n(w)| <= exp(max(0,w)) |w|^(n+1)/(n+1)!`.
  - A **Taylor model** of `erf` about any rational centre `c`: `erf(c+h) = erf c + K_c I(h) + err` with `I' = T_n(-2cu - u^2)` and `|err| <= K_c |h| M W^(n+1)/(n+1)!`. It follows from the mean value theorem.
- **Certified enclosures** ([FloatingErfCertificate.v](../src/spec/numerics/FloatingErfCertificate.v)).
  - `2/sqrt(PI)` is enclosed within `2^-60` with the Stdlib Machin-type series `PI_2_3_7_ineq` (20 terms).
  - `erf c` comes from the model at 0 with 71 terms. `exp(-c^2)` comes from its Taylor polynomial with 81 terms.
  - All of these are exact rational computations.
  - `erf_piece_sound` and `erf_small_sound` turn one closed computation into a real inequality, using the certified polynomial interval checker ([FloatingPolynomialCheck.v](../src/spec/numerics/FloatingPolynomialCheck.v)).
- **Approximations** ([FloatingErfApproximation.v](../src/spec/numerics/FloatingErfApproximation.v)).
  - On `[0, 1]`: `|x + x p(x^2) - erf x| <= 3.73e-9 x` and `erf x >= 0.8417 x`. The check runs in `s = x^2` against the degree-29 series.
  - On `[1, 4]`, twelve pieces of width `1/4`, each with a degree-29 Taylor model: `|1 + N(t - 5/2) - erf t| <= 1025 * 2^-36` (about `2^-26`).
  - For `t >= 4`: `|1 - erf t| <= 2^-25`.
- **Rounding** ([FloatingErfBound.v](../src/spec/numerics/FloatingErfBound.v)).
  - A generic Horner envelope `erf_horner_sound` covers coefficient lists. Its error recursion is evaluated in rational arithmetic.
  - The small path rounds `s` with a Lipschitz step from `s` to `x^2`, then the Horner chain (error `<= 1.358 u`) and the final FMA. The total is `<= 3.53 u |erf x|`.
  - The large path has the exact shift, the Horner chain (error `<= 1.218 u`) and the final addition. The total is `<= 2.75 u |erf x|`.
  - Here `u = 2^-24`.

| Profile | Proved | Measured (all 2^32 inputs) |
| --- | --- | --- |
| `fp32-erf-approx/v1` | `2^-22 |erf x| + 2^-150` | `2^-23.77` for `|x| < 1`, `2^-23.59` for `|x| >= 1` |

The exhaustive host check finds no violation of the special classes, the oddness or the bound.

## Expansion, native coupling and contract

`software_erf_prefix`, `software_erf_small_body` and `software_erf_large_body` are in [NormalizedSoftwareErf.v](../src/spec/ir/NormalizedSoftwareErf.v).

[FP32ErfExpansion.v](../src/analyses/software/FP32ErfExpansion.v) decodes the two straight paths, `prefix ++ small` and `prefix ++ large`. For each path it proves that the path returns, under every per-site choice, its graph result together with the prefix flag `software_erfa_flag`.

The native relation `software_erfa_macro_execution` in [SoftwareUnaryNative.v](../src/analyses/numerics/SoftwareUnaryNative.v) has one constructor per path. Each constructor records a permitted alpha-renamed trace of its path and the flag value that selects it, which is the printed `scf.if`.

[SoftwareErfNativeCoupling.v](../src/analyses/numerics/SoftwareErfNativeCoupling.v) proves that the result of the selected path is exactly the declared result: `software_erfa_small_branch_exact` and `software_erfa_large_branch_exact`. So `software_erfa_macro_exact` holds, and `expanded_software_native_instruction_refinement` covers the new constructor.

As before, the ordinary native premise is false on all software constructors. The backend correspondence boundary is the documented one: the strict primitives lower to `fma.rn`, `add.rn` and `mul.rn` and to integer PTX, and `scf.if` lowers to a branch.

The lazy guarded form also accepts `math.erf`: `scf.if %c -> (f32) { %e = math.erf %x {...}; scf.yield %e } else { scf.yield %x }`.

`numerical_contract.arithmetic_profiles` gets one entry per declared site, derived in Rocq. Its `finite_input_outcomes` has these fields:

- `domain.condition: every finite input`;
- the reference definition;
- `finite_relative_error` with `relative_numerator`, `relative_denominator` and `additive_power_of_two`.

The contract data in [SoftwareArithmeticContract.v](../src/spec/problem/SoftwareArithmeticContract.v) carries the new reference tag `SoftwareReferenceErf`, and `declared_software_scalar_contract_sound` proves the data.

## Consumers

**GELU** (KernelBench L1-026) is `(x * 0.5) * (1 + erf(x * 0x3F3504F3))`, PyTorch's FP32 constants and order. It is in the [GELU package](../bench/problems/kernelbench_gelu/README.md).

Its whole-expression policy follows from the bound above, together with the declared exact value `erf = ±1` for `|z| >= 4`:

```text
|Y - g| <= 2^-23 |g| + 2^-22 min(|x|, 6) + 2^-147,   g = 0.5 x (1 + erf(x / sqrt 2)).
```

The bound is at most 1/64 of the evaluator's `atol = rtol = 1e-4`.

## Validation

```sh
make floating-erf-software-regression
python3 test/compiler/test_fp32_erf_source_api.py
python3 test/local/test_gelu_erf_policy.py
CUDA_VISIBLE_DEVICES=1 python3 test/differential/fp32_erf_source_conformance.py --output <directory>
```

- The [fixtures](../test/compiler/fp32_erf_fixtures.py) hold an independent numpy/`fmaf` trace and a high-precision oracle: exact rational inputs, a 160-digit Maclaurin `erf` and a Machin `pi`. They check the stated bound on boundary and random words.
- The Rocq regression checks the engine against the independent trace on 240 boundary words, and checks the decoder refusals.
