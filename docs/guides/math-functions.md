# Math functions

This guide lists the FP32 operations beyond addition and multiplication that the source compiler accepts.
You will learn which operations are strict IEEE operations, which need a declared profile, and what bound each profile proves.

## Two kinds of operation

**Strict operations** have one correct IEEE 754 result.
KCert proves that its model computes exactly that result, for every input, including special values.
You write them as ordinary MLIR.

**Declared functions** such as `exp`, `log` and `erf` have no single correct FP32 result in practice.
KCert accepts them only when the source names a **profile** with the `kcert.arithmetic` attribute.
The profile fixes the algorithm, and a Rocq theorem bounds its result against the real function.

!!! warning "Unannotated functions are refused"
    An ordinary `math.exp`, `math.log`, `math.log1p` or `math.erf` is refused at admission.
    So are unknown profile versions, a profile on the wrong operation, extra attributes, nonempty fast-math flags, rounding overrides and FP16 operands.
    An explicit empty fast-math attribute is accepted.

## Strict FP32 operations

All strict operations use nearest-even rounding and empty fast-math flags.

| Operation | MLIR | Notes |
| --- | --- | --- |
| Addition, multiplication | `arith.addf`, `arith.mulf` | The base arithmetic. See the [FP32 tutorial](../get-started/fp32.md). |
| Subtraction | `arith.subf` | Defined as `x + (-y)`. `x - x = +0` for every finite `x`. |
| Fused multiply-add | `math.fma` | One rounding of `x*y + z`. FMA appears only where the source writes it. |
| Square root | `math.sqrt` | Correctly rounded. Prints as `llvm.nvvm.sqrt.rn.f`, which lowers to `sqrt.rn.f32` without `.ftz`. |
| Division | `arith.divf` | Strict IEEE division when it has no profile annotation. |

Each strict operation has a proof that it agrees with the Flocq reference (`Bminus`, `Bsqrt` and so on) for every valid input and rounding mode, including NaNs, infinities and both zero signs.
Subnormals are kept.
NaN results use the [arithmetic NaN relation](../concepts/numerics.md#nan-results).

!!! note "Why the square root needs a direct intrinsic"
    The ordinary lowering of `math.sqrt` in the pinned backend calls `__nv_sqrtf`, which contains `sqrt.approx.f32`.
    KCert prints the rounded intrinsic directly, so the PTX matches the strict source.
    The native PTX validator rejects approximate instructions that the source does not declare.

FP16 FMA is also strict. It rounds once in FP16; see [low precision](low-precision.md).

## Declared FP32 profiles

Write a profile as an attribute on the operation:

```mlir
%y = math.exp  %x {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
%q = arith.divf %a, %b {kcert.arithmetic = "fp32-div-approx/v1"} : f32
%l = math.log  %x {kcert.arithmetic = "fp32-log-approx/v1"} : f32
%z = math.log1p %x {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
%e = math.erf  %x {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
```

### Software profiles

A software profile is a fixed graph of strict operations: nearest-even FP32 FMA, addition and multiplication, exact 32-bit integer operations, bitcasts and selections.
The meaning of the operation is the reference execution of that graph.
No device premise is added, because the graph uses no approximate instruction.

| Profile | Operation | Proved bound (finite inputs) | Size |
| --- | --- | --- | --- |
| `fp32-exp-approx/v1` | `math.exp` | `|y - exp x| <= 2^-20 exp x + 2^-125`, or `y = +inf` and `exp x >= 2^128` | 40 operations |
| `fp32-exp-software/v2` | `math.exp` | `|y - exp x| <= exp x / 10000 + 2^-150`, or `y = +inf` near overflow | 55 operations |
| `fp32-div-approx/v1` | `arith.divf` | For `2^-126 <= |b| < 2^125`: `|q - a/b| <= 2^-21 |a/b| + 2^-149`, or an infinity with `|a/b| >= 2^128 (1 - 2^-21)` | 30 operations |
| `fp32-log-approx/v1` | `math.log` | For `x > 0`: `|y - ln x| <= 2^-21 |ln x|` | 55 operations |
| `fp32-log1p-approx/v1` | `math.log1p` | For `x > -1`: `|y - ln(1+x)| <= 2^-20 |ln(1+x)|` | 58 operations |
| `fp32-erf-approx/v1` | `math.erf` | `|y - erf x| <= 2^-22 |erf x| + 2^-150` | 66 operations |

Special values are exact selections.
For example, the exponential returns `+inf` for `+inf`, `+0` for `-inf` and `1` for both zeros; the logarithm returns `-inf` for both zeros and NaN for negative inputs; `erf` returns exactly `±1` for `|x| >= 4` and is exactly odd.
NaN inputs return the canonical NaN `0x7fc00000`.

The bounds for the logarithms have no additive term, so they stay relative near `x = 1` and, for `log1p`, near `x = 0`.

Each guide in the maintainer manual gives the algorithm, the coefficients and an exhaustive or boundary host check.
For example, an exhaustive host evaluation of all 2^32 inputs of `fp32-exp-approx/v1` measured a maximum relative error of `4.5e-7`, inside the proved `2^-20` (about `9.5e-7`).

### Hardware profiles

The hardware profiles use the GPU's approximate instructions.
They are faster, but they need a device premise.

| Profile | Instructions | Proved bound | Premise |
| --- | --- | --- | --- |
| `fp32-exp-hw/v1` | `mul.rn.f32` by `log2(e)`, then `ex2.approx.f32` | With `rho(x) = 2^-20 + 2^-23 |x|`: `|y - exp x| <= rho(x) exp x + 2^-125`, or `+inf` near overflow | `ex2.approx` within its documented bound |
| `fp32-div-hw/v1` | `rcp.approx.f32` on the divisor, then `mul.rn.f32` | For `2^-126 <= |b| < 2^126`: `|y - a/b| <= 2^-21 |a/b| + 2^-149` | `rcp.approx` within its documented bound |
| `fp32-log-hw/v1` | `lg2.approx.f32`, then `mul.rn.f32` by `ln 2` | For positive finite `x` in binade `E`: `|y - ln x| <= 2^-23 + 3·2^-24 |E| + 2^-23 |ln x| + 2^-150` | `lg2.approx` within its documented bound |

None of these sequences uses `.ftz`.

The premise is that the instruction's results lie in the set that the PTX documentation permits.
It is a named hypothesis (`fp32_hardware_documented`), never an axiom.
Its A100 and H100 instances have exhaustive device evidence: sweeps of all 2^32 inputs per instruction, with no violations, and bitwise determinism across runs and SMs.

!!! warning "Why not `div.approx.f32`"
    PTX documents a maximum error of 2 ulp for `div.approx.f32`.
    Sweeps on an A100 measured 2.097 ulp, so the documented statement does not hold on that device.
    KCert therefore builds hardware division from `rcp.approx.f32`, which meets its documented bound on every input.

## Choosing a profile

- Use a **strict** operation whenever one exists. It is exact against the source and adds no premise.
- Use a **software profile** when you need a transcendental function and want no device premise.
- Use a **hardware profile** when the function is on the critical path and you accept the documented-instruction premise.

The compiler binds the profile name, its bound and the source position of each declared operation into the numerical contract.
These entries come from the decoded source, not from user-supplied numbers, and they are part of the replay and build receipts.

!!! note "Whole-expression bounds"
    A profile bounds one operation.
    A kernel package can combine these bounds into a bound for a whole expression.
    For example, the KernelBench GELU package computes `0.5 x (1 + erf(x / sqrt 2))` with `fp32-erf-approx/v1`.
    Its whole-expression bound is at most 1/64 of the evaluator's `atol = rtol = 1e-4`.

## Further reading

- [Numerical correctness](../concepts/numerics.md): exact results, declared functions and output budgets.
- [Trust boundary](../concepts/trust-boundary.md): the hardware hypotheses and their evidence.
- Maintainer manual guides:
  [subtraction](https://github.com/ut-infraai/kcert/blob/main/docs/FP32_SUBTRACT_GUIDE.md),
  [square root](https://github.com/ut-infraai/kcert/blob/main/docs/FP32_SQRT_GUIDE.md),
  [FMA](https://github.com/ut-infraai/kcert/blob/main/docs/FP32_FMA_PUBLIC_GUIDE.md),
  [software exponential](https://github.com/ut-infraai/kcert/blob/main/docs/FP32_SOFTWARE_EXP_GUIDE.md),
  [approximate exp and division](https://github.com/ut-infraai/kcert/blob/main/docs/FP32_APPROX_GUIDE.md),
  [log and log1p](https://github.com/ut-infraai/kcert/blob/main/docs/FP32_LOG_GUIDE.md),
  [error function](https://github.com/ut-infraai/kcert/blob/main/docs/FP32_ERF_GUIDE.md) and
  [hardware approximations](https://github.com/ut-infraai/kcert/blob/main/docs/FP32_HW_APPROX_GUIDE.md).
