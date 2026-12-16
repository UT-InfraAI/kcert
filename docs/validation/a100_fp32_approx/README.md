# A100 (`sm_80`) FP32 Approximate Transcendental Validation

Exhaustive 2^32-word device sweeps on A100 (`sm_80`) for the four non-FTZ FP32 approximate unary PTX instructions:
`rsqrt.approx.f32`, `tanh.approx.f32`, `sin.approx.f32`, and `cos.approx.f32`.

## Device and Toolchain

- **Device:** NVIDIA A100 80GB PCIe, UUID `GPU-REDACTED`, compute capability 8.0 (`sm_80`), VBIOS `92.00.90.00.0F`, driver `580.178.04`, ECC enabled, MIG disabled.
- **Toolchain:** `nvcc` / `ptxas` 13.0.88, compiled with `-O3 -arch=sm_80`.
- **Verified SASS instructions (`cuobjdump -sass`):** `MUFU.RSQ`, `MUFU.TANH`, `MUFU.SIN`, `MUFU.COS` (all four are natively supported on `sm_80`).
- **Oracle:** IEEE-754 binary64 on device for exhaustive 2^32-word scans, with every reported worst-case witness independently rechecked using 80-digit decimal arithmetic (and exact integer arithmetic for `rsqrt`).

## Summary of Results

| Instruction | SASS | Inputs | Device time | Declared premise bound | Observed worst error | Worst witness (`x -> y`) | Violations |
| --- | --- | ---: | ---: | --- | --- | --- | ---: |
| `rsqrt.approx.f32` | `MUFU.RSQ` | 4,294,967,296 | 0.210 s | Positive normals: rel err <= `8990688 / 2^46` (`~2^-22.9`) | rel `1.2467e-7` (`0.9758x` bound); `1.5145` ULP | `0x01020000 -> 0x5eb39f18` (ULP: `0x00820399 -> 0x5efe0267`) | 0 |
| `tanh.approx.f32` | `MUFU.TANH` | 4,294,967,296 | 0.386 s | Normals: rel err <= `2^-11` (`1/2048`) | rel `1.1126e-5` (`0.0228x` bound); abs `7.9842e-6`; `133.95` ULP | `0x3f17040f -> 0x3f07a268` (abs/ULP: `0x3f9bfff8 -> 0x3f56dbe4`) | 0 |
| `sin.approx.f32` | `MUFU.SIN` | 4,294,967,296 | 0.242 s | `|x| <= 2*pi`: abs err <= `2^-20`; `|x| <= 2^16`: abs err <= `2^-6` | `|x|<=pi`: `3.4745e-7`; `|x|<=2*pi`: `6.5047e-7` (`0.6821x 2^-20`); `|x|<=2^16`: `8.7745e-3` | `0x40527e14 -> 0xbe1657c8` (`2*pi`); `0x477ffa74 -> 0x3d16c306` (`2^16`) | 0 |
| `cos.approx.f32` | `MUFU.COS` | 4,294,967,296 | 0.256 s | `|x| <= 2*pi`: abs err <= `2^-20`; `|x| <= 2^16`: abs err <= `2^-6` | `|x|<=pi`: `4.0382e-7`; `|x|<=2*pi`: `7.0946e-7` (`0.7439x 2^-20`); `|x|<=2^16`: `8.7710e-3` | `0x409ccdb6 -> 0x3e3f198d` (`2*pi`); `0x477fa740 -> 0xbc490e80` (`2^16`) | 0 |

## Key Empirical Observations

1. **`rsqrt.approx.f32` matches Hopper's table exactly:** The positive-normal worst relative error (`1.246685072948685e-7`, ratio `0.975761398554` to `8990688 / 2^46`) occurs at `0x01020000 -> 0x5eb39f18`, matching the exact same mantissa/even-exponent family as the H100 witness in `src/spec/profiles/h100_v0/Rsqrt.v` (`0x09020000 -> 0x5ab39f18`). All 8,388,607 negative subnormals return NaN (0 return `-inf`); all 8,388,607 positive subnormals return positive normals within the same `1.2467e-7` relative bound (`1.5099` ULP).
2. **`tanh.approx.f32` is natively supported on `sm_80`:** Compiles to `MUFU.TANH`. Exact special cases hold across all 2^32 words (`NaN -> NaN`, `+-inf -> +-1.0`, `+-0 -> +-0`, every subnormal `y = x`), odd symmetry `tanh(-x) = -tanh(x)` has 0 violations, finite inputs saturate to exact `+-1.0` for `|x| >= 8.0` (largest `|x|` with `|y| < 1` is `0x40ffffff`), and maximum normal relative error is `1.1126e-5` (only `2.28%` of the PTX ISA `2^-11` envelope).
3. **`sin.approx.f32` and `cos.approx.f32` domain & flush behavior:**
   - All 4,278,190,078 finite inputs yield finite outputs in `[-1, 1]` with exact symmetry (`sin(-x) = -sin(x)`, `cos(-x) = cos(x)`).
   - `cos.approx.f32` maps `+-0` and every subnormal to exact `+1.0`.
   - `sin.approx.f32` flushes all subnormals (and tiny normals up to `0x34490fdb`, `~1.87e-7`) to signed zero matching the sign bit of `x`.
   - On `[-pi, pi]`, both instructions stay strictly below `2^-20.9` (`sin`: `0.680x`, `cos`: `0.790x`). On `[-2*pi, 2*pi]`, `2^-20.9` is exceeded (327,300 `sin` words and 436,298 `cos` words), whereas `2^-20` (`1 / 1048576`) holds with 0 violations (`sin`: `0.682x`, `cos`: `0.744x`). On `[-2^16, 2^16]`, hardware range reduction grows error linearly to `~8.77e-3`, staying well inside `2^-6` (`1 / 64`).

## Formal Premises

- `src/spec/profiles/a100_v0/Rsqrt.v`
- `src/spec/profiles/a100_v0/Tanh.v`
- `src/spec/profiles/a100_v0/Trig.v`
- Raw machine-readable metrics: [summary.json](summary.json)
