# KernelBench FP32 MinGPT NewGELU

This package tracks [issue #335](https://github.com/ut-infraai/kcert/issues/335), part of tracker [#264](https://github.com/ut-infraai/kcert/issues/264).

The pinned KernelBench Level 1 problem 88 computes
`0.5 * x * (1.0 + tanh(sqrt(2/pi) * (x + 0.044715 * pow(x, 3.0))))` on a contiguous FP32 `[8192, 8192]` tensor from `torch.rand`.
That is 67,108,864 elements, with 256 MiB in and 256 MiB out.
The upstream model, evaluator, license and provenance are pinned to KernelBench revision `423217d9`.
The evaluator criterion is `torch.allclose(model, candidate, atol=1e-4, rtol=1e-4)`.

**Status: the target is met with the declared hardware profiles of [#370](https://github.com/ut-infraai/kcert/issues/370).**
The registered schedule `loop.parallelize 32768x512` + `loop.vectorize 4` takes 0.3236 ms in both evaluator trials.
Warmed, graph-captured `torch.compile` takes 0.3277 ms in both trials, so KDSL is 1.3% faster.
Eager PyTorch takes 2.887 ms, so KDSL is 8.9 times faster.

- In 96 × 96 sample pairs per trial, the KDSL sample is the faster one with probability 0.959 (trial 0) and 0.976 (trial 1).
- Every round median of KDSL is below every round median of `torch.compile`.
- Every output word meets the derived policy and the evaluator criterion.
- The result rests on the hardware model `hw` of profile `a100-fp32-approx-instructions/v1`, written `hw_ex2` and `hw_rcp` below, and on the device premise that the A100 instructions compute a documented model (`a100_fp32_approx_instructions_conformance`; no axioms).

## Source

[source_hw.mlir](source_hw.mlir) is a 64-element fixture. [workload.py](workload.py) gives the same source at any static capacity:

```mlir
%square = arith.mulf %x, %x : f32
%cube = arith.mulf %square, %x : f32
%scaled_cube = arith.mulf %cube, %cubic : f32          // 0x3D372713
%inner = arith.addf %x, %scaled_cube : f32
%z = arith.mulf %inner, %scale : f32                    // 0x3F4C422A
%w = arith.mulf %z, %minus_two : f32
%e = math.exp %w {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
%denominator = arith.addf %e, %one : f32
%complement = arith.divf %two, %denominator {kcert.arithmetic = "fp32-div-hw/v1"} : f32
%half_x = arith.mulf %x, %half : f32
%y = arith.mulf %half_x, %complement : f32
```

- **`torch.pow(x, 3.0)`** is `(x * x) * x`: two round-to-nearest multiplications. PyTorch's CUDA kernel special-cases exponent 3 the same way.
- **Constants:** `0.044715` is `0x3D372713` (0.044714998453855515), and `sqrt(2/pi)` is `0x3F4C422A` (0.7978845834732056). Both are the nearest-even FP32 roundings of the Python doubles, which is what PyTorch does with a Python scalar operand.
- **`0.5 * x`** is the exact multiplication by `0x3F000000`.
- **Measured agreement:** on GPU 1 (torch 2.11.0+cu128), eager CUDA results for `pow`, the two scaled products, `z` and `0.5 * x` are bitwise equal to these FP32 operations. The test covered 9.4 M words from `torch.rand`, from `5 * randn`, and up to 5e12.
- **`tanh`:** the source uses `1 + tanh(z) = 2 / (1 + exp(-2z))`. This is the building block `q(w) = 2 / (exp(w) + 1)` of the hardware Tanh source of #333 / #380, which computes `tanh x = 1 - q(2x)`, here evaluated at `w = -2z`. The form was agreed on #264.
  - The literal form `1 + (1 - q(2z))` cancels for negative `z`: it computes `2 - 2 * hw_rcp(1)` there.
  - The declared `rcp.approx` set permits `hw_rcp(1) = 1 ± 2^-23`, so the literal form's declared error grows like `|x| * 2^-22`, and it has no relative policy.
  - The complement form never subtracts.
- **Profiles:**
  - `fp32-exp-hw/v1` prints as `mul.rn.f32` by `0x3FB8AA3B`, then `ex2.approx.f32`.
  - `fp32-div-hw/v1` prints as `rcp.approx.f32`, then `mul.rn.f32` by 2, which is exact.
- **Meaning:** the source meaning is deterministic for each hardware model, with its functions `hw_ex2` and `hw_rcp`.
- **Refused at intake:**
  - an unannotated `math.exp`;
  - unknown profile versions;
  - a fast-math flag on the division;
  - `math.tanh`;
  - `arith.negf`.

  The records are in evidence/intake-small.
- **Caller contract:** any FP32 input encoding, four-byte alignment, and an active count from zero through capacity. The output is write-only. Inactive output bytes and allocation tails stay observable.
- **Native observation:** `hardware-arithmetic-outputs/v1`.

## Numerical policy

All KDSL stages are exact refinements of this source. The bound below relates the source to the exact NewGELU with the exact real constants. With

```text
z* = sqrt(2/pi) (x + 0.044715 x^3),  s* = 1 / (1 + exp(-2 z*)),  y* = x s* = 0.5 x (1 + tanh z*),
```

every finite input meets

```text
|Y - y*| <= 2^-19 (1 + |z*| (1 - s*)) |y*| + 2^-110.
```

There is one exception, `|x|` within 2^-19 of the largest finite float. There `Y` may instead be the infinity of the sign of `x`, which the policy allows only where `|y*| + bound >= 2^128 - 2^103`.
Special inputs map as follows: NaN gives a NaN, `+inf` gives `+inf`, and `-inf` gives a NaN (`-inf * 0`, as in PyTorch).

The derivation uses only the declared bounds of `fp32_exp_hw_permitted_declared` and `fp32_div_hw_permitted_core`, plus one rounding per strict operation (`u = 2^-24`).

1. **The argument `z`.** `x` and `0.044715 x^3` have the same sign, so the addition never cancels.
   With the constant roundings (`|K1/0.044715 - 1|`, `|K0/sqrt(2/pi) - 1| <= u`) and five roundings, `z = z* (1 + theta)` with `|theta| <= 7u`.
   Underflow in `x*x` or `x^3` adds at most 2^-148 in absolute terms.
   `w = -2z` is exact.
2. **The exponential.** `|E - exp(w)| <= rho(w) exp(w) + 2^-125`, where `rho(w) = 2^-20 + 2^-23 |w|`. Also `exp(w) = exp(-2z*) exp(-2 z* theta)`.
   So `1 + E = (1 + t*)(1 + g)` with `t* = exp(-2z*)` and `|g| <= (2^-20 + (2^-22 + 14u) |z*| + O(2^-40)) (1 - s*) + 2^-125`.
3. **The division.** `D = RN(1 + E) >= 1`. For `D < 2^126`, `q = (2/D)(1 + d) + e` with `|d| <= 2^-21` and `|e| <= 2^-149`.
   `RN(0.5x)` is exact except for subnormal `x`. The final product rounds once.
   Together: `|Y/y* - 1| <= 2^-21 + 2u + |g| + O(2^-40)`.
   Here `2^-21 + 2u + 2^-20 < 1.6e-6 < 2^-19` and `2^-22 + 14u < 1.08e-6 < 2^-19`.
   The absolute terms (`|x| 2^-150` and the subnormal roundings) are relative for `x >= 0`, where `s* >= 1/2`. For `x < 0` here, `|x| < 10`, so they fall below 2^-110.
4. **Large negative `z`.** For `D >= 2^126`, which needs `z* < -43.6` and `x < -9.9`, the reciprocal is at most `2^-126 + 2^-148`, or `+0` for `D = +inf`. Then `|Y| <= 10 * 2^-125` wherever `D` is finite, and `Y = -0` where `E` or `D` is infinite. The exact value satisfies `|y*| <= |x| exp(-87)`.
   If `t = w log2 e > 128`, the declared `ex2` reading permits only `+inf`.
5. **Large positive `z`.** If `w = -inf`, or `E < 2^-24`, then `D = 1`, `q = 2 hw_rcp(1)` and `|Y/y* - 1| <= 2^-23 + u`.

**Margin against the evaluator.** On a dense grid, the bound is at most 1.9% of `1e-4 + 1e-4 |y*|`, so the margin is at least 52 times.
- For `x < 0` the bound stays below `5.2e-7`.
- For `x >= 0` it is about `1.9e-6 |y*|`.
- The remaining term is PyTorch's own error, which rests on the CUDA `tanhf` accuracy and on the measured agreement below. It is not a KDSL proof obligation.

**Exact-arithmetic test.** [test/local/test_new_gelu_hw_policy.py](../../../../../test/local/test_new_gelu_hw_policy.py) checks the policy with exact host arithmetic and an 80-digit decimal `exp`, on 1,700 inputs.
- The inputs include zeros, subnormals, the `x^2` underflow and `x^3` overflow edges, the exponential overflow edge near `x = -10`, values up to `±3.4e38`, and the `torch.rand` domain.
- For each input it checks every denominator word `D` between the ones produced by the smallest and largest permitted `ex2` results.
- For each `D` it checks both extreme permitted reciprocals and the model witness. `Y` is monotone in the reciprocal for fixed `D`, so this covers every source result.
- It checks that out-of-bound results are rejected.

## Independent references

- [workload.py](workload.py) has a NumPy FP32 trace of the source, with `hw_ex2` and `hw_rcp` realized by the consistency witnesses (nearest FP32 `2^t`, correctly rounded `1/D`). This is how the extracted CPU model realizes them.
- `hardware_policy_holds` is the exact decimal oracle of the policy.
- The modeled stages equal this trace bitwise on every small caller.

## Registered schedule and results

Start from the source at the original capacity, `fixture(FULL)`:

```python
compiler.apply(compiler.propose('loop.parallelize', [8], integers=[32768, 512]))
compiler.apply(compiler.propose('loop.vectorize', [15], integers=[4]))
```

- Both are existing registered passes. With the deterministic hardware semantics their proofs apply unchanged. No shared compiler file changed.
- With `32768 x 512` threads and width 4, each thread handles one packet.
- **PTX:** `v4` global loads and stores, 5 `ex2.approx.f32` and 5 `rcp.approx.f32` (four lanes and the scalar tail), 40 `mul.rn.f32` and 15 `add.rn.f32`. There is no `.ftz`, no other `.approx`, no `div` and no FMA.
- **SASS:** 200 instructions and no `FFMA`. The kernel uses 28 registers, with no stack, local or shared memory.
- experiment.py builds each candidate with the pinned `baseline` recipe and replays it in a fresh process. Admission and replay run outside the GPU lock.

### Launch sweep (trial 0, captured medians, ms)

| Schedule | Packets per thread | Time |
| --- | ---: | ---: |
| **vector `32768x512`** | 1 | **0.3236** |
| vector `65536x256` | 1 | 0.3246 |
| vector `262144x64` | 1 | 0.3256 |
| vector `16384x1024` | 1 | 0.3267 |
| vector `131072x128` | 1 | 0.3267 |
| vector `65536x128` | 2 | 0.3277 |
| vector `32768x256` | 2 | 0.3287 |
| vector `16384x256` | 4 | 0.3323 |
| vector `1728x256` | about 38 | 0.3492 |
| scalar `262144x256` | 1 element | 0.3763 |
| `torch.compile(Model)` | | 0.3277 |
| Eager `Model` | | 2.8892 |

Launch shape matters at this size. One packet per thread with 512-thread blocks is best. Grid-stride loops cost 1–8%, and the scalar stage costs 16%.
The records are in evidence/sweep-run0.

### Complete original-shape checks

Each run uses one correctness trial of the pinned evaluator. The input is generated on the host with `torch.rand` and copied to the device. No tensor is written to disk.

| Trial | Seed | Input SHA-256 |
| --- | ---: | --- |
| 0 | 734796314 | `85ec0852ae44d32ba097039314707673568602e15da12f2928ab86450b95891e` |
| 1 | 576165995 | `10abbd153df1d16d1399a955d860c5badbd1c2218a4c141c457a35b923fb3b6c` |

The following holds for all four timed candidates and both active counts (67,108,864 and 67,108,827), in both trials, before and after graph capture:

- **Policy:** every output word meets the declared policy in binary64. The worst case is 0.109 of the bound; the maximum absolute error against `y*` is `1.52e-7` and the maximum relative error is `2.27e-7`.
- **Evaluator criterion:** `allclose(eager model, KDSL, atol=1e-4, rtol=1e-4)` holds.
- **Caller bytes:** the input bytes, the inactive output bytes and both 4096-byte allocation tails stay unchanged.

The eager and compiled models meet `allclose(model, y*, 1e-4, 1e-4)`, with a maximum absolute error of `1.05e-7`.

The guarded native checks cover the source, parallel and vector stages: 32 small callers each, 96 launches in total.
- **Callers:** each has 4096-byte external guards on both sides of every allocation, and pointer residues 0, 4, 8 and 12 modulo 16.
- **Model:** the model equals the independent witness trace bitwise. The parallel and vector models equal the source model.
- **Per stage:** 15,920 bytes were compared bitwise and 628 output words within the policy. 572 of those words are bitwise equal to the model word.
- **Sanitizer:** Compute Sanitizer memcheck runs the same checks; see evidence/native-sanitizer.

### Matched measurements

The table gives median CUDA-event times in milliseconds on A100 GPU 1, with 96 randomized, interleaved samples per operation and trial (3 rounds of 32).
A captured row times one replay of a CUDA graph containing the complete operation. Builds, transfers, checks and compilation are excluded.
The event resolution at this size is about 1 µs, so the medians are quantized.

| Operation | Trial 0 captured | Trial 0 uncaptured | Trial 1 captured | Trial 1 uncaptured |
| --- | ---: | ---: | ---: | ---: |
| **KDSL hardware vector `32768x512`** | **0.3236** | 0.3246 | **0.3236** | 0.3246 |
| KDSL hardware vector `65536x256` | 0.3246 | 0.3267 | 0.3246 | 0.3267 |
| KDSL hardware vector `16384x1024` | 0.3256 | 0.3277 | 0.3256 | 0.3277 |
| KDSL hardware vector `262144x64` | 0.3267 | 0.3277 | 0.3267 | 0.3277 |
| `torch.compile(Model)` | 0.3277 | 0.4214 | 0.3277 | 0.4157 |
| Eager `Model` | 2.8867 | 2.9286 | 2.8867 | 2.9245 |

- The captured means are 0.3232 / 0.3233 ms for KDSL against 0.3274 / 0.3274 ms for `torch.compile`.
- The uncaptured `torch.compile` rows include host dispatch inside the event interval, so they are not a device-time comparison.
- Records: final-run0, final-run1, native-guarded.

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16
python3 extract/build_public.py
python3 extract/build_public.py --backend native
python3 test/local/test_new_gelu_hw_policy.py
python3 bench/problems/kernelbench_new_gelu/preflight.py --output outputs/issue-335/intake-small
python3 bench/problems/kernelbench_new_gelu/preflight.py --full --output outputs/issue-335/intake-full
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_new_gelu/guarded_checks.py --output outputs/issue-335/native-guarded
CUDA_VISIBLE_DEVICES=1 OMP_NUM_THREADS=16 <pytorch-python> bench/problems/kernelbench_new_gelu/experiment.py \
  --output <large-output-directory> --trial 0 --tails --repetitions 32 --rounds 3 \
  --candidate vector:32768x512 --candidate vector:65536x256 --candidate vector:262144x64 --candidate vector:16384x1024
```

The native checks and the experiment acquire `/tmp/kcert-gpu.lock` themselves. When running the guarded checks under `compute-sanitizer`, pass `--launch-timeout 0`, because the process may wait for the lock before it creates a CUDA context.
