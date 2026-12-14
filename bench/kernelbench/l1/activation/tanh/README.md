# KernelBench FP32 Tanh

This study tracks [issue #333](https://github.com/ut-infraai/kcert/issues/333), round 6 of [tracker #264](https://github.com/ut-infraai/kcert/issues/264).
The pinned upstream model applies `torch.tanh` to an FP32 `[4096, 393216]` tensor from `torch.rand`: 1,610,612,736 elements, 6 GiB in and 6 GiB out.
The pinned evaluator compares outputs with `torch.allclose(atol=1e-4, rtol=1e-4)`.
Provenance binds the source, evaluator and license to KernelBench `423217d9`.

**Status: the target is met with the declared hardware profiles of [#370](https://github.com/ut-infraai/kcert/issues/370).** The registered schedule `loop.parallelize 3145728x128` + `loop.vectorize 4` of the [hardware source](#hardware-profiles-370) takes 7.563 ms in both seeds. Warmed `torch.compile` takes 7.622 and 7.624 ms, so KDSL is 0.8% faster; eager takes 7.657 and 7.658 ms. These are queued device-event medians.
- Every output word meets the derived policy `|Y - tanh x| <= 2^-19` and the pinned criterion.
- The result rests on the hardware model `hw` of profile `a100-fp32-approx-instructions/v1`, written `hw_ex2` and `hw_rcp` below, and on the device premise that the A100 instructions compute a documented model (`a100_fp32_approx_instructions_conformance`; no axioms).

**Strict FP32 (the historical study below, draft #350): blocked.** Every strict-FP32 KDSL candidate loses to warmed `torch.compile` at the original shape. The best registered schedule of the issue's `exp` form takes 8.08 ms against 7.62 ms, and a cheaper exp-free rational form takes 7.78 ms. The kernel is not limited by transport: an exp-free kernel with the same transport reaches 7.60 ms. The [Result](#result) section has the numbers and the blocker.

## Sources

Both sources share one caller contract, [contract.json](contract.json): separate input and output views, any active prefix `0 <= n <= capacity`, four-byte alignment and a fully initialized input.
[workload.py](workload.py) instantiates each source at any capacity, including the original one.

| Form | Source | Expression | Primitives per element |
| --- | --- | --- | --- |
| `exp` | [source_exp.mlir](source_exp.mlir) | `1 - 2 / (exp(2x) + 1)` with `math.exp {kcert.arithmetic = "fp32-exp-software/v2"}` ([#248](https://github.com/ut-infraai/kcert/issues/248)) | 55 for the exp, then `mulf`, `addf`, `divf` and `subf` ([#315](https://github.com/ut-infraai/kcert/issues/315)) |
| `rational` | [source_rational.mlir](source_rational.mlir) | `c = clamp(x·1, ±C)`, `y = c · (P(c²) / Q(c²))`, with degree-6 `P` and degree-3 `Q` | 26: 2 compares, 2 selects, 21 multiplications and additions, one division |
| `hw` | [source_hw.mlir](source_hw.mlir) | the `exp` expression with `math.exp {kcert.arithmetic = "fp32-exp-hw/v1"}` and `arith.divf {kcert.arithmetic = "fp32-div-hw/v1"}` ([#370](https://github.com/ut-infraai/kcert/issues/370), [section](#hardware-profiles-370)) | 7: `mul`, `mul` + `ex2.approx`, `add`, `rcp.approx` + `mul`, `sub` |

**exp form.** `1 - 2/(e + 1)` with `e = exp(2x)` handles every input:
- `2x` is exact unless it overflows; then `e = +inf` and the output is exactly 1.
- An underflowing `e` gives exactly -1.
- NaN inputs give NaN.
- `(e - 1)/(e + 1)` is equivalent near zero, but `exp(2x) = +inf` makes it `inf/inf = NaN` for `x >= 44.4`.

The declared exp returns exactly 1 for `|2x| <= 2^-20`, so this form returns `+0` for `|x| <= 2^-21`. Its absolute error there is at most `2^-21`, but its relative error is 1.

**rational form.** The constants are FP32 words; [workload.py](workload.py) generates the source, and the checked-in file equals the generated text.
- The coefficients are the [Eigen](https://eigen.tuxfamily.org) `generic_fast_tanh_float` constants. The numerator's constant term is set equal to the denominator's, so `c · (P/Q)` is exactly `c` for tiny `c`, subnormals included.
- `C = 7.90531110763549805`.
- Every operation is one strict, separately rounded FP32 multiplication, addition or division. There is no FMA, because `loop.vectorize` refuses `math.fma`.
- The multiplication by one gives the clamp selects the arithmetic provenance that the native observer requires. LLVM removes it.

Lower-degree variants `rational43` and `rational33` (degrees 4/3 and 3/3, `C = 9`) are fitted with scripts in this package and are kept for the measurements.

## Numerical policy

The exhaustive scan evaluates each source's exact strict-FP32 trace on all 2^32 input words, using the independent device oracle. It compares the result with FP64 `tanh` and with actual eager `torch.tanh`.

| Form | Max abs error vs FP64 | Max rel error (normal inputs) | Max ULP | Failures of the pinned criterion vs eager |
| --- | ---: | ---: | ---: | ---: |
| `exp` | 6.97e-6 | 1 (returns +0 for `abs(x) <= 2^-21`) | 1.7e7 (same inputs) | 0 |
| `rational` | 4.03e-7 | 4.03e-7 | 6.76 | 0 |
| `rational33` | 6.56e-6 | 6.56e-6 | 110 | 0 |

In every form, the output is NaN exactly for the 16,777,214 NaN inputs, and the pinned criterion also holds against FP64 `tanh` everywhere. The `rational` form is bit-identical to eager `torch.tanh` on 96.2% of all words.
Records: exp, rational, rational33.

**exp form, source-bound part.** For every finite input, the declared contract gives `e = exp(2x)(1 + δ)` with `|δ| <= 1e-4` (plus `2^-150` absolute), or `e = +inf` only when `exp(2x) >= 2^128 G`.
- `g(e) = (e - 1)/(e + 1)` has `g'(e) = 2/(e + 1)^2`, so `|g(e) - tanh x| <= 2E·1e-4/(E(1 - 1e-4) + 1)^2 <= 0.50005e-4`, with `E = exp(2x)`.
- The three roundings of `+1`, `/` and `1-` add at most `3.6e-7`, because `q = 2/d <= 2` and `|1 - q| <= 1`.
- The source therefore stays within `0.504e-4` of `tanh(x)` for every finite input, using only the declared bound.
- CUDA documents `tanhf` within 2 ULP, so the pinned criterion `1e-4 + 1e-4|ref|` holds against PyTorch for every finite input.
- The overflow branch is exact, since `y = 1` while `tanh x = 1` to FP32 precision there.
- The declared bound alone guarantees this; no measured agreement is needed. The exhaustive scan measures the actual error, 6.97e-6, about 7 times smaller.

**rational form.** No declared primitive is involved. The bound is the measured exhaustive maximum over every input word, and the source semantics fix every bit, so it is complete for the source. The only external premises are the accuracy of the FP64 reference `tanh` and of eager `torch.tanh`.

The device oracle (native.py) computes each operation in FP64 and rounds once to FP32. This is correctly rounded for `+ - × /` of FP32 operands, because `53 >= 2·24 + 2`. The fused multiply-adds of the exponential use an exact two-sum correction at FP32 midpoints. oracle_crosscheck.py checks the device oracle bitwise against the exact rational CPU trace in [workload.py](workload.py) on edge words, a `[0, 1)` lattice and random words. That CPU trace uses `libm` `fmaf` for the FMA.

## Result

KDV starting revision `932bfc0a` (`origin/main`). No compiler, proof or shared-layer file changed.
Device: A100 80GB PCIe, physical GPU 1 (`GPU-REDACTED`), torch `2.11.0+cu128`, CUDA 12.3 ptxas.
Every native phase held `/tmp/kcert-gpu.lock`.

### Original-shape run of the registered schedules

Seed `20261024`, 40 interleaved samples per operation and scope (2 rounds of 20 after 3 warmups). The input SHA-256 is `fdae9f94…44fbaa` and the native compiler SHA-256 is `58c06642…920447`.

| Operation | Schedule | Registers | Queued device events (ms) | Device events (ms) | vs faster PyTorch, queued |
| --- | --- | ---: | ---: | ---: | ---: |
| eager `Model` | | | 7.6575 ± 0.0058 | 7.7256 | |
| warmed `torch.compile(Model)` | | | **7.6196** ± 0.0052 | 7.9304 | 1 |
| KDSL `exp` | `loop.parallelize [786432, 128]`, `loop.vectorize [4]` | 37 | 8.1285 ± 0.0382 | 8.1802 | 0.937× |
| KDSL `rational` | `loop.parallelize [786432, 128]`, `loop.vectorize [4]` | 36 | 7.9176 ± 0.0127 | 7.9555 | 0.962× |
| KDSL `rational33` | `loop.parallelize [393216, 1024]`, `loop.vectorize [4]` | 32 | 7.8188 ± 0.0319 | 7.8638 | 0.975× |

Values are medians, with the standard deviation after ±. In the plain device-event scope eager is the faster baseline (7.7256 ms), and every KDSL form still loses.
All three candidates pass every check below, before and after timing:
- 0 oracle mismatches over all 1,610,612,736 outputs;
- 0 criterion failures against eager;
- inputs, guards and tails unchanged.

Largest absolute difference from eager: `exp` 6.94e-6, `rational` 2.38e-7, `rational33` 4.41e-6.
The `exp` form's relative difference reaches 1 only where it returns `+0` for `|x| <= 2^-21`.
For the launch search, see the [diagnostics](#why-it-loses). The registered `exp` form was screened at 23 launches, from `393216 × 1024` (9.14 ms) to `786432 × 128` (8.08 ms in the screen).

Each sample is one complete operator call on the PyTorch current stream, in randomized interleaved order, with 4096-byte page-aligned guarded payloads.
- **queued device events:** recorded after a device busy-wait, so host dispatch is excluded.
- **device events:** plain events.

Every registered plan is reconstructed from the unchanged source and replayed in a fresh process. Before and after timing, the runner checks:
- all 1,610,612,736 outputs, bitwise against the independent device oracle;
- every output against the pinned criterion for actual eager PyTorch;
- every input word, regenerated from the seed;
- every guard;
- with 37 fewer active elements, the 148 trailing output bytes.

The record keeps every raw sample and validation.

### Why it loses

The operator is memory-bound for PyTorch. Warmed `torch.compile` emits one Triton kernel (`triton_poi_fused_tanh_0`) that calls libdevice `__nv_tanhf`:
- a 5-FMA odd polynomial for `|x| < 0.6`;
- otherwise `ex2.approx.ftz` + `rcp.approx.ftz` + one FMA;
- eight elements per thread, from two 16-byte loads; the PTX holds 235 static instructions for the eight elements, both branches included.

Both branches use hardware approximations and flush-to-zero, which strict KDSL may not use.
The KDSL exp form executes about 65 SASS instructions per element:
- 10 Horner FMAs and 8 squarings;
- the exp's always-computed reciprocal: LLVM speculates it into `rcp.rn.f32`, so even a sign branch around it is turned back into a select;
- guard compares and selects;
- the strict `div.rn.f32` sequence with its slow-path check.

Measured diagnostics, all recorded in diagnostics.json with the scripts. Lines marked *unverified* are hand-edited emissions built with `ManualExperiment` and used for timing only:

| Kernel | Median (ms) |
| --- | ---: |
| Copy (`y.copy_(x)`), eager, compile | 7.67, 7.66, 7.62 |
| exp form, registered, best of 23 launches (`786432 × 128`) | 8.08 |
| exp form, *unverified*, both divisions removed | 8.03 (vs 8.33 at `6912 × 256`) |
| exp form, *unverified*, exp replaced by `abs(2x)` (`+1`, `÷`, `−` kept) | 7.60 (`393216 × 1024`), 7.99 (`6144 × 256`) |
| exp form, *unverified*, software prefetch / two packets per iteration | 8.16 / 8.11 (vs 8.32 at `6144 × 256`) |
| rational form, registered (`786432 × 128`) | 7.89 |
| rational form, *unverified*, four packets per iteration | 7.76 |
| `rational33`, registered (`393216 × 1024`) | 7.78 |
| exp / rational / `rational33` arithmetic only, *unverified* (synthesized inputs, no global traffic) | 5.45 / 4.76 / 5.53 |

At `6144 × 256`, Nsight Compute at unlocked clocks (1.40 GHz) shows the exp form at:
- 80% DRAM throughput;
- 65% issue utilization;
- 66% FMA-pipe utilization;
- long-scoreboard stalls dominating.

The rational form at `786432 × 128` shows 84% DRAM throughput, 45% issue and 53% FMA pipe.
Neither form is limited by throughput alone. Arithmetic alone takes 5.45 ms for the exp form and 4.76 ms for the rational form, that is 72% and 63% of the 7.57–7.67 ms copy time.
Each element's arithmetic runs between its load and its store, and the per-thread memory parallelism of the registered vector schedule cannot hide it within the transport time.

### Correctness gates

| Gate | Evidence |
| --- | --- |
| Small complete native callers | 144 cases pass (record): `exp` and `rational`, each as source, `scalar-2x8` and `vector-2x8`; active counts 0, 1, 3, 4, 5, 17, 63 and 64; pointer residues 0, 4 and 12. The edge words cover signed zeros, subnormals, the exp's clipping and tiny thresholds, the rational clamp, infinities and NaN payloads. Every caller byte and 16-byte external guard matches the independent CPU trace, with arithmetic output NaNs compared by class. Every stage is also modeled against its original source and replays in a fresh process. |
| Oracle cross-check | The device oracle matches the exact CPU trace bitwise on 80,055 words per form (exp, rational, rational33). |
| Original shape | The checks listed above, for every plan before and after timing. |
| Repository | `ci/check_assumptions.py` (0 axioms, 666 exact numerical dependency sets), `ci/check_layers.py`, `ci/check_admitted.py` and `ci/check_extraction.py` pass, together with the regenerated protected and freeze manifests. |

Not done, because the target is not met: Compute Sanitizer and a second-seed confirmation.

### Blocker

A win needs both of the following:
1. A strict tanh that costs per element no more than the exp-free diagnostic: about five FP32 and integer operations and one strict division, which reaches 7.60 ms. The declared exp alone is 55 operations, and the cheapest accurate strict form measured, rational 3/3, still executes 18 other operations besides its division.
2. A verified schedule with more memory parallelism per thread: software pipelining of the packet load, or several packets per iteration. The unverified prototypes gain only 0.1–0.2 ms each.

The faster `torch.compile` path relies on approximate MUFU instructions and FTZ. Matching it would need a declared approximate-primitive policy with a device contract, which the strict-FP32 rules exclude.
The Swish study (#332, draft #340) found the same regime for the declared exp.

## Hardware profiles (#370)

[source_hw.mlir](source_hw.mlir) is the `exp` form with the declared hardware profiles of [#370](https://github.com/ut-infraai/kcert/issues/370) ([guide](../../../../../docs/FP32_HW_APPROX_GUIDE.md)):

```mlir
%twice = arith.mulf %x, %two : f32
%e = math.exp %twice {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
%denominator = arith.addf %e, %one : f32
%quotient = arith.divf %two, %denominator {kcert.arithmetic = "fp32-div-hw/v1"} : f32
%y = arith.subf %one, %quotient : f32
```

`workload.fixture(capacity, 'hw')` gives it at any capacity, with the unchanged [caller contract](contract.json).

**Meaning.** The source meaning is deterministic: `Y = RN(1 - RN(2 r))`, with
- `r = hw_rcp(D)` and `D = RN(E + 1)`;
- `E = hw_ex2(RN(RN(2x) * 0x3fb8aa3b))`.

`hw_ex2` and `hw_rcp` are the functions of the hardware model; the bound uses only `fp32_hardware_documented`.

**Native observation.** The observation is `hardware-arithmetic-outputs/v1`. The CPU model computes the consistency witnesses: the nearest FP32 `2^t`, and `1/D` correctly rounded.
- Inputs, inactive outputs, allocation tails and guards are compared bitwise.
- Every active output word is compared against the policy below.

`(e - 1)/(e + 1)` would avoid the subtraction, but it gives `inf/inf = NaN` once `exp(2x)` overflows. The form `1 - 2/(e + 1)` handles every input.

### Numerical policy

The hypothesis `fp32_hardware_documented` states only that `E` and `r` are permitted results. The bound below therefore holds for every permitted `E` and `r`: for the device under the device premise, and for the CPU model alike. It uses only:
- `fp32_exp_hw_permitted_declared`;
- `fp32_div_hw_permitted_core`;
- one rounding per strict operation.

Notation: `e* = exp(2x)`, `s = e*/(1 + e*)`, `q* = 2/(1 + e*) = 2(1 - s)`, so `tanh x = 1 - q*`. Also `u = 2^-24` and `rho = 2^-20 + 2^-22 |x|`, which is the declared `rho(2x)`.

1. `RN(2x)` is exact unless it overflows. Then `E` is finite with `|E - e*| <= rho e* + 2^-125`, or `E = +inf` and `e*(1 + rho) >= 2^128`.
   Hence `1 + E = (1 + e*)(1 + g)` with `|g| <= rho s + 2^-125`.
2. `D = (1 + E)(1 + d2)` with `|d2| <= u`, and `D >= 1`.
3. For `D < 2^126`, the division gives `Q = (2/D)(1 + d3) + e3`, with `|d3| <= 2^-21` and `|e3| <= 2^-149`.
   So `|Q - q*| <= q* |g| + q* (u + 2^-21) + O(2^-40) <= 2 s (1 - s) rho + 2 (1 - s)(2^-21 + u) + 2^-123`.
4. `Y = RN(1 - Q)`. For `Q` in `[1/2, 2]` the subtraction is exact (Sterbenz). Otherwise `|1 - Q| <= 1` and the rounding adds at most `u`.
5. Together: `|Y - tanh x| <= 2 s(1 - s) rho + 2(1 - s)(2^-21 + u) + u + 2^-120`.
   - `2 s(1 - s) <= 1/2`.
   - `|x| 2 s(1 - s) = |x| / (2 cosh^2 x) <= 0.224`.
   - So the right side is at most `(0.5 + 0.056 + 1.125 + 0.0625) 2^-20 < 1.75 * 2^-20`.
6. Special cases:
   - **`D >= 2^126` (`x > 43.6`):** `|Q| <= 2^-124`, so `Y` is `1` or `1 - 2^-24`, while `|1 - tanh x| < 2^-125`.
   - **`E = +inf`, `D = +inf` or `RN(2x) = +inf`:** `r = +0` and `Y = 1`.
   - **`x -> -inf`:** `E = +0`, `D = 1` and `|Y + 1| <= 2^-22`.
   - **NaN inputs:** NaN.

Every non-NaN input therefore meets the declared policy

```text
|Y - tanh x| <= 2^-19 = 1.91e-6,   tanh(+-inf) = +-1;   NaN -> NaN.
```

**Against the criterion.** The pinned criterion `|Y - ref| <= 1e-4 + 1e-4 |ref|` holds with a 52x margin on `atol` alone. CUDA documents `tanhf` within 2 ulp, so this also holds against eager PyTorch.

**Near zero.** The policy is absolute, not relative. Near `x = 0`, `Q ~ 1` and `1 - Q` cancels. The reciprocal's `2^-21` and the exponential's `rho/2` then remain as an absolute error of about `2^-20`. So for `|x| <~ 1e-6`, `Y` can be `0` or a small multiple of `2^-24` instead of `~x`. This is inside `atol` with the same 52x margin, and no small-`|x|` branch is needed.

A relative bound would need a separate odd polynomial below a threshold, as libdevice uses for `|x| < 0.6`.

For NewGELU (#335), where `1 + tanh z` matters, `2/(1 + exp(-2z))` gives a relative bound. It has the Swish/sigmoid shape.

**Policy test.** [test_tanh_hw_policy.py](../../../../../test/local/test_tanh_hw_policy.py) checks the policy with exact host arithmetic on 894 inputs (and 4 NaN payloads), at the smallest and largest permitted `ex2` and `rcp` results and at the model value. The inputs include zeros, subnormals, `1e-30`, the overflow edges near 43.6 and 44.4, `+-3e38` and both infinities. `Y` is increasing in `E` and decreasing in `r`, and every strict operation is monotone, so the extremes bound every source result.

On those inputs the largest permitted error is 0.19 of the bound (3.6e-7 at `x = -0.514`). The actual permitted sets are tighter than the declared bounds that the derivation uses.

### Registered schedule

```python
compiler.apply(compiler.propose('loop.parallelize', [4], integers=[3145728, 128]))
compiler.apply(compiler.propose('loop.vectorize', [11], integers=[4]))
```

- Both are existing registered passes, admitted unchanged on the hardware source. No compiler, proof or shared-layer file changed.
- With `3145728 x 128` threads and width 4, each thread runs one packet: the grid-stride loop runs once.
- schedule.py builds the plan `hw:vector-3145728x128`, and every plan is replayed in a fresh process.
- PTX (evidence): `v4` global loads and stores, 5 `ex2.approx.f32` and 5 `rcp.approx.f32` (four lanes and the scalar tail), and no `.ftz`, `div` or FMA.
- SASS: 168 instructions, 24 registers, and no stack, local or shared memory.

### Checks

| Gate | Evidence |
| --- | --- |
| Small complete native callers | 72 cases: source, `scalar-2x8` and `vector-2x8`; active counts 0, 1, 3, 4, 5, 17, 63 and 64; pointer residues 0, 4 and 12; 16-byte external guards. Each case passes these checks:<br>- The source model equals the independent witness trace (`workload.hardware_word`) bitwise, and every pass stage models the source exactly.<br>- Natively, 35,820 bytes are compared bitwise.<br>- 1,413 active output words, and their model words, are within the policy; 1,215 of them equal the model word. |
| Compute Sanitizer | memcheck over the same 72 native cases: 0 errors (record). |
| Exhaustive native scan | scan-hw-native.json. The registered original-capacity kernel runs on all 2^32 input words, in three launches (the last with active count 2^30).<br>- 0 policy failures; worst error 2.37e-7 (0.124 of the bound).<br>- 0 criterion failures against eager `torch.tanh` and FP64 `tanh`.<br>- NaN exactly for the 16,777,214 NaN inputs.<br>- Inactive outputs and guards unchanged.<br>- 50.0% of all words are bit-equal to eager. |
| Original shape | Before and after timing, for both plans and both seeds:<br>- all 1,610,612,736 outputs are within the policy (worst 1.79e-7, 0.094 of the bound) and meet the criterion against eager;<br>- every input word is regenerated and compared;<br>- all four 4096-byte guards are intact;<br>- with 37 fewer active elements, the 148 tail bytes keep their poison and the last active chunk meets the policy.<br>Eager and compiled PyTorch meet the criterion against FP64 `tanh` (max 1.08e-7). |
| Repository | `ci/check_assumptions.py`, `ci/check_layers.py`, `ci/check_admitted.py`, `ci/check_extraction.py`, `ci/check_protected_paths.py` and `ci/hardware_axioms.py` pass, with the regenerated manifests. |

### Matched measurements

The device is A100 GPU 1 with KDV `origin/main` `f136fb82`. Each run uses seeded on-device `torch.rand` inputs in page-aligned guarded payloads and 40 randomized interleaved samples per operation (2 rounds of 20 after 3 warmups). Each sample is one complete operator call on the PyTorch current stream.

The **queued** scope records the start event after a device busy-wait, which excludes host dispatch. The **events** scope uses plain events.

| Operation | Seed 20261024 queued median [min, max] | events | Seed 20261026 queued median [min, max] | events |
| --- | ---: | ---: | ---: | ---: |
| **KDSL `hw` `3145728x128`** | **7.5633** [7.5469, 7.5756] | 7.5776 | **7.5633** [7.5500, 7.5766] | 7.6477 |
| KDSL `hw` `6291456x64` | 7.5653 [7.5530, 7.5796] | 7.5817 | 7.5674 [7.5571, 7.5807] | 7.6508 |
| warmed `torch.compile(Model)` | 7.6221 [7.6073, 7.6288] | 7.7507 | 7.6237 [7.6073, 7.6339] | 8.1618 |
| eager `Model` | 7.6570 [7.6472, 7.6728] | 7.6790 | 7.6580 [7.6421, 7.6790] | 7.8070 |

- In both seeds, the `3145728x128` schedule is 0.78% and 0.80% faster than warmed `torch.compile`, the faster PyTorch operation.
- Its maximum sample is below the `torch.compile` minimum in both seeds.
- Input SHA-256: `fdae9f94…44fbaa` (the same input as the strict study) and `028a1ed9…ad095728`.
- A screen of four launches gave the following, against 7.623 ms for `torch.compile`:

  | Launch | Queued median (ms) |
  | --- | ---: |
  | `3145728x128` | 7.568 |
  | `6291456x64` | 7.572 |
  | `1572864x128` | 7.733 |
  | `786432x128` | 7.801 |

  As in Swish, one packet per thread is what matters.
- Records: seed 20261024, seed 20261026.

**Why it wins.** The strict study measured 7.60 ms for an exp-free diagnostic with the same transport. The hardware form costs per element about what that diagnostic does: `MUFU.EX2` and `MUFU.RCP` replace the 55-operation software exponential and the strict division. This is the same instruction class that `__nv_tanhf` uses in `torch.compile`, but without `.ftz`. Its single-packet launch keeps the arithmetic inside the transport time.


## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16
python3 extract/build_public.py
python3 extract/build_public.py --backend native
# small complete native callers: 3 stages x 2 forms x 8 active counts x 3 residues
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 bench/problems/kernelbench_tanh/native_checks.py --output OUT/native-small
# oracle cross-check and exhaustive scans
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. $TORCH_PY bench/problems/kernelbench_tanh/oracle_crosscheck.py --form exp --output OUT/crosscheck-exp.json
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. $TORCH_PY bench/problems/kernelbench_tanh/error_scan.py --form exp --output OUT/scan-exp.json
# original shape: construction, fresh replay, builds, complete validation and timing
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. $TORCH_PY bench/problems/kernelbench_tanh/experiment.py --output OUT/final \
  --label seed20261024 --seed 20261024 --plans vector-786432x128 rational:vector-786432x128 \
  rational33:vector-393216x1024 --repetitions 20 --rounds 2 --digest
```

`$TORCH_PY` is `<workspace>/alpha-evolve-sparsity/venv/bin/python` on a100-host. Plan names are `[form:]vector-GRIDxBLOCK`: `loop.parallelize [grid, block]` followed by `loop.vectorize [4]`. schedule.py derives the site paths from the source.

For the hardware source:

```sh
python3 test/local/test_tanh_hw_policy.py
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 bench/problems/kernelbench_tanh/native_checks.py --forms hw --output OUT/native-small-hw
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. compute-sanitizer --tool memcheck --target-processes all --launch-timeout 0 \
  --error-exitcode 99 python3 bench/problems/kernelbench_tanh/native_checks.py --forms hw --output OUT/sanitized-hw
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. $TORCH_PY bench/problems/kernelbench_tanh/hw_scan.py --output OUT/scan
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. $TORCH_PY bench/problems/kernelbench_tanh/experiment.py --output OUT/final-20261024 \
  --label hw-seed20261024 --seed 20261024 --plans hw:vector-3145728x128 hw:vector-6291456x64 \
  --repetitions 20 --rounds 2 --digest
python3 bench/problems/kernelbench_tanh/retain_evidence.py OUT --runs final-20261024 final-20261026 \
  --plans hw_vector-3145728x128 hw_vector-6291456x64 --native-small native-small-hw sanitized-hw --ptx
```

Repeat the experiment with `--seed 20261026` and `OUT/final-20261026` for the second seed.
