# KernelBench FP32 Softplus

This package tracks [issue #360](https://github.com/ut-infraai/kcert/issues/360), part of the tracker [#264](https://github.com/ut-infraai/kcert/issues/264). It holds KernelBench level 1 problem #29, `29_Softplus.py`: `torch.nn.functional.softplus(x)` with the defaults beta = 1 and threshold = 20.

- **Workload:** the model reads a contiguous FP32 `[4096, 393216]` tensor from `torch.rand`. The input and the output each have 1,610,612,736 elements (6 GiB).
- **Pins:** the model, the evaluator, the license and the provenance are pinned to KernelBench revision `423217d9fda91e0c2d67e4a43bf62f96f6d104f1`. The model's SHA-256 is `dadaed23e8f0194fc4840b5af4d10d397f96f2034eca0e36653078b270ce8539`.
- **Criterion:** the evaluator requires `torch.allclose(model, candidate, atol=1e-4, rtol=1e-4)`.
- **Start:** `main` at `0adc4ce5` (after #364). The [hardware-profile follow-up](#hardware-profiles-370-373) starts from `main` at `c5b5cb71` (after #375 and #404).

**Status: win (hardware profiles, small margin).** With the declared `fp32-exp-hw/v1` and `fp32-log-hw/v1` profiles and the device premise `a100-fp32-approx-instructions/v1`, the registered schedule `loop.parallelize [6291456, 64]` + `loop.vectorize 4` takes **7.577 / 7.577 ms** against 7.614 / 7.616 ms for warmed, graph-captured `torch.compile`, the faster baseline. That is 0.5% faster in both evaluator trials, and every KDSL sample is below every compile sample. `[3145728, 128]` takes 7.583 / 7.581 ms. All output words meet a declared whole-expression policy inside `atol = rtol = 1e-4`. See [Hardware profiles](#hardware-profiles-370-373). The strict-FP32 result below is unchanged.

**Strict-FP32 status (#374): target not met.** The registered schedule `loop.parallelize [1572864, 256]` followed by `loop.vectorize 4` passes public intake, fresh replay, complete original-shape checks on two evaluator trials, guarded native checks and a memcheck run. In the captured scope it takes 7.720 / 7.727 ms against 7.622 / 7.629 ms for warmed `torch.compile`, the faster baseline (0.987×). No strict-FP32 kernel tried, registered or hand-written, reaches `torch.compile`. The [blocker](#blocker) section gives the measurements: only a kernel that uses both hardware `ex2.approx` and hardware `lg2.approx` is faster, by 0.3%; that capability is proposed in [#373](https://github.com/ut-infraai/kcert/issues/373).

## Source

[softplus.mlir](softplus.mlir) is the 64-element fixture. [workload.py](workload.py) generates the same source at any static capacity, including the original one:

```mlir
%threshold = arith.constant 2.000000e+01 : f32
scf.for %i = %zero to %n step %one {
  %x = memref.load %input[%i] : memref<64xf32>
  %large = arith.cmpf ogt, %x, %threshold : f32
  %e = math.exp %x {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
  %l = math.log1p %e {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
  %y = arith.select %large, %x, %l : f32
  memref.store %y, %output[%i] : memref<64xf32>
}
```

- **Formula:** PyTorch's CUDA kernel computes `(x * beta) > threshold ? x : log1p(exp(x * beta)) / beta`. With beta = 1 the scaling and the division are exact, so the source is `x > 20 ? x : log1p(exp(x))` for every input. Its decomposition for `torch.compile` is the same `where`.
- **Exceptional values:** NaN fails `x > 20` and takes the logarithm side, which returns a NaN, as in PyTorch. `+inf` is returned unchanged. `-inf` gives `exp = +0` and `log1p(+0) = +0`. Both zeros give `log1p(1)`.
- **Branches:** the select evaluates both sides. The discarded side is always a finite value or an infinity (`exp` saturates to `+inf` at `x >= 88.72`, and `log1p(+inf) = +inf`), so no lane can fail. The lazy guarded `scf.if` of [#347](https://github.com/ut-infraai/kcert/issues/347) is therefore not required. The benchmark's inputs never take the identity side; the source still implements it for every input.
- **Comparison:** the intake converter supports only the `ogt`, `ole` and `uno` predicates. `ogt` is PyTorch's test.
- **Arithmetic:** the declared exponential of [#343](https://github.com/ut-infraai/kcert/issues/343) ([guide](../../../../../docs/FP32_APPROX_GUIDE.md)) and the declared `log1p` of [#358](https://github.com/ut-infraai/kcert/issues/358) ([guide](../../../../../docs/FP32_LOG_GUIDE.md)). Unannotated `math.exp` and `math.log1p` are refused.
- **Caller contract:** any FP32 input encoding, four-byte alignment, and an active count from zero through capacity. The output is write-only. Inactive output bytes and allocation tails stay observable.
- **Observation:** `arithmetic-nan-outputs/v1`. Finite outputs must have exact bits. Output NaNs are compared by class.

## Numerical policy

All KDSL stages are exact refinements of this source. The policy relates the source to the exact function `s(x) = ln(1 + e^x)` and to PyTorch.

1. **`x > 20` (including `+inf`):** the source returns `x`, exactly as PyTorch.
2. **Finite `-87 <= x <= 20`:** the exponential is finite with `E = e^x (1 + d1)`, `|d1| <= 2^-20`. Then `|ln(1+E) - s(x)| <= 2^-20 (e^x / (1 + e^x)) / (1 - 2^-20)`, and `u / (1 + u) <= ln(1 + u)` for `u >= 0`, so this is at most `2^-20 (1 + 2^-19) s(x)`. The logarithm adds `|L - ln(1+E)| <= 2^-20 ln(1+E)`. Together, `|y - s(x)| <= 2^-19 (1 + 2^-18) s(x)`, a relative error below `1.91e-6`.
3. **`x < -87` (including `-inf`):** the exponential returns `+0` and `log1p(+0) = +0`. Here `s(x) < e^x < 2^-125`, so `|y - s(x)| < 2^-125`.
4. **NaN:** canonical NaN, compared by class. PyTorch also returns a NaN.
5. **Criterion:** steps 1 to 3 give `|y - s(x)| <= 1.91e-6 |s(x)| + 2^-125`, far inside `atol = rtol = 1e-4`. PyTorch's own distance to `s(x)` rests on measurement, below.

[test/local/test_softplus_reference.py](../../../../../test/local/test_softplus_reference.py) checks the bound of steps 2 and 3 against a 60-digit decimal reference on 9,580 sampled inputs. The largest measured relative error there is below `2^-21`.

### Measured agreement on every FP32 input

policy_checks.py evaluates the C trace and the pinned eager and compiled models on all 4,294,967,296 FP32 encodings, in device chunks. evidence/policy retains the counts.

| Input class | Count | Criterion failures | Bit-different words (eager / compile) | Largest absolute difference | Largest relative difference |
| --- | ---: | ---: | ---: | ---: | ---: |
| `20 < x < inf` | 1,038,090,239 | 0 | 0 / 0 | 0 | 0 |
| `-20 < x <= 20`, `x != 0` | 2,202,009,599 | 0 | 196,654,297 / 196,654,297 | 9.5e-7 | 3.5e-7 |
| `x = ±0` | 2 | 0 | 0 / 0 | 0 | 0 |
| `-87 <= x <= -20` | 17,694,721 | 0 | 15,432,147 / 15,432,147 | 4.4e-16 | 4.2e-7 |
| `x < -87` (finite) | 1,020,395,519 | 0 | 2,224,564 / 44,111 | 1.6e-38 | (absolute) |
| `±inf` | 2 | 0 | 0 / 0 | 0 | 0 |
| NaN | 16,777,214 | 0 (by class) | 0 | — | — |

Every one of the 2^32 inputs meets the evaluator criterion against both models. Below `-87` PyTorch returns subnormal values where the source returns `+0`; the compiled model flushes most of them.

## Independent references

- [workload.py](workload.py) has a Python trace that uses NumPy FP32 operations and the host `fmaf`.
- oracle.c is a separate C trace for complete outputs. It uses SSE scalar arithmetic, `fmaf` and `-ffp-contract=off`. [oracle.py](oracle.py) builds it and checks it, before each use, against the Python trace and against the shared #343/#358 fixture traces in test/compiler.

## Intake and registered schedules

preflight.py records public intake at 64 elements and at the original capacity (small, full): admission, the native observation, the Rocq-derived `numerical_contract` with one `arithmetic_profiles` entry per declared site, `loop.parallelize` and `loop.vectorize 4`, fresh-process replay of each stage, and modeled callers with active counts 0, 1, 3, 4, 5, 17, 63 and 64 against the independent trace. It also records three refusals: unannotated `math.exp`, unannotated `math.log1p` and an `oge` threshold test.

Start from the source at the original capacity, `fixture(FULL)`:

```python
compiler.apply(compiler.propose('loop.parallelize', [3], integers=[1572864, 256]))
compiler.apply(compiler.propose('loop.vectorize', [10], integers=[4]))
```

- **Passes:** both are existing registered passes; no shared compiler file changed.
- **Reconstruction:** the experiment reconstructs every candidate in a fresh process before it builds it with a pinned backend recipe.
- **Native code:** the PTX has `v4` global loads and stores and a scalar fallback for misaligned or tail packets. It has only `fma.rn`, `add.rn` and `mul.rn` FP32 arithmetic, with no `.approx`, `.ftz`, `ex2` or `lg2`. The binary uses 30 registers and no stack, local or shared memory. The SASS has 336 instructions, 85 of them `FFMA`.

### Launch and recipe sweep

Captured medians in milliseconds, each from 16 or 20 interleaved samples, from three separate resident runs (sweep 1, sweep 2, sweep 3). Every candidate passed the complete original-shape output check first.

| Schedule | ms |
| --- | ---: |
| **`1572864x256`** | **7.744 / 7.743 / 7.810** |
| `786432x256` (two packets per thread, grid-stride) | 7.827 |
| `786432x128` (the #364 throughput schedule) | 7.857 |
| `393216x256` | 7.871 |
| `2097152x192` | 7.891 |
| `786432x512` | 7.901 |
| `6291456x64` | 7.963 |
| `3145728x128` | 7.978 |
| `1048576x384` | 7.998 |
| `6912x256`, `3456x256`, `1728x256` (persistent grid-stride) | 8.119, 8.243, 8.373 |
| `393216x1024` (the ELU/SELU schedule) | 8.937 |
| scalar `6291456x256` (no `loop.vectorize`) | 12.505 |
| `1572864x256` with the `opt2`, `opt1`, `range`, `range32` recipes | 7.805, 7.820, 7.913, 7.907 (baseline 7.810 in the same run) |

The ELU/SELU schedule wins there only because its lazy exponential skips the arithmetic on every benchmark input; Softplus evaluates both declared graphs on every element.

## Complete original-shape checks

Each trial uses one correctness trial of the pinned evaluator. The input is generated on the host with `torch.rand` and copied to the device. No tensor is written to disk.

| Trial | Seed | Input SHA-256 | Inputs above 20 |
| --- | ---: | --- | ---: |
| 0 | 734796314 | `277685533332404cf21c215b2ee72fd8dba3b2e4df69dfb921719f1afa619943` | 0 |
| 1 | 576165995 | `b257f4e529c554a3d2fb601f8223d73970456181d54956a2d95a053e042aad7d` | 0 |

For both trials and each of the three registered candidates (`1572864x256`, `786432x128`, `393216x1024`):

- every KDSL output word equals the C trace for all 1,610,612,736 outputs, and again for an active count of 1,610,612,735;
- the input bytes, the inactive output bytes and both 4096-byte allocation tails stay unchanged;
- the eager and compiled models pass the evaluator `allclose` against the source trace (largest absolute difference 2.4e-7), before and after graph capture;
- captured outputs are poisoned before an independent replay and checked again.

### Guarded native checks and memcheck

guarded_checks.py builds the source, parallel and vector stages of the 64-element source, replays each in a fresh process and runs the production native wrapper. It then launches each stage on 32 callers: active counts 0, 1, 3, 4, 5, 17, 63 and 64, each with four pointer residues modulo 16 (so the vector stage takes its four-byte-aligned fallback), with 64-byte external guards. All 96 launches give exact non-NaN bits and NaN classes and leave the guards unchanged (evidence). The witness has zeros, threshold neighbours, the exponential's limits, subnormals, infinities, NaNs and moderate values in every vector group. The same 96 launches under `compute-sanitizer --tool memcheck` report 0 errors (log); that correctness-only run used `--allow-shared` because another process held a context on the device.

## Matched measurements

Median CUDA-event times in milliseconds. Each operation has 32 randomized, interleaved samples. A captured row times one replay of a CUDA graph that contains the complete operation; an uncaptured row times one call and can include host enqueue gaps. Builds, transfers, checks and compilation are excluded. `unverified-hand` rows are hand-written kernels, not compiler output: diagnostics only.

| Operation | Trial 0 captured | Trial 1 captured | Trial 0 uncaptured | Trial 1 uncaptured |
| --- | ---: | ---: | ---: | ---: |
| **KDSL `1572864x256`** | **7.720** | **7.727** | 7.703 | 7.733 |
| KDSL `786432x128` | 7.844 | 7.853 | 7.850 | 7.854 |
| KDSL `393216x1024` | 8.724 | 8.796 | 8.806 | 8.802 |
| Eager `Model` | 7.685 | 7.706 | 7.712 | 7.784 |
| **`torch.compile(Model)`** | **7.622** | **7.629** | 7.722 | 7.874 |
| unverified hand: strict graphs, two `float4` per thread | 7.670 | 7.671 | 7.673 | 7.674 |
| unverified hand: `ex2.approx` exp, strict log1p, two `float4` | 7.692 | 7.692 | 7.693 | 7.697 |
| unverified hand: `ex2.approx` and `lg2.approx`, one `float4` | 7.600 | 7.597 | 7.597 | 7.602 |
| Device copy of the same bytes (reference) | 8.633 | 8.701 | 7.641 | 7.668 |

- In the captured scope, `torch.compile` is the faster baseline and the registered candidate is 0.987× its speed in both trials. The sample ranges touch only at the extremes: KDSL 7.651–7.780 and 7.651–8.012 ms, compile 7.608–7.655 and 7.610–7.645 ms.
- In the uncaptured scope the registered candidate is ahead of eager in both trials (7.703 against 7.712 and 7.733 against 7.784 ms), but not in every run (diagnostic run: KDSL 7.739, eager 7.740, compile 7.734). That scope includes PyTorch's host dispatch between the start event and the kernel: `torch.compile` takes 7.874 ms there and 7.629 ms captured. It is therefore not counted as a win.
- `Tensor.copy_` inside a CUDA graph is slower than outside it; the copy row is only a bandwidth reference.

## Blocker

The kernel is limited by the cost of the two strict software graphs, not by transport or by the special-value guards.

- **Transport:** the best layout for the proved arithmetic, two `float4` packets per thread with both loads issued first (as Triton's launch), takes 7.670 ms in the matched captured scope, still 0.6% slower than `torch.compile`. The registered passes cannot express this layout (`loop.vectorize` admits only width four, and the #332 study found the mapped packet loop refuses `loop.unroll_hint`). A two-packet transport pass would therefore not close the gap, so no capability issue was opened for it.
- **Guards:** two unverified edits of the registered emission remove the three log1p guards that are dead after the exponential, or every guard of both graphs. They take 7.92 and 7.91 ms in the same run as the registered 7.72 ms (evidence). In the hand diagnostic the same pruning changes the two-packet kernel from 7.664 to 7.681 ms (output). Guard pruning is therefore not a capability worth requesting.
- **Hardware exponential:** replacing only the exponential by `ex2.approx.ftz`, which is the scope of [#370](https://github.com/ut-infraai/kcert/issues/370), takes 7.692 ms. It does not help, because the logarithm dominates.
- **Hardware exponential and logarithm:** `ex2.approx.ftz` with `log1p(e) = lg2.approx.ftz(1 + e) * ln 2` takes 7.600 ms against compile's 7.622 ms (7.597 against 7.629 in trial 1), at the speed of a copy. This is the only kernel tried that beats `torch.compile`, by 0.3%. It needs a declared hardware logarithm with a device premise, which [#370](https://github.com/ut-infraai/kcert/issues/370) does not cover. [#373](https://github.com/ut-infraai/kcert/issues/373) proposes it and needs a user decision.

`torch.compile` itself uses `ex2.approx.ftz` for the exponential and libdevice's `log1pf` (a degree-8 polynomial with `.ftz` FMAs and branches for its special values), with two `float4` packets per 128-thread block.

## Hardware profiles (#370, #373)

[softplus_hw.mlir](softplus_hw.mlir) uses the declared hardware exponential of [#370](https://github.com/ut-infraai/kcert/issues/370) and the declared hardware logarithm of [#373](https://github.com/ut-infraai/kcert/issues/373) ([guide](../../../../../docs/FP32_HW_APPROX_GUIDE.md)). `workload.fixture(capacity, 'hw')` gives it at any capacity:

```mlir
%large = arith.cmpf ogt, %x, %threshold : f32                       // 20
%e = math.exp %x {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
%d = arith.addf %unit, %e : f32
%l = math.log %d {kcert.arithmetic = "fp32-log-hw/v1"} : f32
%q1 = arith.mulf %e, %third : f32                                   // c3 = RN(1/3)
%q2 = arith.addf %q1, %minus_half : f32
%q3 = arith.mulf %e, %q2 : f32
%q4 = arith.addf %unit, %q3 : f32
%s = arith.mulf %e, %q4 : f32                                       // E (1 + E (-1/2 + E c3))
%moderate = arith.cmpf ogt, %e, %limit : f32                        // 2^-5
%z = arith.select %moderate, %l, %s : f32
%y = arith.select %large, %x, %z : f32
```

- **No hardware log1p:** `log_hw(1 + E)` has an absolute, not relative, error near `E = 0`, and `1 + E` rounds to 1 for `E < 2^-24`. The source therefore branches on the computed exponential: if `E > 2^-5`, it uses the hardware logarithm of `RN(1 + E)`; otherwise it uses the strict cubic `E - E^2/2 + c3 E^3`. That cubic costs five strict operations. The proved `fp32-log1p-approx/v1` on the small side would be evaluated on every element under the select, which is the cost the strict source already pays.
- **Admissible form:** the guarded software-unary form refuses hardware operations, so the branch is an `arith.select`, as in the Swish source. Both sides are always non-trapping: for `x > 20` the discarded `E` may be `+inf`, which gives `+inf` on both sides. `ogt` is the only admitted ordered "greater" predicate.
- **Special values:** NaN fails both comparisons and returns a NaN from the cubic. `+inf` returns `+inf`. `-inf` gives `E = +0` and the cubic returns `+0`.
- **Emission:** the hardware sites print as `mul.rn.f32` by `0x3fb8aa3b` then `ex2.approx.f32`, and `lg2.approx.f32` then `mul.rn.f32` by `0x3f317218`. The native observation is `hardware-arithmetic-outputs/v1` with model `consistency-witnesses/v1`.
- **Intake (small, full):** `preflight.py --profile hw` admits the source at 64 elements and at the original capacity, applies `loop.parallelize` and `loop.vectorize 4` at `[7]` and `[14]`, replays each stage in a fresh process, and checks the modeled callers bitwise against an independent witness model (`workload.hardware_reference_word`, built on the exact references of `test/compiler/fp32_hw_approx_fixtures.py`). It refuses unannotated `math.exp`, unannotated `math.log`, `math.log1p` with the hardware profile, `fp32-log-hw/v2` and `oge`.

### Numerical policy

Every finite `x` satisfies

```text
|Y - y*| <= 2^-15 y* + 2^-120,      y* = ln(1 + e^x),
```

for every permitted hardware result, so for the device under the device premise and for the CPU model alike. NaN gives a NaN, `+inf` gives `+inf` and `-inf` gives `+0`. Since `2^-15 = 3.05e-5`, this is inside `1e-4 + 1e-4 |y*|` with a factor of 3.3 on the relative term.

The proof uses `u = 2^-24`, `t = e^x` and `rho(x) = 2^-20 + 2^-23 |x|`.

1. **`x > 20`:** `Y = x`, and `y* - x = ln(1 + e^-x) < 2.1e-9 < 2^-15 x`.
2. **Exponential:** `x = ±0` gives `E = 1` exactly. For other finite `x`, `fp32_exp_hw_permitted_declared` gives `E >= 0` and `|E - t| <= rho(x) t + 2^-125`, with `E` finite for `x <= 20`. So `|ln(1+E) - y*| <= (rho(x) t + 2^-125)/(1 + t) (1 + 2^-16)`. Since `t/(1+t) <= ln(1+t)`, this is at most `rho(x) y* (1 + 2^-16) + 2^-124.9`.
3. **Logarithm side (`E > 2^-5`, so `t > 2^-5 (1 - 2^-16)` and `y* > 0.03077`):** `D = RN(1 + E) = (1 + E)(1 + d)` with `|d| <= u`, and `1 <= D < 2^29`. `fp32_log_hw_permitted_declared` with binade `k <= log2 D` gives `|L - ln D| <= 2^-23 + 3 * 2^-24 k + 2^-23 ln D + 2^-150`. With `|ln D - ln(1+E)| <= 1.0001 u` and `k <= ln D / ln 2`, the error is at most `1.5 * 2^-23 + 6.33 * 2^-24 (y* + 4e-6) + rho(x) y* (1 + 2^-16) + 2^-124`. Relative to `y*`, this is below `5.81e-6 + 3.8e-7 + 3.34e-6 < 9.6e-6`, using `rho <= 3.34e-6` for `|x| <= 20`.
4. **Cubic side (`0 <= E <= 2^-5`):** five roundings give `S = p(E)(1 + e1) + e2`, with `|e1| <= 2.1 u` and `|e2| <= 2^-147` from subnormal products. Here `p(E) = E - E^2/2 + c3 E^3` and `|c3 - 1/3| <= 2^-26`. The alternating series gives `|p(E) - ln(1+E)| <= E^4/4 + 2^-26 E^3 <= 7.8e-6 ln(1+E)`. With step 2, the error is below `(7.8e-6 + 1.3e-7 + rho(x)) y* + 2^-124`. For `x >= -104`, `rho(x) <= 1.34e-5`, so the relative term is below `2.15e-5`. Below `-104`, `rho(x) t <= 2^-23 |x| e^x < 2^-140`, which falls under the absolute term.
5. **Selects:** both are exact. The policy holds on each side regardless of which side the computed `E` selects, so a hardware `E` near the limit `2^-5` may take either branch.

[test/local/test_softplus_hw_policy.py](../../../../../test/local/test_softplus_hw_policy.py) checks the policy with exact host arithmetic (80-digit decimals) on 3,445 inputs. These include both zeros, subnormals, the threshold neighbours, the 81 words around the branch limit, 1,000 random encodings, the benchmark's `[0, 1)` range and `[-110, 20]`. For each input it enumerates **every** permitted `ex2.approx.f32` word `E`, evaluates the side that `E` selects, and on the logarithm side takes both extreme permitted `lg2.approx.f32` words. The product by ln 2 is monotone in that word, so the two extremes bound every logarithm result. The largest error is 0.260 of the policy bound. The witness model's error is at most 0.251 of the bound on 2,000 further words.

### Registered schedule

```python
source, contract, witness = fixture(FULL, 'hw')
compiler.apply(compiler.propose('loop.parallelize', [7], integers=[6291456, 64]))
compiler.apply(compiler.propose('loop.vectorize', [14], integers=[4]))
```

- **Passes:** both are existing registered passes. Their proofs are generic in the hardware model and apply unchanged. No shared compiler file changed.
- **Launch:** with `6291456 x 64` (or `3145728 x 128`) threads and width 4, each thread runs exactly one packet.
- **Native code:** the PTX has `v4` global loads and stores. It has 5 `ex2.approx.f32` and 5 `lg2.approx.f32` (four lanes plus the scalar tail), 25 `mul.rn`, 15 `add.rn`, no FMA, no `.ftz` and no other `.approx`. The SASS has 184 instructions (336 for the strict source), with 30 registers and no stack, local or shared memory.

### Checks

- **Guarded native checks** (evidence): `guarded_checks.py --profile hw` runs 96 launches. These are the source, parallel and vector stages, each on 32 callers: active counts 0 to 64, four pointer residues modulo 16 and 64-byte external guards.
  - The witness interleaves 12 words around the branch limit (`0xC05DCE9E` ± up to 24) with the edge words of the strict witness, so every vector group mixes branches.
  - The model equals the independent witness model bitwise.
  - Per stage, 15,920 bytes are compared bitwise. 628 active output words and their model words are checked against the policy on their own input word; 424 of those device words equal the model word.
  - The same run under `compute-sanitizer --tool memcheck` reports 0 errors (log).
- **Complete original-shape checks:** both evaluator trials use the inputs of the [table above](#complete-original-shape-checks), with all 1,610,612,736 outputs and an active count of 1,610,612,735, before and after graph capture. For each hardware candidate:
  - every output word meets the policy in binary64, with a worst case of 0.011 of the bound (absolute error 2.5e-7, relative 3.3e-7 against `y*`);
  - `allclose(eager model, KDSL, atol=rtol=1e-4)` holds;
  - the input bytes, the inactive output bytes and both 4096-byte tails stay unchanged.

### Matched measurements

These are median CUDA-event times in milliseconds on GPU 1, with 32 randomized, interleaved samples per operation, from `optimizations/experiment.py` (trial 0, trial 1). The strict registered candidate runs in the same session.

| Operation | Trial 0 captured (range) | Trial 1 captured (range) | Trial 0 uncaptured | Trial 1 uncaptured |
| --- | ---: | ---: | ---: | ---: |
| **KDSL hardware `6291456x64`** | **7.577** (7.570–7.584) | **7.577** (7.571–7.598) | 7.581 | 7.580 |
| KDSL hardware `3145728x128` | 7.583 (7.579–7.588) | 7.581 (7.576–7.617) | 7.588 | 7.585 |
| KDSL hardware `393216x1024` | 7.615 (7.609–7.631) | 7.615 (7.606–7.639) | 7.621 | 7.617 |
| KDSL strict `1572864x256` | 7.636 | 7.630 | 7.635 | 7.635 |
| Eager `Model` | 7.643 | 7.648 | 7.695 | 7.686 |
| **`torch.compile(Model)`** | **7.614** (7.605–7.624) | **7.616** (7.607–7.645) | 7.776 | 7.773 |
| Device copy of the same bytes (reference) | 8.452 | 8.444 | 7.680 | 7.681 |

- **Win:** `6291456x64` is 0.49% and 0.51% faster than warmed, captured `torch.compile` in the two trials. Its slowest sample, 7.584 or 7.598 ms, is below compile's fastest, 7.605 or 7.607 ms. `3145728x128` is 0.42% and 0.46% faster.
- **Earlier probe:** a separate run on trial 0 (probe) gave 7.579 and 7.583 ms against compile's 7.619 ms.
- **Margin:** this is a narrow margin. The kernel runs at copy speed: it is faster than the uncaptured `Tensor.copy_` of the same bytes (7.68 ms). It is also faster than the unverified `ex2.approx.ftz` + `lg2.approx.ftz` hand kernel of the [blocker](#blocker) section (7.600 ms).
- **Strict source:** in this session the strict source ran at 7.630–7.636 ms, faster than the 7.720 ms of the #374 runs, but still behind compile.

## Reproduction

```sh
. <toolchain>/hosts/a100-host/activate
python3 extract/build_public.py --backend native
export CUDA_VISIBLE_DEVICES=1 PY=/path/to/torch/venv/bin/python
python3 bench/problems/kernelbench_softplus/preflight.py --output OUT/intake-small
python3 bench/problems/kernelbench_softplus/preflight.py --full --output OUT/intake-full
$PY bench/problems/kernelbench_softplus/policy_checks.py --output OUT/policy
$PY bench/problems/kernelbench_softplus/guarded_checks.py --output OUT/native-guarded
nvcc -O3 -arch=sm_80 -std=c++17 -cubin -o OUT/hand.cubin bench/problems/kernelbench_softplus/optimizations/unverified_hand_kernels.cu
$PY bench/problems/kernelbench_softplus/optimizations/experiment.py --output OUT/trial0 --trial 0 --tails \
  --candidate vector:1572864x256 --candidate vector:393216x1024 --candidate vector:786432x128 \
  --hand-cubin OUT/hand.cubin --hand strict-two=hand_strict_two@786432x256 \
  --hand hwexp-two=hand_hwexp_two@786432x256:tolerance --hand hwboth-one=hand_hwboth_one@1572864x256:tolerance \
  --repetitions 16 --rounds 2
python3 bench/problems/kernelbench_softplus/retain_evidence.py OUT/trial0=trial0
```

The runners take the GPU-1 timing lock themselves. Trial 1 uses `--trial 1 --seed 20261026`.

For the hardware profiles (both trials used the default measurement seed):

```sh
python3 -m unittest discover -s test/local -p test_softplus_hw_policy.py
python3 bench/problems/kernelbench_softplus/preflight.py --profile hw --output OUT/hw-intake-small
python3 bench/problems/kernelbench_softplus/preflight.py --profile hw --full --output OUT/hw-intake-full
python3 bench/problems/kernelbench_softplus/guarded_checks.py --profile hw --output OUT/hw-native-guarded
compute-sanitizer --tool memcheck python3 bench/problems/kernelbench_softplus/guarded_checks.py --profile hw --output OUT/hw-native-sanitizer
$PY bench/problems/kernelbench_softplus/optimizations/experiment.py --output OUT/hw-trial0 --trial 0 --tails \
  --candidate hw-vector:3145728x128 --candidate hw-vector:6291456x64 --candidate hw-vector:393216x1024 \
  --candidate vector:1572864x256 --repetitions 16 --rounds 2
```
