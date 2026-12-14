# KernelBench FP32 KL-divergence loss

This study tracks [issue #395](https://github.com/ut-infraai/kcert/issues/395), part of [tracker #264](https://github.com/ut-infraai/kcert/issues/264).
The pinned upstream model computes `torch.nn.functional.kl_div(torch.log(predictions), targets, reduction='batchmean')`.
Both inputs are FP32 `[16384, 16384]` (1 GiB each), row-wise softmax outputs: `predictions = (rand * scale).softmax(-1)` with one scalar `scale = rand(())`, and `targets = rand.softmax(-1)`. The output is one FP32 scalar.
[problem.json](problem.json) records the source, evaluator and MIT-license identities. The source SHA-256 `ff13e10c…cd5` matches the issue.
The pinned evaluator compares outputs with `torch.allclose(atol=1e-4, rtol=1e-4)`.

PyTorch evaluates `sum(xlogy(t, t) - t * log(p)) / 16384`, where `xlogy(x, y) = isnan(y) ? NaN : (x == 0 ? 0 : x * log(y))`. The division by `batch_size = 16384` happens after the full sum.

## Status

There are two sources:

- **Hardware log (#373): a narrow win, 1.009× and 1.011×.** The [hardware source](#hardware-log-source-373) declares `fp32-log-hw/v1`. At the original shape it beats warmed `torch.compile` in both trials, in queued device events: 1.2524 vs 1.2636 ms and 1.2513 vs 1.2646 ms. Every round median of both trials, and four earlier operator screens of the same schedule (1.011–1.012×), are faster than compile. The margin is about 1%, so this is a narrow win.
- **Software log, `fp32-log-approx/v1`: parity (within 3.5%), not a win.** The parity source (#400) runs at **0.966×** the speed of compile: 1.3076 vs 1.2626 ms and 1.3097 vs 1.2657 ms. Its records below are unchanged.

Eager PyTorch takes 7.00 ms. For the parity source, the ceiling is arithmetic, not the schedule:

- The two declared logarithms per element take **0.880 ms** with no DRAM traffic, 74% of the **1.191 ms** memory time of the same fold.
- Arithmetic and memory overlap only partly, so stage 1 lands at about 1.29 ms.

The hardware log cuts the arithmetic to 0.454 ms. Stage 1 then runs 1.9% above the memory time of the same tree and block (1.239 vs 1.216 ms).

No compiler, proof or shared-layer file changed.

## Throughput: arithmetic-only vs memory time

Stage-1 screens use registered schedules only (screen.py, record). Each value is the median of 20–30 queued launches on one device-generated softmax pair; the unit is ms.

- **xlogy** is the source below.
- **ratio** is the diagnostic one-log form `t * log(t / p)`.
- **loads** folds `t - p` with no log, so it is the memory time of the same fold.
- **Resident** variants read one cache-resident input row, shifted by one packet per row. They keep the loads, the arithmetic and the fold, but there is no DRAM traffic, so they measure arithmetic-only time.

| Tree (groups × rows, 4 lanes) | Plan | xlogy | ratio | loads | xlogy resident | ratio resident | loads resident |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 64 × 256 | u8 | 1.313 | 1.300 | 1.203 | 0.956 | 0.782 | 0.148 |
| 64 × 256 | u4 / u16 / u32 | 1.314 / 1.349 / 1.404 | | 1.201 (u16) | | | |
| 128 × 128 | u4 / u8 / u16 | 1.302 / 1.300 / 1.318 | | 1.211 | | | |
| **256 × 64** | **u4** (b128 / b256 / b512) | **1.287 / 1.292 / 1.292** | 1.284 | 1.191 | **0.880** | 0.742 | 0.127 |
| 256 × 64 | u2 / u8 / u16 | 1.295 / 1.290 / 1.304 | | | | | |
| 512 × 32 | u4 | 1.298 | | 1.195 | | | |
| 1024 × 16 | u4 | 1.320 | | 1.213 | | | |
| 64 × 256, 8 lanes | u4 / u8 | 1.328 / 1.371 | | 1.217 | | | |

**Per-element cost.** The stage-1 SASS has about 57 instructions per element: 18 `FFMA` (nine per log), 10 `FSEL`, 6.5 `ISETP`, 6 `FMUL`, 6 `FADD`, and the integer exponent split (`IADD3`, `LOP3`, `LEA`). With 2^28 elements, the FP32 pipe alone needs about 0.8 ms at 1.41 GHz, which matches the resident measurement.

**One log instead of two.** The `log(t / p)` form saves only 0.14 ms of arithmetic. The strict `div.rn.f32` brings back its own sequence and a slow-path call. Streamed, it gains 0.6–1%. That is not enough to leave PyTorch's formula, which also differs from `t * log(t / p)` for infinite `t` and when `t / p` overflows or underflows. The source keeps PyTorch's two-log formula.

**For [#373](https://github.com/ut-infraai/kcert/issues/373).** A hardware `lg2.approx` logarithm (a few instructions instead of about 25) would cut the arithmetic to an estimated 0.2–0.3 ms. That is well under the memory time, and would leave this kernel memory-bound like `torch.compile`.

## The MSE/Huber tree with a KL leaf

The package reuses the fixed FP32 tree of the [hinge-loss](../hinge_loss/README.md) (#268), [MSE](../mse_loss/README.md) (#289) and [Huber](../huber_loss/README.md) (#290) studies. The [workload generator](workload.py) produces every stage at any tree shape.

| Stage | Source | Original capacity | Computation |
| --- | --- | --- | --- |
| `partials` | [KL partials](stages/partials/source.mlir) | 256 row groups × 4096 packets | Zero-initialized fold of 256 KL terms: 64 rows, then four adjacent columns per row |
| `sum1` | #237 [sum source](../sum_reduction/workload.py) | `[256, 4096]` | Increasing-row fold of 256 partials per column |
| `sum2` | #237 sum source | `[64, 64]` | Increasing-row fold of 64 sums per column |
| `mean` | hinge-loss mean source, divisor 16384 | 64 | Increasing fold of 64 sums, then one FP32 division by the batch size |

### The element term

```
lp   = math.log p {fp32-log-approx/v1}
lt   = math.log t {fp32-log-approx/v1}
a    = t * lt
x    = (t <= +0) ? ((+0 <= t) ? +0 : a) : a      xlogy(t, t)
term = x - t * lp
```

- **`x` is `xlogy(t, t)`.** Intake admits only the `ogt`, `ole` and `uno` predicates, so `t == 0` is spelled as the two `ole` comparisons. Both hold exactly for `t = ±0`, giving `+0` as in `xlogy`.
- **NaN.** A NaN `t` makes `a` NaN and fails both comparisons, so `x` is NaN, which matches `xlogy`'s `isnan(y)` case.
- **Special values.** The declared log returns `-inf` for `±0`, `+inf` for `+inf`, and NaN for NaN and negative inputs. These are the same classes as libm `logf`, so every special case of the formula gets PyTorch's class:
  - `t > 0, p = 0` gives `+inf`;
  - `t = p = 0` gives `0 - 0·(-inf) = NaN`;
  - negative inputs and infinities propagate as in PyTorch.

  The small families check each case.
- **Rounding.** Every multiplication, subtraction and addition is one nearest-even FP32 operation in PyTorch's order. There is no FMA contraction outside the declared log graph and no fast-math flag.
- **Loads.** The stage-1 contract requires 16-byte aligned inputs. LLVM combines each packet's four loads per input into one `LDG.E.128`.

The only difference from PyTorch's element values is the logarithm itself: `fp32-log-approx/v1` instead of libm `logf`. On the trial-0 input, the largest elementwise difference from `kl_div(log(p), t, reduction='none')` is 2.3e-10.

## Numerical policy

All KDSL stages are exact refinements of their sources. The bound below relates the source to the exact `Y = Σ (t ln t - t ln p) / B` (with `0 ln 0 = 0`, `B = 16384`). It is a written derivation from the proved `fp32_log_approx_finite_accuracy` (relative `2^-21` for finite `x > 0`), with one rounding `u = 2^-24` per strict operation. The premise is finite inputs whose products and sums neither overflow nor underflow to subnormal.

1. **Leaf.** Each product `t · log(·)` has relative error at most `ρ = (1 + 2^-21)(1 + u) - 1`, and `x = +0` is exact when `t = 0`. The subtraction adds one rounding. Per element, `|term^ - (t ln t - t ln p)| <= ρ(1 + u)(|t ln t| + |t ln p|) + u |t ln t - t ln p|`.
2. **Tree.** Every leaf-to-root path has `n = 255 + 255 + 63 + 63 = 636` rounded additions: 255 in stage 1, then 255, 63 and 63 in the later stages. Terms have either sign, so the sum differs from the exact sum of the rounded terms by at most `γ_n Σ |term^|`, where `γ_n = nu/(1 - nu) = 3.79e-5`. The division by `2^14` is exact.

With `E = Σ|t ln t|/B`, `C = Σ|t ln p|/B` and `T = Σ|t ln t - t ln p|/B` ([workload.bound](workload.py)):

`|Y_kdsl - Y| <= (1 + u) (L + γ_n (T + L)),   L = ρ(1 + u)(E + C) + u T`

The norms are source-computable. For softmax rows, `E <= ln 16384 = 9.70` (entropy), and `C` is the cross-entropy. On the evaluator's inputs, `E = 9.66`, `C = 9.72` and `T = 0.285`, so the bound is **2.12e-5**: 20% of the criterion `1e-4 + 1e-4 · |Y|` at `Y = 0.058`. The rest of the criterion is the budget for PyTorch's own error, an external premise that the measured agreement below supports.

The same derivation without the tree term explains why the two-log formula is affordable: the cancelling `t ln t` and `t ln p` contribute `ρ(E + C) ≈ 1.04e-5`.

bound_check.py checks the bound against FP64 KL divergence (`math.fsum`, libm `log`) on 144 finite cases (record). The cases cover three trees, including the original 64 rows and 4 lanes, and six distributions: upstream, peaked, nearly equal, values spread over `2^±60`, near one, and half-zero targets. The worst case uses 0.073 of the bound. The original-shape runner checks the bound against an FP64 evaluation on the device and fails if it is exceeded.

## Result

Status: **parity (within 3.5%)**. The faster baseline is warmed `torch.compile`, and the measured ratio is 0.966×.

- KDV revision: `origin/main` at `7a27ea79`. KernelBench revision `423217d9`, level 1 problem 98.
- Device: A100 80GB PCIe, physical GPU 1 (`GPU-REDACTED`), driver 580.178.04, torch `2.11.0+cu128`. No other compute process used GPU 1 during the measured runs.
- Strict backend: CUDA 12.3 ptxas, strict FP32 with no flush-to-zero or fast math.

### Selected registered schedule

Each stage applies three existing registered passes: `index.narrow_readonly [32]` at the row fold, `loop.unroll_hint`, and `loop.map_output_folds_tiled` with `static_launch`. A fresh process reconstructs each history from the original source and replays the exact emission.

| Stage | Unroll | Tiled mapping `[groups, block, tiles]` | Launch | Registers |
| --- | ---: | --- | --- | ---: |
| `partials` | 4 | `[256, 128, 32]` | 8192 × 128 | 37 |
| `sum1` | 16 | `[1, 256, 16]` | 16 × 256 | 32 |
| `sum2` | 16 | `[1, 64, 1]` | 1 × 64 | 32 |
| `mean` | 16 | `[1, 32, 1]` | 1 × 32 | 36 |

No stage uses spills, local memory or shared memory. evidence/selected keeps the stage sources, emissions, replay, construction and build records, and SASS.

### Original-shape timing

Each run has 80 interleaved samples per operation and scope: 2 rounds of 40, with 5 warmups per round. Each sample brackets one complete operator: the four KDSL launches, or one actual Model call including its output allocation. Values are medians in ms, with minimum–maximum ranges in parentheses.

| Run | Scope | KDSL `u4-b128` | Eager | `torch.compile` | KDSL speed relative to the faster |
| --- | --- | ---: | ---: | ---: | ---: |
| trial 0 | queued device events | 1.3076 (1.3015–1.3322) | 7.0042 | **1.2626** (1.2513–1.2759) | **0.966×** |
| trial 0 | device events | 1.3363 | 7.0077 | 1.3609 | 1.018× |
| trial 0 | synchronized host | 1.3421 | 7.0157 | 1.3700 | 1.021× |
| trial 1, independent | queued device events | 1.3097 (1.3036–1.3230) | 7.0042 | **1.2657** (1.2534–1.2739) | **0.966×** |
| trial 1, independent | device events | 1.3368 | 7.0072 | 1.3706 | 1.025× |
| trial 1, independent | synchronized host | 1.3425 | 7.0168 | 1.3740 | 1.023× |

- **Conservative scope.** The queued scope records its events after a device busy-wait, so host dispatch is excluded. It is the conservative comparison and the one that decides the status.
- **Non-queued scopes.** In the non-queued device-event and host scopes, `torch.compile`'s dispatch makes it slower than KDSL. That is not claimed as a win.
- **Plan `u4`** (128 → 256 threads in stage 1) measured 1.3107 and 1.3097 ms queued.
- **Records.** Trial 0 and trial 1 keep every raw sample, the device conditions, the validations and the plan records. Trial 1 is an independent run: separate output directory, fresh construction, fresh replay, new builds, and the second evaluator input.

### Correctness gates

| Gate | Evidence |
| --- | --- |
| Original-shape outputs | Both trials compare every stage output with the strict device oracle, bitwise: 1,048,576 partials, 4096 and 64 sums, and the scalar. The oracle computes the declared log graph with an exact FMA (FP64 TwoSum). It matches the CPU NumPy trace bitwise on complete row groups 0, 128 and 255 and at every later stage. The check runs again after timing. The scalar meets the pinned `allclose(atol=rtol=1e-4)` against the actual eager Model in both argument orders. |
| Scalars | Trial 0: KDSL `0.058236953`, eager and compile `0.058236957`, FP64 `0.0582369554`. Trial 1: KDSL `0.054310553`, eager and compile `0.054310560`, FP64 `0.0543105620`. The KDSL error against FP64 is 2.5e-9 and 9.2e-9, against the source bound of 2.12e-5 and 2.09e-5. The difference from eager is 3.7e-9 and 7.5e-9. |
| Inputs, guards and inactive bytes | All 2 GiB of input bytes are compared with the host copy after each validated launch and after timing. Every 4096-byte guard is unchanged. With 23 and 0 active stage-1 row groups, and with zero-activity later stages, every inactive output byte keeps its poison pattern. |
| Evaluator input | The pinned evaluator protocol: `torch.manual_seed(42)`, trial seeds 734796314 and 576165995, `get_inputs()` on the host. The inputs are never written to disk. |
| Small complete callers | Modeled (record) and native (record), on trees `2×4×8` and `2×3×12` (the second gives one thread two packets and has a three-row fold). There are 224 stage observations and 32 chained scalars over 16 families, every stage-1 active row-group count and zero-activity later stages. The families are: upstream softmax, equal inputs, zero targets, signed-zero targets, zero predictions, both zero, subnormal inputs, underflowing products, ones, varying magnitudes, near one, negative values, infinities, NaN predictions, NaN targets and overflow. In each caller the candidate equals the original source, and the source equals the NumPy trace, over every byte. Native runs use 4096-byte external guards. NaN outputs are compared by class only in active arithmetic slots. |
| Memory safety | Compute Sanitizer memcheck reports 0 errors on 28 instrumented native stage callers: the uniform and NaN families on both small trees (record). |
| Replay | Every stage history replays byte-identically in a fresh process, for small and original-shape sources. |

## Hardware-log source (#373)

Status: **narrow win, 1.009× and 1.011×** over warmed `torch.compile`, in queued device events at the original shape.

### Source

The [hardware stage-1 source](stages/partials-hw/source.mlir) is the parity source with one change: both logarithms declare `fp32-log-hw/v1` (`workload.stages(..., form='xlogy-hw')`). Everything else is unchanged:

- PyTorch's two-log formula `xlogy(t, t) - t * log(p)` and its operation order;
- the `xlogy` selects;
- the later sum and mean sources.

The profile prints `lg2.approx.f32`, then `mul.rn.f32` by `0x3F317218` (ln 2), as described in the [hardware guide](../../../../../docs/FP32_HW_APPROX_GUIDE.md#logarithm-373).
Its source meaning computes with the hardware model `config_hardware`. The CPU model computes the witness: the correctly rounded FP32 `log2`.

The special values are those of the parity source:

- `log(±0) = -inf`, `log(+inf) = +inf`;
- NaN for NaN and negative normal inputs.

A positive subnormal input may give `-inf` or a finite result under the declared reading; the A100 gives finite results.

### Numerical policy

The proved bound `fp32_log_hw_permitted_declared` ([FloatingHardwareBound.v](../../../../../src/spec/numerics/FloatingHardwareBound.v)) is absolute. For a positive finite `x` in binade `E` (`2^E <= x < 2^(E+1)`):

`|log_hw(x) - ln x| <= D(x) = 2^-23 + 3 * 2^-24 |E| + 2^-23 |ln x| + 2^-150`

It is not relative, so each `t * log(.)` product carries `|t| D` rather than a multiple of `|t ln .|`. With `u = 2^-24` and one rounding per strict operation:

1. **Products.** `|a^ - t ln t| <= (1 + u) |t| D(t) + u |t ln t|`, and the same holds for `t * lp`. A zero `t` gives `x = +0`, and `t * lp = 0` exactly.
2. **Leaf.** `|term^ - (t ln t - t ln p)| <= (1 + u) ((1 + u) |t| (D(t) + D(p)) + u (|t ln t| + |t ln p|)) + u |t ln t - t ln p|` ([workload.term_error_hw](workload.py)).
3. **Tree.** The selected tree has `n = 511 + 127 + 63 + 63 = 764` rounded additions on every path, so `γ_n = 4.55e-5`.

With `H = Σ_{t≠0} |t| (D(t) + D(p)) / B` and the norms `E`, `C`, `T` of the parity policy ([workload.bound_hw](workload.py)):

`|Y_kdsl - Y| <= (1 + u) (L + γ_n (T + L)),   L = (1 + u) ((1 + u) H + u (E + C)) + u T`

The premise is the parity premise, plus positive normal predictions.

**The `t * log` terms stay within budget.** Each softmax row of `t` sums to 1, so `H` is the `t`-weighted mean of `D(t) + D(p)`. For entries near `2^-14` (`|E| = 14`, `|ln x| = 9.7`), that mean is about `7.7e-6`.

| | trial 0 | trial 1 |
| --- | ---: | ---: |
| `H` | 7.725e-6 | 7.724e-6 |
| `E` | 9.663 | 9.663 |
| `C` | 9.722 | 9.718 |
| `T` | 0.2847 | 0.2762 |
| Bound | **2.19e-5** | **2.15e-5** |
| Fraction of the criterion `1e-4 + 1e-4 · |Y|` | 20.7% | 20.4% |

- **Log terms.** They contribute 7.3% of the criterion. The parity source's relative `2^-21` log contributes `ρ(E + C) = 1.04e-5`, so the hardware log is no worse.
- **Tree.** The tree term `γ_n (T + L) = 1.3e-5` is the larger part.
- **Other inputs.** For inputs far from softmax, for example large `t` with `ln t` near 0, `H` grows with `Σ|t| / B`. It stays source-computable, and the runner checks the bound on every input.

bound_check.py `--form xlogy-hw` checks the bound against FP64 on 192 finite cases (record):

- the NumPy trace of the witness model;
- four trees, including 2 × 128 rows × 4 lanes, the selected stage-1 fold;
- the six distributions.

The worst case uses 0.103 of the bound.

### Screens: arithmetic-only vs memory time

Stage-1 screens, in ms, are medians of 30–40 queued launches (record). Every hardware stage 1 uses 32 registers, with no spills or local memory.

| Tree (groups × rows, 4 lanes) | Plan | `xlogy-hw` | `loads` (memory) | `xlogy-hw` resident |
| --- | --- | ---: | ---: | ---: |
| 256 × 64 | u4-b128 / u4 / u8 / u16 | 1.255 / 1.253 / 1.254 / 1.255 | 1.197 (b128) | **0.454** (b128) |
| 256 × 64 | u4-b1024 / u8-b1024 | 1.249 / 1.245 | 1.215 | |
| 64 × 256 | u4 / u8-b1024 | 1.267 / 1.251 | 1.203 / 1.222 | |
| **128 × 128** | u4 / u4-b1024 / u8-b1024 / u16-b1024 | 1.250 / 1.241 / **1.239** / 1.238 | 1.209 / 1.216 (b1024) | |
| 128 × 128 | b64 / b128 / b512; batch groups 54 | 1.255 / 1.252 / 1.250; 1.266–1.278 | | |
| 512 × 32 | u4 / u8-b1024 | 1.264 / 1.261 | 1.196 / 1.229 | |
| 1024 × 16 | u4 | 1.283 | 1.213 | |
| 128 × 128, 8 lanes | u4 / u4-b128 | 1.411 / 1.381 | 1.206 | |

The parity `xlogy` stage 1 measured 1.289 ms in the same session.

- **Arithmetic.** It falls from 0.880 to **0.454 ms**. The SASS has about 17 instructions per element: 2 `MUFU.LG2`, 6 `FMUL`, 4 `FADD`, 3 `FSETP` and 2 `FSEL`, against about 57 for the software log.
- **Memory.** The selected stage 1, 128 × 128 at `u8-b1024`, runs at 1.239 ms, 1.9% above the 1.216 ms memory time of the same tree and block.
- **Baseline.** The baseline profile (`torch.profiler`) shows that `torch.compile` runs one fused reduction kernel of 1.285 ms over both inputs, plus a 2 µs tail. That kernel is also at the memory time.

**Operator screens** time the complete operator in matched queued device events, on the trial-0 input (record). Each value is the KDSL speed relative to compile:

- Tree 256 × 64: 0.994–0.998×.
- Tree 128 × 128, block 256: 1.000×.
- Tree 128 × 128, block 1024, plan `u8`: **1.0106×, 1.0119× and 1.0115×**; 1.0115× with widths `[8192, 64]`.
- Sum-stage block widths of 64 or 128 change the result by less than 0.1%.
- Both sources in one session, on the parity tree and plan `u4-b128`: parity 1.3107 ms, hardware 1.2769 ms, compile 1.2667 ms. This run also re-checks the refactored parity runner, whose stage outputs are again bitwise equal to the strict oracle.

### Selected registered schedule

The tree is `HW_ORIGINAL = (128, 128, 16384, 4, (4096, 64))`, plan `u8-b1024`. The passes are those of the parity schedule, and each stage replays in a fresh process.

| Stage | Unroll | Tiled mapping `[groups, block, tiles]` | Launch | Registers |
| --- | ---: | --- | --- | ---: |
| `partials` (hardware log) | 8 | `[128, 1024, 4]` | 512 × 1024 | 32 |
| `sum1` | 16 | `[1, 256, 16]` | 16 × 256 | 32 |
| `sum2` | 16 | `[1, 64, 1]` | 1 × 64 | 32 |
| `mean` | 16 | `[1, 32, 1]` | 1 × 32 | 36 |

evidence/hw/selected keeps the stage sources, emissions, replay, construction and build records, and SASS. The PTX of `partials` contains only `lg2.approx.f32` and `mul.rn.f32` for the logarithms.

### Original-shape timing

Each trial has 80 interleaved samples per operation and scope: 2 rounds of 40, with 5 warmups per round. Values are medians in ms, with minimum–maximum ranges in parentheses.

| Run | Scope | KDSL `hw_u8-b1024` | Eager | `torch.compile` | KDSL speed relative to the faster |
| --- | --- | ---: | ---: | ---: | ---: |
| trial 0 | queued device events | **1.2524** (1.2452–1.2595) | 7.0031 | 1.2636 (1.2513–1.2749) | **1.009×** |
| trial 0 | device events | 1.2677 | 7.0154 | 1.3665 | 1.078× |
| trial 0 | synchronized host | 1.2733 | 7.0235 | 1.3763 | 1.081× |
| trial 1, independent | queued device events | **1.2513** (1.2421–1.2626) | 7.0021 | 1.2646 (1.2524–1.2749) | **1.011×** |
| trial 1, independent | device events | 1.2677 | 7.0144 | 1.3691 | 1.080× |
| trial 1, independent | synchronized host | 1.2733 | 7.0225 | 1.3743 | 1.079× |

- **Scope.** The queued scope decides the status. The non-queued scopes include compile's dispatch and are not claimed.
- **Rounds.** The queued round medians are 1.2524 / 1.2513 ms against 1.2641 / 1.2636 ms in trial 0, and 1.2518 / 1.2503 ms against 1.2646 / 1.2646 ms in trial 1.
- **Plan `u4-b1024`** measured 1.2534 ms queued in both trials.
- **Conditions.** The only other compute process during the runs was on GPU 0.
- **Records.** Trial 0 and trial 1 keep every raw sample. Trial 1 is independent, with a separate output directory, fresh construction, replay and builds, and the second evaluator input.

### Correctness gates

| Gate | Evidence |
| --- | --- |
| Original-shape stage 1 | All 524,288 partials are finite and within their declared per-partial bound, at most 0.0103 of it in both trials. The bound is the binary64 exact sum of the partial's terms ± `Σ tb + γ_511 Σ (|term| + tb)`, plus a `2^-149` allowance per operation and `2^-40` relative for binary64 (experiment.hw_oracle). The binary64 oracle matches NumPy on row groups 0, 64 and 127. The NumPy trace of the witness model is within the same bounds there, at most 0.0083. |
| Original-shape later stages | `sum1`, `sum2` and `mean` are bitwise equal to strict FP32 folds of the observed partials, computed on the device and in CPU NumPy. |
| Determinism | The partials at 23 and 0 active row groups are bitwise equal to those of the full run. After timing, every stage output is bitwise equal again. |
| Scalars | Trial 0: KDSL `0.058236953` (`df896e3d`, the bits of the parity source), FP64 `0.0582369554`, error 2.5e-9 against the bound 2.19e-5; 3.7e-9 from eager. Trial 1: KDSL `0.054310553`, error 9.2e-9 against 2.15e-5; 7.5e-9 from eager. Both pass the pinned `allclose(atol=rtol=1e-4)` against the actual eager Model in both argument orders. |
| Inputs, guards and inactive bytes | As for parity: 2 GiB of inputs are compared with the host copy, every 4096-byte guard is unchanged, and every inactive output byte keeps its poison pattern. |
| Small complete callers | `run.py --form xlogy-hw`, on both small trees and all 16 families: 224 stage observations and 32 chained scalars.<br>**Modeled** (record): the candidate equals the original source and the NumPy trace with the witness `lg2`, bitwise.<br>**Native** (record): every byte other than the active stage-1 words is bitwise. All 240 active hardware words pass. The 135 finite ones are within the declared bound, at most 0.097 of it; the 105 non-finite ones have the model class. 116 of the 240 are bitwise equal to the model. The later stages are exact. |
| Memory safety | Compute Sanitizer memcheck reports 0 errors on 28 instrumented native stage callers (record). |

**Native observation.** When this package was recorded, the compiler derived no output observation for a hardware site inside an ordered fold: the stage-1 policy was `unsupported-arithmetic-observation/v1`. `OrderedFoldObservation.fold_arithmetic_primitiveb` listed software but not hardware operations.

The small native callers above (record) therefore launched the verified receipt with `observe_only`. The runtime checked the external guards and returned every caller byte; the caller compared them.

- **Active outputs.** The active output words are those the source derives (`active × packets`); they are compared by the oracle described above.
- **Everything else** is compared bitwise with the modeled observation.

**Compiler relation (#408).** The ordered-fold observation now admits the hardware operations, as the general arithmetic observation does. Stage 1 gets `hardware-arithmetic-outputs/v1`: the runtime compares every byte outside the active output words bitwise, and gives every active word to the declared-bound oracle above. `run.py` uses this relation whenever the compiler derives it.

The rerun of the small native callers through this relation (record) passes on both trees and all 16 families, at small shapes only. The results match the `observe_only` record:
- All 240 active hardware words pass. The 135 finite ones are within the declared bound, at most 0.097 of it.
- 116 of the 240 are bitwise equal to the model; 191 are equal to it or of its NaN class.
- 1,232,832 framing, input and guard bytes are compared bitwise by the runtime.
- The later stages are exact, and the 32 chained scalars pass.
- Compute Sanitizer memcheck reports 0 errors on 28 instrumented native stage callers, 12 of them stage 1 under the compiler relation (record).

The original `observe_only` records and the original-shape results are unchanged.

## Boundaries

- **Composition.** Each stage is an exact registered refinement of its own source. The operator chains four independently admitted sources through caller buffers, and the host enqueues the launches in order on one stream. The chained small callers and the bitwise original-shape stage checks test this composition; it is not a single admitted source theorem.
- **Numerics.** The relation to the exact KL divergence is the written source bound above, under its finite no-overflow, no-subnormal premise. Agreement with PyTorch's own result, which uses libm `logf` and an unspecified reduction tree, is finite evidence plus its external accuracy premise.
- **Trust.** Parser, printer, backend, ABI, driver and device correspondence remain external premises. Sanitizer coverage is bounded to small callers. Clocks were not fixed.
- **Diagnostics.** The resident screen variants and the `ratio` form are diagnostic sources, used for timing only.
- **Hardware source.**
  - The stage refinements are exact for every hardware model, because the registered passes are generic in `config_hardware`.
  - The relation to the device is the premise `a100_fp32_approx_instructions_conformance`, a hypothesis. Its documented `lg2.approx.f32` reading, and the measured excess over the stated 2^-22.6, are described in the [hardware guide](../../../../../docs/FP32_HW_APPROX_GUIDE.md#documented-statement-and-the-bound-relied-on).
  - The original-shape stage-1 check is against the declared bound, not one bit trace.
  - The win is narrow, about 1%, in the conservative queued scope.

## Reproduce

Build the proofs and both public compilers ([reproduction guide](../../../../../docs/REPRODUCTION_GUIDE.md)). On a100-host:

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16
python3 extract/build_public.py
python3 extract/build_public.py --backend native
PYTHONPATH=. python3 bench/problems/kernelbench_kl_div/bound_check.py
PYTHONPATH=. python3 bench/problems/kernelbench_kl_div/run.py --output outputs/kl-div-395/model
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 bench/problems/kernelbench_kl_div/run.py --native --output outputs/kl-div-395/native
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. compute-sanitizer --tool memcheck --target-processes all --launch-timeout 0 \
  --error-exitcode 99 python3 bench/problems/kernelbench_kl_div/run.py --native --smoke --output outputs/kl-div-395/sanitized
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. <pytorch-python> bench/problems/kernelbench_kl_div/screen.py \
  --output <large-output-directory>/screens --groups 256 --variants xlogy:u4,loads:u4,xlogy-resident:u4,ratio:u4,ratio-resident:u4
CUDA_VISIBLE_DEVICES=1 OMP_NUM_THREADS=16 PYTHONPATH=. <pytorch-python> bench/problems/kernelbench_kl_div/experiment.py \
  --output <large-output-directory>/trial0 --plans u4-b128,u4 --label trial0 --trial 0 --repetitions 40 --rounds 2
```

The hardware-log source (#373) uses the same tools with `--form xlogy-hw` or `--forms xlogy-hw`:

```sh
PYTHONPATH=. python3 bench/problems/kernelbench_kl_div/bound_check.py --form xlogy-hw --output bench/problems/kernelbench_kl_div/evidence/hw/bound-check.json
PYTHONPATH=. python3 bench/problems/kernelbench_kl_div/run.py --form xlogy-hw --output outputs/kl-div-395/hw-model
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 bench/problems/kernelbench_kl_div/run.py --form xlogy-hw --native --output outputs/kl-div-395/hw-native
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. compute-sanitizer --tool memcheck --target-processes all --launch-timeout 0 \
  --error-exitcode 99 python3 bench/problems/kernelbench_kl_div/run.py --form xlogy-hw --native --smoke --output outputs/kl-div-395/hw-sanitized
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. <pytorch-python> bench/problems/kernelbench_kl_div/screen.py \
  --output <large-output-directory>/screens --groups 128 --variants xlogy-hw:u8-b1024,loads:u4-b1024,xlogy-hw-resident:u4-b128
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. <pytorch-python> bench/problems/kernelbench_kl_div/profile_baselines.py --output <file>
CUDA_VISIBLE_DEVICES=1 OMP_NUM_THREADS=16 PYTHONPATH=. <pytorch-python> bench/problems/kernelbench_kl_div/experiment.py \
  --output <large-output-directory>/hw-trial0 --tree g128-l4-w4096x64 --forms xlogy-hw --plans u8-b1024,u4-b1024 \
  --label trial0 --trial 0 --repetitions 40 --rounds 2
python3 bench/problems/kernelbench_kl_div/retain.py <large-output-directory>/hw-trial0 g128-l4-w4096x64/hw_u8-b1024 evidence/hw/selected
```

Every native phase holds `/tmp/kcert-gpu.lock`.

- retain.py copies the selected stage evidence.
- compact.py replaces encoded candidate bytes in run records with their digests.
- `python3 workload.py` regenerates [stages](stages) and [problem.json](problem.json).
