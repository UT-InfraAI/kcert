# KernelBench FP32 cross-entropy loss

This study tracks [issue #362](https://github.com/ut-infraai/kcert/issues/362), part of [tracker #264](https://github.com/ut-infraai/kcert/issues/264).
The pinned upstream model computes `torch.nn.functional.cross_entropy(predictions, targets)` with the defaults: `weight=None`, `ignore_index=-100`, `reduction='mean'` and `label_smoothing=0`.
`predictions` is FP32 `[32768, 4096]` (512 MiB) from `torch.rand`, `targets` is int64 `[32768]` from `torch.randint(0, 4096)`, and the output is one FP32 scalar.
[problem.json](problem.json) records the source, evaluator and MIT-license identities. The source SHA-256 `4cdfaaf1…9bd` matches the issue.
The pinned evaluator compares outputs with `torch.allclose(atol=1e-4, rtol=1e-4)`.

PyTorch returns `Σ_i w_i l_i / Σ_i w_i`, where `l_i = logsumexp(x_i) - x_i[t_i]` and `w_i = (t_i != -100)`. When every label is ignored, the result is `0/0 = NaN`. On CUDA, a label outside `[0, 4096)` that is not `-100` raises a device-side assertion.

## Status

**The target is met with registered passes.** The five-stage pipeline beats warmed `torch.compile`, the faster baseline, at the original shape. On both pinned evaluator inputs it is **1.190×** and **1.195×** faster in queued device events, and 1.191× and 1.195× in queued CUDA-graph replay. No compiler, proof or shared-layer file changed.
Public intake refuses the label gather `x[row, target[row]]`. The refusal is recorded in capability issue [#372](https://github.com/ut-infraai/kcert/issues/372). The accepted pipeline uses a bounds-safe selection fold instead (see [Label handling](#label-handling)).

## Launch and byte plan

The input is 512 MiB, about 0.31 ms of reads at the 1.7 TB/s this A100 reaches. The scalar tail and the launch count matter at this size.

- **Warmed `torch.compile`** emits three Triton kernels (generated code):
  - `triton_red_fused_prepare_softmax_online_0`: one program per row with an online max and sum, writing per-row max and sum. It takes 0.435 ms.
  - `…_log_softmax_nll_loss_forward_sub_1`: 4 programs over 8192 rows each. They gather `x[t]` and form partial sums of losses and weights. It takes 16 µs.
  - `…_sub_2`: the final division, 1.6 µs.
  - Measured end to end: 0.4485 ms.
- **Eager** runs `cunn_SoftMaxForward` (log-softmax, 512 MiB written, 0.69 ms) and `nll_loss_forward`: 0.727 ms.
- **KDSL** reads the input once and writes 8 MiB of packet partials (`pm`, `ps`, `px`). Five launches in all:

| Stage | Computation | Launch | Registers | Queued alone (ms) |
| --- | --- | --- | ---: | ---: |
| `partial` | per 8-column packet: online max / sum of `exp` over 32 steps, plus the label carry; 16 rows per block | 2048 × 256 | 48 | 0.357 |
| `loss` | per row: online combine of 16 packets, label sum, `(M - g) + log(S)`, loss and weight | 1024 × 32 | 63 | 0.013 |
| `sum1` | 1024 paired increasing folds of 32 losses and 32 weights | 4 × 256 | 32 | 0.008 |
| `sum2` | 32 paired folds of 32 | 1 × 32 | 62 | 0.005 |
| `mean` | paired fold of 32, then `L / W` | 1 × 32 | 44 | 0.005 |

No stage uses local memory, spills or shared memory. The partial stage issues `LDG.E.128` loads and runs at about 1.5 TB/s. Its exponential, max, sum and label-selection work makes it compute-heavy at this rate.

## Source algorithm `cross-entropy-online-select/v1`

[workload.py](workload.py) generates the five ordinary KDSL sources for any tree `(rows, classes, steps, lanes, group, loss_group, n1, n2)`.
The original tree is `(32768, 4096, 32, 8, 16, 32, 1024, 32)`.
Each row is a row-major `[steps, columns]` block (`columns = classes / steps = 128`) split into `packets = columns / lanes = 16` packets of 8 adjacent columns.
The `exp` is `math.exp {kcert.arithmetic = "fp32-exp-approx/v1"}` (#343). The `log` is `math.log {kcert.arithmetic = "fp32-log-approx/v1"}` (#358).

1. **`partial`** extends the Softmax #238 partial pass. One source row is a group of `group` input rows, whose `group · packets` packets are the outputs. Per packet there is a three-carry fold over increasing steps, starting from `m = -inf`, `s = +0` and `g = -0`:
   - `m' = max(m, x_0, …, x_7)` by the ordered NaN-propagating max of #238;
   - `f = (m' <= m) ? 1 : exp(m - m')`;
   - `s' = ((s · f) + t_0) + … + t_7` with `t_l = (x_l <= -inf) ? +0 : exp(x_l - m')`;
   - `g' = select(index_l == row·4096 + index_castui(t), x_l, g)` for each lane in order.

   It stores `pm`, `ps` and `px`.
2. **`loss`** handles `loss_group` rows per source row, one output per row. It runs the same online fold over the 16 packet partials:
   - `m' = max(m, pm_j)`;
   - `s' = s · f + ((pm_j <= -inf) ? +0 : ps_j · exp(pm_j - m'))`;
   - `g' = g + px_j` from `g = -0`.

   Then `l = (M - g) + log(S)`, `loss = (t <u 4096) ? l : ((t == -100) ? +0 : NaN)` and `weight = (t == -100) ? +0 : 1`.
3. **`sum1`** folds the `[32, 1024]` view of `loss` and `weight`: two increasing-row folds per column, both from `+0`.
4. **`sum2`** does the same on the `[32, 32]` view.
5. **`mean`** folds both 32-value sums in increasing order, then divides once: `L / W`.

Every addition, subtraction, multiplication and division is one nearest-even FP32 operation fixed by the source. There is no reassociation and no fast-math flag. The stages form one `runtime.compiler.pipeline.SourcePipeline` over the shared caller `x, target, pm, ps, px, loss, weight, l1, w1, l2, w2, out, groups, loss_groups, slot`. The operator passes 2048 partial groups, 1024 loss groups and slot 1.

### Label handling

**Refused gather.** preflight_gather.py tries six direct gathers on a 2×4 source: unchecked `index_cast` and `index_castui`, an `andi` mask with either cast, `remui`, and a `cmpi ult` clamp through `select`. Intake admits the casts, `cmpi`, the integer `select` and the index addition. It refuses every data-indexed `x` load, and `remui` itself, with `no-instruction-admission-rule` (evidence). The loss-stage drafts also showed `remui` and `divui` refused on a label-derived `index`. [#372](https://github.com/ut-infraai/kcert/issues/372) asks for checked range facts for data-derived indices. The contract cannot state a content range for `target`, and a witness with valid labels is not a bounds proof.

**Bounds-safe selection.** The partial pass already loads every element. Its third carry compares each element's flat index with `row·4096 + index_castui(t)` (`cmpi eq` on `index`), so no label value ever indexes memory. Each row has exactly one flat index per column, so the comparison is true for at most one element. It is true exactly when `0 <= t < 4096`, because `index_castui` is the unsigned 64-bit reinterpretation and the 64-bit addition wraps. Every other packet keeps `-0`. The combine adds the 16 packet values starting from `-0`. `v + (-0) = v` exactly for every FP32 `v` (including `+0`, `-0`, the infinities and NaN by class), so `g = x[row, t]` exactly whenever the label is in range.

**Matching PyTorch for every label value.**

- `0 <= t < 4096`: `loss = (M - g) + log(S)` and `weight = 1`.
- `t = -100`: `loss = +0` and `weight = +0`, so the row is excluded from both the numerator and the denominator. The selection uses no arithmetic on `x`, so a NaN or infinite logit in an ignored row cannot poison the result, as in PyTorch. When all rows are ignored, `L / W = 0/0 = NaN`, as in PyTorch.
- Any other value (for example `4096`, `-1` or `2^40`): `loss = NaN` and `weight = 1`, so the scalar is NaN. PyTorch raises a device-side assertion here, which a kernel cannot reproduce. NaN ensures that an out-of-range label never silently becomes zero loss.

The small families check first and last classes, repeated labels, half ignored, all ignored and out-of-range labels.

### Special values

- A NaN or `+inf` logit in a non-ignored row gives NaN, from the max and from `+inf - +inf`.
- An all `-inf` row gives `S = 0` and `M - g = -inf - (-inf) = NaN`.
- `x[t] = -inf` with a finite maximum gives `+inf`.

PyTorch gives the same classes. The NaN, `±inf` and all-`-inf` families check them.

## Numerical policy

All KDSL stages are exact refinements of their sources. The bound below relates the source to the exact mean cross-entropy `Y` over rows with admitted labels. It is a written derivation from the proved `fp32_exp_approx_finite_accuracy` (relative `ε = 2^-20` on `[-87, 88.72)`, `+0` below `-87`) and `fp32_log_approx_finite_accuracy` (relative `2^-21` for finite `x > 0`), with one rounding `u = 2^-24` per strict operation. The premise is finite inputs with no overflow: every row's `max - min` and the loss sum stay below `2^127`.

1. **Exact selections.** `M`, every `pm`, every `px` and `g = x[t]` are exact input words. Every exponential argument is `<= 0`, every term is in `[0, 1]`, and `1 <= S <= 4096`.
2. **Denominator.** A term reaches `S` through `K = 1 + 31 + 1 + 15 = 48` exponentials: its own, at most 31 stage-1 rescales, its packet's combine scale and at most 15 combine rescales. It also passes `A = 31 + 256 + 1 + 15 + 16 = 319` roundings. All terms are nonnegative, so `γ = (1 + ε)^K (1 + u)^A - 1 = 6.48e-5`. The subtraction roundings telescope along each path, as in #238, and add `1.00001 · u · ln 4096 = 5.0e-7`. Underflow adds less than `3 · 4096 · 2^-125`. So `|Ŝ/S - 1| <= d = 6.53e-5`.
3. **Logarithm.** `|log(Ŝ) - ln S| <= -ln(1 - d) + 2^-21 (ln 4096 - ln(1 - d)) = η = 6.93e-5`, with no relative term because `ln S >= 0`.
4. **Row loss.** `M - g >= 0` and `ln S >= 0`. The two final roundings therefore give `|l̂ - l| <= 1.00001 · η (1 + u) + ((1 + u)^2 - 1) · l`.
5. **Mean.** Losses are nonnegative, and weights are exact small integers. Each loss passes 96 increasing additions plus one division: `(1 + u)^97 - 1 = 5.8e-6` relative.

For every finite input without overflow ([workload.bound](workload.py)):

`|Y_kdsl - Y| <= 6.93e-5 + 5.9e-6 · Y`

This uses at most 69% of `atol` and 6% of `rtol` for every `Y >= 0`. At the evaluator's `Y ≈ 8.36` it is 13% of the criterion `1e-4 + 1e-4 · |Y|`. The rest of the criterion is the budget for PyTorch's own error, an external premise that the measured agreement below supports.
bound_check.py checks the bound against 60-digit decimal cross-entropy on 104 finite small cases (record). These cover the two small trees and the original `(steps, lanes, group, loss_group)` on 32 rows × 4096 classes. The worst case uses 0.085 of the bound. Cases with overflow (the `±3e38` family) lie outside the premise and are listed as excluded. The original-shape runner checks the bound against an FP64 evaluation on the device.

The policy uses the declared approximations of #343 and #358 and the online recurrence of #238, under the reduction policy of #243. The online combine of the loss stage is new. It is the stage-1 recurrence applied to packet partials, and it is counted explicitly in `K` and `A` above.

## Independent reference

[workload.oracle](workload.py) is a NumPy trace with NumPy FP32 arithmetic. The exponential is the #238 vectorized `fp32-exp-approx/v1` trace, with an exactly rounded FMA. The logarithm is the #358 host trace `log_trace`, using libm `fmaf`. Neither uses the compiler. At the original shape the trace runs in 2048-row chunks in about 55 s, and every stage buffer is compared word for word.

## Result

Status: **the optimization target is met.**

- KDV revision: `origin/main` at `0adc4ce5`. KernelBench revision `423217d9`, level 1 problem 95.
- Device: A100 80GB PCIe, physical GPU 1 (`GPU-REDACTED`), torch `2.11.0+cu128`. No other compute process used GPU 1 during the measured runs.
- Strict backend: CUDA 12.3 ptxas, strict FP32 with no flush-to-zero or fast math.
- Pipeline identity SHA-256 `5918412dd0a661ed3b89c56f27357ba9def67328b520e0804dd46a48ee75bf50`, identical in both runs.

### Selected registered schedule

Plan `u4` applies only registered passes to the unchanged sources at the original tree:

| Stage | Passes |
| --- | --- |
| partial | `index.narrow_readonly [32]`, `loop.unroll_hint 4`, `loop.map_output_folds_tiled [2048, 256, 1]` static |
| loss | `index.narrow_readonly [32]`, `loop.unroll_hint 16`, `loop.map_output_folds [1024, 32]` |
| sum1 | `index.narrow_readonly [32]`, `loop.unroll_hint 16`, `loop.map_output_folds_tiled [1, 256, 4]` static |
| sum2 | `index.narrow_readonly [32]`, `loop.unroll_hint 16`, `loop.map_output_folds_tiled [1, 32, 1]` static |
| mean | `index.narrow_readonly [32]`, `loop.unroll_hint 16`, `loop.map_output_folds_tiled [1, 32, 1]` static |

evidence/selected keeps the stage sources, emissions, replay and build records, SASS, and the pipeline replay and build records.

### Original-shape timing

Each run has 80 interleaved samples per operation and scope (2 rounds of 40, 5 warmups per round). Each sample brackets one complete operator: the five KDSL launches, or one actual Model call including its output allocation. Values are medians in ms, with minimum–maximum ranges in parentheses.

| Run | Scope | KDSL | Eager | `torch.compile` | Speedup over faster |
| --- | --- | ---: | ---: | ---: | ---: |
| trial 0 | queued device events | **0.3768** (0.3727–0.3871) | 0.7270 | 0.4485 (0.4465–0.4874) | **1.190×** |
| trial 0 | CUDA-graph replay, queued | **0.3758** (0.3676–0.3830) | 0.7260 | 0.4475 (0.4444–0.4772) | **1.191×** |
| trial 0 | device events | 0.4014 | 0.7875 | 0.5837 | 1.454× |
| trial 0 | CUDA-graph replay | 0.3860 | 0.7680 | 0.4864 | 1.260× |
| trial 1, independent | queued device events | **0.3779** (0.3738–0.3912) | 0.7291 | 0.4516 (0.4485–0.4997) | **1.195×** |
| trial 1, independent | CUDA-graph replay, queued | **0.3763** (0.3676–0.3820) | 0.7270 | 0.4495 (0.4465–0.4731) | **1.195×** |
| trial 1, independent | device events | 0.4045 | 0.7987 | 0.5949 | 1.471× |
| trial 1, independent | CUDA-graph replay | 0.3891 | 0.7782 | 0.4977 | 1.279× |

In both queued scopes, the slowest KDSL sample is faster than the fastest `torch.compile` sample. The non-queued device-event scope includes host dispatch. The queued scopes record their events after a device busy-wait, so dispatch is excluded.
Trial 0 and trial 1 retain every raw sample, the device conditions, the validations and the plan records. Trial 1 is an independent run: a separate output directory, fresh construction, fresh replay, a new build and the second evaluator input.

### Correctness gates

| Gate | Evidence |
| --- | --- |
| Original-shape outputs | Both trials compare every word of `pm`, `ps`, `px` (524,288 each), `loss`, `weight` (32,768 each), `l1`, `w1`, `l2`, `w2` and the scalar with the independent NumPy trace, before and after timing. All match bitwise. The scalar meets the pinned `allclose(atol=rtol=1e-4)` against the actual eager Model in both argument orders. The eager and compiled Models also pass against the KDSL scalar. After timing, the captured graph replays into poisoned workspace and is checked again. |
| Scalars | Trial 0: KDSL `8.3585205`, eager `8.3585196`, FP64 `8.35852031`. Trial 1: KDSL `8.3581848`, eager `8.3581839`, FP64 `8.35818416`. The KDSL error against FP64 is 2.0e-7 and 6.6e-7, against the stated bound of 1.19e-4. The difference from eager is one FP32 ulp, 9.5e-7. `torch.compile` returns the KDSL value bitwise in both trials. |
| Inputs, guards and inactive bytes | Both input buffers (predictions and labels) are compared with the host copy after each validated launch. Every 4096-byte guard is unchanged. With 777 of 2048 partial groups (388 loss groups, reduction slot 0) and with zero activity, every inactive workspace and output byte keeps its poison pattern (4.08 MB and 6.56 MB checked). |
| Evaluator input | The pinned evaluator protocol: `torch.manual_seed(42)`, trial seeds 734796314 and 576165995, `get_inputs()` on the host. Labels lie in `[0, 4095]`. |
| Small complete callers | Modeled and native, on trees `6x64x2x4x2x3x3x1` and `8x128x4x4x2x4x4x2`: 270 complete pipeline callers (model record; native records 6x64 and 8x128). They cover 15 logit families × 6 label sets. The random label set runs four activities: all, zero, all with reduction slot 0, and a partial-group prefix. In each caller the candidate equals the ordered original sources over every byte, and the sources equal the NumPy trace. `pm`, `px` and `weight` match bitwise; arithmetic cells compare NaN by class. The same callers run natively on GPU 1 with 64-byte external guards and match both. A mid tree `32x512x32x8x16x32x32x1` has the original steps, lanes, group and loss group. On it, 18 callers run modeled and natively (record): the uniform, NaN and `-inf` families, each with random labels at four activities and with the ignored and out-of-range label sets. The logit families are uniform, equal, shifted/scaled, peaked, ±80 offsets, ±3e38, increasing and decreasing ramps, wide range, signed zeros, subnormals, `-inf` entries with an all-`-inf` row, `+inf` and NaN. |
| Memory safety | Compute Sanitizer memcheck reports 0 errors on 15 native pipeline callers (75 launches): the uniform, NaN and `-inf` families with random labels at four activities and with half-ignored labels (record). |
| Replay | Every stage history and the pipeline replay byte-identically in fresh processes, for the small, mid and original-shape sources. |

### Exploration

These are development screens of registered plans on a device-generated input. They use queued events with 15 samples each (summary). `torch.compile` measured 0.4485–0.4608 ms in the same screens. Trees are `steps × lanes × group × loss_group`.

| Tree / plan | Operator | partial | loss | Partial registers |
| --- | ---: | ---: | ---: | ---: |
| `4 × 16`, one row per block (64 threads), `u4` | 0.631 | 0.414 | 0.208 | 80 |
| `16 × 16 × 16 × 32` `u4` | 0.502 | 0.482 | 0.011 | 100 |
| `8 × 16 × 8 × 32` `u4` | 0.532 | 0.497 | 0.029 | 100 |
| `16 × 8 × 8 × 64` `u2` / `u4` / `u8` | 0.378 / 0.383 / 0.389 | 0.342 / 0.345 / 0.352 | 0.029 | 48 |
| `16 × 8 × 8 × 64` `u4-b128` | 0.382 | 0.343 | 0.029 | 48 |
| `16 × 8 × 8 × 32` `u4` | 0.381 | 0.344 | 0.029 | 48 |
| `32 × 4 × 8 × 64` `u4` | 0.389 | 0.351 | 0.029 | — |
| **`32 × 8 × 16 × 32` `u4`** | **0.375** | 0.354 | **0.011** | 48 |

- The first screen used one source row per block. Its 64-packet rows give 64-thread blocks, and the loss stage gets one active thread per 32-thread block (0.208 ms). The row-group sources fix both.
- Sixteen-lane packets need 100 registers, so they run at quarter occupancy. Eight lanes need 48.
- 16 packets per row keep the loss stage at 11–13 µs; 32 packets cost 29 µs. The selected tree trades a slightly slower partial for that.

### Boundaries

- Each stage is an exact registered refinement of its own source, and `SourcePipeline` composes the five stages over complete caller memory. The host enqueues the five verified launches in order on one stream.
- The relation to the exact cross-entropy is the written source bound above. It covers every finite input without overflow, with no other premise on the data. Agreement with PyTorch's own result is finite evidence plus its external accuracy premise.
- Out-of-range labels other than `-100` give a NaN scalar where PyTorch raises. That is the only label-domain difference.
- Parser, printer, backend, ABI, driver and device correspondence remain external premises. Sanitizer coverage is bounded to small callers. Clocks were not fixed.

## Reproduce

Build the proofs and both public compilers ([reproduction guide](../../../../../docs/REPRODUCTION_GUIDE.md)). On a100-host:

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16
python3 extract/build_public.py
python3 extract/build_public.py --backend native
PYTHONPATH=. python3 bench/problems/kernelbench_cross_entropy/preflight_gather.py --compiler outputs/public-native/source_core
PYTHONPATH=. python3 bench/problems/kernelbench_cross_entropy/bound_check.py
PYTHONPATH=. python3 bench/problems/kernelbench_cross_entropy/run.py --output outputs/cross-entropy-362/model
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 bench/problems/kernelbench_cross_entropy/run.py --native \
  --output outputs/cross-entropy-362/native
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 bench/problems/kernelbench_cross_entropy/run.py --native --plan u4 \
  --shapes 32x512x32x8x16x32x32x1 --families uniform,nan,negative_infinity --labels random,ignored,out_of_range \
  --label=-mid \
  --output outputs/cross-entropy-362/native-mid
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. compute-sanitizer --tool memcheck --target-processes all --launch-timeout 0 \
  --error-exitcode 99 python3 bench/problems/kernelbench_cross_entropy/run.py --native --smoke \
  --output outputs/cross-entropy-362/sanitized
CUDA_VISIBLE_DEVICES=1 OMP_NUM_THREADS=16 PYTHONPATH=. <pytorch-python> \
  bench/problems/kernelbench_cross_entropy/experiment.py --output <large-output-directory> \
  --plans u4 --label trial0 --trial 0 --stage-times
```

The original-shape runner draws the pinned evaluator's trial inputs on the host and computes every buffer with the NumPy trace. It writes no tensor to disk, and it holds `/tmp/kcert-gpu.lock` for every device phase. retain.py copies the compact evidence. screen.py is the development screen.
