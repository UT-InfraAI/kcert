# KernelBench FP32 LogSoftmax: online log-sum-exp pipeline

This study tracks [issue #361](https://github.com/ut-infraai/kcert/issues/361), part of [campaign #264](https://github.com/ut-infraai/kcert/issues/264).
The pinned upstream model computes `torch.log_softmax(x, dim=1)` on a contiguous FP32 `[4096, 393216]` tensor from `torch.rand`: 6 GiB in and 6 GiB out.
Provenance binds the model (SHA-256 `2aa5cac0…1fb8`), the MIT license and the evaluator to KernelBench revision `423217d9`.
The pinned evaluator compares FP32 outputs with `torch.allclose(atol=1e-4, rtol=1e-4)`.

The package reuses the row statistics of the Softmax study ([#238](https://github.com/ut-infraai/kcert/issues/238), `kernelbench_softmax/online`). Its files are copied here and adapted. The Softmax package is unchanged.

## Byte plan

- Warmed `torch.compile` emits one Triton kernel, `triton_red_fused__log_softmax_prepare_softmax_online_sub_0`, with one program per row. The first loop keeps an online max and sum, with loads hinted `evict_last`. The second loop re-reads the row and stores `(x - max) - log(sum)` (`evict_first`). That is two reads and one write, 18 GiB, in 11.99 ms. The generated kernel is retained.
- As for Softmax, a KDSL stage cannot keep a 1.5 MiB row on chip between stages, so 18 GiB is the floor here too. The pipeline reads the input once to get the row maximum and the sum of exponentials, then reads and writes it once more to produce the output.
- The output pass of LogSoftmax has no exponential: `y = (x - M) - L` with one `L = log(S)` per row. It runs at copy speed.

## Source algorithm `online-partials-logsumexp/v1`

[workload.py](workload.py) generates six ordinary KDSL sources for any tree `(rows, width, steps, lanes, rows2)`. At the original shape the tree is `(4096, 393216, 16, 16, 24)`.

| Stage | Computation |
| --- | --- |
| 1 `partial` | Unchanged from #238. For every 16-column packet, an online fold over 16 steps: the running ordered max `m` and the running sum `s` of `fp32-exp-approx/v1` exponentials, rescaled by `exp(m - m')` only when the maximum grows. Stores `pm` and `ps`. |
| 2 `rowmax_a`, 3 `rowmax_b` | Unchanged. The exact row maximum `M`, by ordered max folds over the `[24, 64]` view of the 1536 packet maxima. |
| 4 `sum_a` | Unchanged. `t = Σ ps_j · exp(pm_j - M)` per column of the `[24, 64]` view. |
| 5 `sum_b` | The increasing fold `S = Σ t` of the 64 values of each row, then **`L = math.log S {kcert.arithmetic = "fp32-log-approx/v1"}`** (#358/#364). Stores `logsum`. |
| 6 `normalize` | **`y[i] = (x[i] - M[r]) - L[r]`**, `r = i / 393216`, as two strict `arith.subf`. This is the order of PyTorch's CUDA epilogue and of Inductor. |

- Every addition, subtraction and multiplication is one nearest-even FP32 operation fixed by the source. No pass changes an operation order, and no fast-math flag is used.
- The six stages form one `runtime.compiler.pipeline.SourcePipeline` over the caller allocations `x, pm, ps, q, maximum, t, logsum, y` and the counts `rows, count`. Caller input and output are separate from the private workspace `pm … logsum`. Only the stage-1 view of `x` is declared 16-byte aligned. The other views need four bytes, and the vector transport keeps its alignment fallback and scalar tail.
- Row log-sum-exp for [#362](https://github.com/ut-infraai/kcert/issues/362): after stage 5, `M + L` is the log-sum-exp of the row. The numerical record `bound(shape)['log_sum_absolute']` bounds `|L - ln Σ exp(x_j - M)|`.

### Special values

The source reproduces PyTorch's classes without a special case.

- A row with a NaN or `+inf` gives NaN everywhere: the NaN propagates through the max and the sums, `+inf - +inf` is NaN, and `log(NaN)` is NaN.
- An all `-inf` row has `M = -inf`. Its stage-4 term `0 · exp(-inf - (-inf))` is NaN, so `L` and every output are NaN.
- A row with some `-inf` entries and a finite maximum gives `-inf` at those entries.
- `S >= 1` for every finite row, so `log` is always in its proved domain.
- `x - M` overflows only if the exact output lies beyond the FP32 range. Then it gives `-inf`, as PyTorch does.

[The local test](../../../../../test/local/test_logsoftmax_reference.py) checks these classes.

## Numerical policy

For a log-softmax written as the three-pass reference, `loop.online_softmax` emits these six stages.
For every finite row at an accepted tree, `online_log_pass_refines` bounds both outputs against the
exact log-softmax and proves agreement when the first FP32 subtraction overflows. The proof covers
all finite input magnitudes. [Logarithmic bounds and pass theorem](../../../../../src/numerics/online/README.md)

All KDSL stages are exact refinements of this source. The bound below relates the source to the exact log-softmax of a finite row, `y_i = (x_i - μ) - ln Σ_j exp(x_j - μ)`. It uses three facts:

- the proved `fp32_exp_approx_finite_accuracy`: relative error `2^-20`;
- the proved `fp32_log_approx_finite_accuracy`: relative error `2^-21`, no additive term;
- one rounding `u = 2^-24` per strict operation.

1. **Row sum.** The #238 derivation is unchanged: `M = μ` exactly, and the computed `S` has relative error at most `D = 3.844e-5` against `Σ exp(x_j - M)`. `D` comes from 17 exponentials and 360 roundings per path, `u · ln(width)` for the telescoped subtractions, and the flushes. The exact sum lies in `[1, width]`.
2. **Logarithm.** `|ln S_hat - ln S| <= -ln(1 - D)`. The declared log adds `2^-21 |ln S_hat| <= 2^-21 (ln(width) + ln(1 + D))`. Together: `|L - ln S| <= λ = 4.458e-5`.
3. **Output.** Write `z = M - x_i >= 0` and `ℓ = ln S >= 0`, so that `|y_i| = z + ℓ`. The subtraction `d = x_i - M` errs by at most `u z <= u |y_i|`. The subtraction `d - L` adds `u |d - L|`. A subnormal result adds at most `2^-150`.

For every finite row whose shifted values `x_i - M` round to finite numbers, and for every element:

`|Y_i - y_i| <= 1.19e-7 · |y_i| + 4.46e-5`

([workload.bound](workload.py)). The criterion is `atol + rtol · |y_i| >= 1e-4`, so the bound uses at most 45% of it, uniformly and with no premise on the data. The worst case is `y_i = 0`, which needs a single dominant element. At a typical `|y_i| ≈ ln 393216 = 12.9` the criterion is `1.39e-3`, and the bound uses 3.3% of it.

This bound is stated against the exact log-softmax, not against PyTorch. PyTorch's own error is an external premise. The measured agreement below checks it.

[test_logsoftmax_reference.py](../../../../../test/local/test_logsoftmax_reference.py) checks the bound against an 80-digit log-softmax on every finite small family. The original-shape runner checks it at every element against an FP64 `torch.log_softmax` on the device. The bound is a written derivation from the proved scalar bounds. It is not a Rocq theorem about the whole pipeline.

## Independent references

- [workload.oracle](workload.py) is a NumPy trace with NumPy FP32 arithmetic and an exactly rounded FMA. Its exponential and its logarithm (`log_words`) equal the shared exp and log fixture traces word for word.
- oracle.c is a separate C trace for complete original-shape buffers, using SSE scalar arithmetic, libm `fmaf` and `-ffp-contract=off`, with rows in parallel. [oracle.py](oracle.py) builds it and checks it bitwise against the NumPy trace on every small family, 60 cases, before each use.

## Reproduce

Build the proofs and both public compilers with the [reproduction guide](../../../../../docs/REPRODUCTION_GUIDE.md). On a100-host:

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16
python3 extract/build_public.py
python3 extract/build_public.py --backend native
python3 test/local/test_logsoftmax_reference.py
```

Small complete callers, modeled and native on GPU 1, with 64-byte external guards and the normalize stage alone at pointer residues 0, 4 and 12:

```sh
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_logsoftmax/run.py --plan u2 --native \
  --output <out>/native --shapes 3x256x2x16x2,2x512x4x16x2 --label=-small
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_logsoftmax/run.py --plan u2 --native \
  --output <out>/native --shapes 1x6144x16x16x24 --label=-mid
CUDA_VISIBLE_DEVICES=1 compute-sanitizer --tool memcheck --target-processes all --launch-timeout 0 \
  --error-exitcode 99 python3 bench/problems/kernelbench_logsoftmax/run.py --plan u2 --native --smoke \
  --output <out>/sanitized
```

The original-shape runner draws the pinned evaluator's trial input on the host and computes every buffer with the C trace. It writes no tensor to disk. It needs about 40 GiB of device memory and 30 GiB of host memory, and holds `/tmp/kcert-gpu.lock` for every device phase.

```sh
CUDA_VISIBLE_DEVICES=1 OMP_NUM_THREADS=32 <pytorch-python> bench/problems/kernelbench_logsoftmax/experiment.py \
  --output <large-output-directory> --plans u4-n393216x1024 --label trial0 --trial 0 --repetitions 20 --rounds 2 --stage-times
```

## Result

Status: **the optimization target is met.** The registered pipeline wins repeatably at the original shape on GPU 1 over the faster PyTorch baseline, warmed `torch.compile`. It is about 1.048× faster in queued device events and 1.049× in CUDA-graph replay, on both evaluator trial inputs. No compiler, proof or shared-layer file changed.

- KDV revision: `origin/main` at `0adc4ce5`. KernelBench revision `423217d9`, level 1 problem 24.
- Compiler executable SHA-256 `fe66ea49…171c`, build identity `f2632bed…2516`.
- Device: A100 80GB PCIe, physical GPU 1 (`GPU-REDACTED`), torch `2.11.0+cu128`. No other compute process used GPU 1 during the measured runs.
- Strict backend: CUDA 12.3 ptxas, strict FP32 with no flush-to-zero or fast math. No stage's PTX has an `ex2`, `lg2`, `.approx` or `.ftz` operation, and no SASS has a `MUFU`.
- Pipeline identity SHA-256 `1e0bb90e0b5a2478330d84977ee9a2a9f7909909cb2064ba17df08b5a75ab724`. Both runs have this identity, and trial 1 reconstructed and rebuilt it in a separate output directory.

### Selected registered schedule

Plan `u4-n393216x1024` applies only registered passes to the unchanged sources at the tree `(4096, 393216, 16, 16, 24)`. The first five stages use the #238 `u4` schedule. Normalize uses a 1024-thread block.

| Stage | Passes | Launch | Registers | Alone, queued (ms) |
| --- | --- | --- | ---: | ---: |
| partial | `index.narrow_readonly [32]`, `loop.unroll_hint 4`, `loop.map_output_folds_tiled [4096, 256, 6]` static | 24576 × 256 | 40 | 3.792 |
| rowmax_a | `index.narrow_readonly [32]`, `loop.unroll_hint 16`, `loop.map_output_folds_tiled [4096, 64, 1]` static | 4096 × 64 | 48 | 0.028 |
| rowmax_b | `index.narrow_readonly [32]`, `loop.unroll_hint 16`, `loop.map_output_folds [4096, 32]` | 4096 × 32 | 34 | 0.014 |
| sum_a | `index.narrow_readonly [32]`, `loop.unroll_hint 16`, `loop.map_output_folds_tiled [4096, 64, 1]` static | 4096 × 64 | 32 | 0.046 |
| sum_b (with `log`) | `index.narrow_readonly [32]`, `loop.unroll_hint 16`, `loop.map_output_folds [4096, 32]` | 4096 × 32 | 36 | 0.013 |
| normalize | `loop.parallelize [393216, 1024]`, `loop.vectorize 4` | 393216 × 1024 | 26 | 7.569 |

No stage uses spills, local memory or shared memory.

- **partial** reads 6 GiB at 1.70 TB/s.
- **normalize** issues one `LDG.E.128` and one `STG.E.128` per thread, with the original alignment fallback and scalar tail. It moves 12 GiB at 1.70 TB/s.

evidence/selected keeps the stage sources, emissions, replay and build records and SASS.

### Original-shape timing

Each run has 40 interleaved samples per operation and scope (2 rounds of 20, 3 warmups per round). Values are medians in ms.

| Run | Scope | KDSL | Eager | `torch.compile` | Speedup over faster |
| --- | --- | ---: | ---: | ---: | ---: |
| trial 0 | queued device events | **11.434** (11.417–11.464) | 15.831 | 11.978 (11.941–12.020) | **1.0476×** |
| trial 0 | CUDA-graph replay, queued | **11.429** (11.409–11.450) | 15.849 | 11.990 (11.944–12.025) | **1.0490×** |
| trial 0 | device events | 11.455 | 15.886 | 12.220 | 1.0668× |
| trial 0 | CUDA-graph replay | 11.446 | 15.865 | 11.985 | 1.0471× |
| trial 1, independent | queued device events | **11.433** (11.418–11.453) | 15.840 | 11.993 (11.957–12.019) | **1.0489×** |
| trial 1, independent | CUDA-graph replay, queued | **11.426** (11.410–11.447) | 15.835 | 11.992 (11.947–12.057) | **1.0495×** |
| trial 1, independent | device events | 11.455 | 15.889 | 12.147 | 1.0603× |
| trial 1, independent | CUDA-graph replay | 11.442 | 15.856 | 11.996 | 1.0484× |

Ranges are minimum–maximum. In both queued scopes the slowest KDSL sample is faster than the fastest `torch.compile` sample. The non-queued device-event scope includes `torch.compile`'s host dispatch; graph replay removes it.
Trial 0 and trial 1 retain every raw sample, device conditions, validations and plan records. Trial 1 is an independent run: fresh construction, fresh replay, a new build in a new directory and the second evaluator input.

### Correctness gates

| Gate | Evidence |
| --- | --- |
| Original-shape outputs | Both trials compare all 1,610,612,736 outputs and every word of `pm`, `ps`, `q`, `maximum`, `t` and `logsum` with the independent C trace, before and after timing. The maxima match bitwise. The arithmetic words also match bitwise, with NaN compared by class; there are no NaNs. Every output meets the pinned `allclose(atol=rtol=1e-4)` against the actual eager Model in both argument orders. The eager and compiled Models also pass against a freshly recomputed complete KDSL output. After timing, the captured graph replays into a poisoned output and is checked again. |
| Source bound | Against an FP64 `log_softmax` on the device, the largest error is 2.85% (trial 0) and 2.74% (trial 1) of the stated bound `1.19e-7·|y| + 4.46e-5`. The largest absolute errors are 1.31e-6 and 1.26e-6 against FP64, and 1.9e-6 against eager (relative 1.5e-7). |
| Inputs, guards and inactive bytes | Every input word is compared with the host input after each validated launch. Every 4096-byte guard is unchanged. With 7 and 0 active rows, every inactive workspace and output byte keeps its poison pattern (6.48 and 6.49 GB checked). With all rows and 37 fewer active elements, the 148 trailing output bytes are unchanged. |
| Evaluator input | The pinned evaluator protocol: `torch.manual_seed(42)`, trial seeds 734796314 and 576165995, `get_inputs()` on the host. The input SHA-256 values `27768553…9943` and `b257f4e5…7d7d` equal those of the Softmax and Swish studies, which use the same draw. |
| Small complete callers | Modeled and native: 101 complete pipeline callers under the scaled plan `u2`. The trees `(3,256,2,16,2)` and `(2,512,4,16,2)` run all 15 families at 0, 1 and all active rows, plus a partial final row (record). The tree `(1,6144,16,16,24)` has the original steps, lanes and `rows2` and runs four families (record). In every caller the candidate equals the ordered original sources over every byte, and the sources equal the NumPy trace. The maxima match bitwise; arithmetic cells compare NaN by class. The same callers run natively on GPU 1 with 64-byte external guards and match both. Ten callers also run the normalize stage alone at pointer residues 0, 4 and 12. The families are the #238 set: uniform, equal, shifted/scaled, peaked, ±80 offsets, ±3e38, increasing and decreasing ramps, wide range, signed zeros, subnormals, −inf entries with an all −inf row, +inf and NaN. |
| Memory safety | Compute Sanitizer memcheck reports 0 errors on 10 pipeline callers (60 launches) and 15 normalize-stage launches at three pointer residues (record). |
| Replay | Every stage history and the pipeline replay byte-identically in fresh processes, for the small and original-shape sources. |

### Exploration

These are development screens on the trial-0 input, with complete output validation and 20 or 40 queued samples per operation in one process (summary). `torch.compile` measured 11.99–12.00 ms in the same screens. Values are medians in ms.

| Normalize launch (stages 1–5 `u4`) | Operator | normalize |
| --- | ---: | ---: |
| `3145728 × 128` (the #238 selection) | 11.505–11.508 | 7.638–7.641 |
| `6291456 × 64` | 11.512 | 7.646 |
| `1572864 × 256` | 11.490–11.498 | 7.628 |
| `786432 × 512` | 11.457–11.463 | 7.602 |
| **`393216 × 1024`** | **11.431** | **7.569–7.570** |
| `1572864 × 128` (two packets per thread) | 11.604 | 7.731 |
| `196608 × 1024` (two packets per thread) | 11.591 | 7.720 |
| `27648 × 256` (grid-stride) | 11.858 | 7.975 |
| `393216 × 1024` with partial block 128 / unroll 8 | 11.444 / 11.446 | 7.571 / 7.572 |

- With #238's `3145728 × 128` normalize launch, the whole pipeline is 1.042× faster than `torch.compile`. The exp-free LogSoftmax normalize is a plain copy-shaped kernel, and it gains from larger blocks: 1024 threads take 0.07 ms less.
- The first full trial-0 run with `u4` passed every check except one, `allclose_vs_kdsl_output`. That check compared PyTorch's output with a KDSL output whose final 37 elements were still poisoned by the inactive-tail check. The runner now recomputes and re-checks the complete KDSL output before that comparison. The same comparison in the #238 runner passes only because Softmax values are within `atol` of the small poison value.

### Boundaries

- Each stage is an exact registered refinement of its own source, and `SourcePipeline` composes the six stages over complete caller memory. The host enqueues the six verified launches in order on one stream.
- The relation to the exact log-softmax is the uniform source bound above. It covers every finite row whose shifted values are finite, with no other premise on the data. Rows with NaN or infinities follow PyTorch's classes, which the small families check. Agreement with PyTorch's own result is finite evidence plus PyTorch's external accuracy premise.
- The bound is a written derivation from the proved exponential and logarithm bounds. It is checked against 80-digit arithmetic on small rows and at every element of both original-shape inputs. It is not a Rocq theorem about the whole pipeline.
- The small callers use the scaled plan `u2`. The selected original-shape launch is validated by the complete original-shape checks, not by the sanitizer.
- Parser, printer, backend, ABI, driver and device correspondence remain external premises.
- Clocks were not fixed. The margin holds on this device, shape and toolchain.
