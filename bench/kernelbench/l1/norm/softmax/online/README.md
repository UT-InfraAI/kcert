# KernelBench FP32 Softmax: online-partials pipeline

This study tracks [issue #238](https://github.com/ut-infraai/kcert/issues/238), part of [campaign #234](https://github.com/ut-infraai/kcert/issues/234).
The pinned upstream model computes `torch.softmax(x, dim=1)` on a contiguous FP32 `[4096, 393216]` tensor from `torch.rand`: 6 GiB in and 6 GiB out.
The pinned evaluator compares FP32 outputs with `torch.allclose(atol=1e-4, rtol=1e-4)`.
The earlier staged, flat and guarded records of this package ([README](../README.md)) are unchanged.

## Byte plan

The operator is memory-bound, so the plan starts from bytes moved.

- A three-pass softmax (max, sum of exp, normalize) reads the input three times and writes it once: 24 GiB, about 15 ms at the 1.69–1.70 TB/s this A100 reaches.
- Warmed `torch.compile` emits one Triton kernel, `triton_red_fused__softmax_exp_prepare_softmax_online_sub_0`, with one program per row. Its first loop keeps an online max and sum (`prepare_softmax_online`, loads hinted `evict_last`); its second loop re-reads the row, recomputes `exp(x - max)` and stores the quotient (`evict_first`). That is two reads and one write, 18 GiB, in about 12.1 ms (1.6 TB/s). The generated code and the read/copy calibration are retained.
- A KDSL stage cannot keep a row on chip between stages. Each 1.5 MiB row is too large for one block, and with hundreds of rows in flight the second read misses the 40 MB L2. So 18 GiB is also the floor here, and the source must reach it: one input read that yields both the maximum and the sum of exponentials, then one read-and-write normalize pass.
- At the measured plain-read (3.81 ms) and copy (7.60–7.68 ms) rates, 18 GiB takes about 11.4 ms. The partials add about 120 MiB of traffic (two 24 MiB arrays written once and read at most twice), about 0.07 ms.

The online partial pass needs one exponential per element plus one rescale per step. The declared `fp32-exp-approx/v1` graph (#343) keeps that within the memory time. The strict `fp32-exp-software/v2` exponential of the earlier sources does not.

## Source algorithm `online-partials-approx/v1`

[workload.py](workload.py) generates six ordinary KDSL sources for any tree `(rows, width, steps, lanes, rows2)`.
Each row is a row-major `[steps, columns]` block, `columns = width / steps`, split into `packets = columns / lanes` packets of `lanes` adjacent columns; `width2 = packets / rows2`.
At the original shape the tree is `(4096, 393216, 16, 16, 24)`: 1536 packets of 16 columns per row, `width2 = 64`.
`exp` is `math.exp {kcert.arithmetic = "fp32-exp-approx/v1"}` throughout.

| Stage | Computation |
| --- | --- |
| 1 `partial` | For every packet, a two-carry fold over increasing steps from `m = -inf`, `s = +0`. Per step: `m' = max(m, x_0, ..., x_15)` by the ordered max below; `f = (m' <= m) ? 1 : exp(m - m')`; `s' = ((s * f) + t_0) + ... + t_15` with `t_l = (x_l <= -inf) ? +0 : exp(x_l - m')`. Stores `pm` and `ps`. |
| 2 `rowmax_a` | The 1536 maxima of a row viewed as `[24, 64]`: one ordered max fold per column over increasing rows (`q`). |
| 3 `rowmax_b` | One ordered max fold of the 64 values of each row: `M`. |
| 4 `sum_a` | The same `[24, 64]` view: `acc + ps_j * exp(pm_j - M)` from `+0` over increasing rows (`t`). |
| 5 `sum_b` | One increasing fold of the 64 values of each row from `+0`, then the strict division `inverse = 1 / S`. |
| 6 `normalize` | `y[i] = exp(x[i] - M[r]) * inverse[r]`, `r = i / 393216`, for every active `i`. |

- The ordered max is `gt = x > acc; ordered = gt ? x : acc; next = isnan(x) ? x : ordered`: the first strictly greater value, else the latest NaN. Every max buffer is an exact input word.
- The rescale `f` is 1 by selection when the maximum does not grow, so equal maxima add no error; `t_l` is `+0` by selection for `x_l = -inf`, which avoids `exp(-inf - (-inf))` while the running maximum is still `-inf`.
- Every addition, subtraction, multiplication and division is one nearest-even FP32 operation fixed by the source. No pass changes an operation order, and no fast-math flag is used.
- The six stages form one `runtime.compiler.pipeline.SourcePipeline` over the shared caller `x, pm, ps, q, maximum, t, inverse, y, rows, count`. The operator passes `rows = 4096` and `count = 4096 · 393216`. Readable views are fully initialized; every written view is separated from every other view of its stage. Only the stage-1 view of `x` is declared 16-byte aligned; every other view, including the normalize input and output, needs four bytes, and the vector transport keeps its alignment fallback and scalar tail.

### Special values

The source reproduces PyTorch's classes without a special case. A row with a NaN or `+inf` gives NaN everywhere: the NaN propagates through the max and the sums, and `+inf - +inf` is NaN. An all `-inf` row has `M = -inf` and gives NaN everywhere, from `exp(-inf - (-inf))` in stage 6. A row with some `-inf` entries and a finite maximum gives `+0` at those entries. [The local test](../../../../../../test/local/test_softmax_online_reference.py) checks these classes. The small-caller checks compare every family with the traces bit for bit.

## Numerical policy

All KDSL stages are exact refinements of this source. The bound below relates the source to the exact softmax `y_i = exp(x_i - μ) / Σ_j exp(x_j - μ)` of a finite row.
It uses only the proved `fp32_exp_approx_finite_accuracy` (relative error `ε = 2^-20` on `[-87, 88.72)`, `+0` below `-87` where `exp < 2^-125`) and one rounding `u = 2^-24` per strict operation.

1. **Exact maxima.** Every max is a selection, so `M` is the exact row maximum and every argument `x - m'`, `m - m'` and `pm - M` is `<= 0`. Every exponential lies in `[0, 1]`, every partial sum is at most `width`, and `S >= 1`.
2. **Exponential and rounding count.** A term reaches `S` through its own exponential, at most `steps - 1 = 15` stage-1 rescales (only steps whose maximum grows), and one stage-4 rescale: `K = steps + 1 = 17` exponentials. Its roundings are at most 15 rescale products, 1 stage-4 product, `lanes · steps = 256` stage-1 additions, `rows2 = 24` stage-4 additions and `width2 = 64` stage-5 additions: `A = 360`. All terms are nonnegative, so `γ = (1 + ε)^K (1 + u)^A - 1 = 3.77e-5` bounds the relative error of these factors in `S`.
3. **Subtraction roundings telescope.** Each computed argument is `d (1 + δ)`, `|δ| <= u`. Along a term's path the exact arguments are nonpositive and sum to `x_i - M`, so the term carries at most `exp(u (M - x_i))`. With softmax weights `p_i`, `Σ p_i (M - x_i) = H(p) - ln Σ exp(x_j - M) <= ln(width) = 12.88`, so these roundings add at most `1.00001 · u · ln(width) = 7.7e-7` to the relative error of `S`. Flushes below the `-87` threshold (a term, a stage-1 carry or a stage-4 partial) and subnormal products change `S` by less than `3 · width · 2^-125` in total.
4. **Output.** `inverse` rounds once and `y` adds one exponential (`ε`), one product and the subtraction `exp(u (M - x_i))`, whose absolute effect is at most `u · max_z z e^{-z} = u / e` because `S >= 1`.

Together, for every finite row and every element:

`|Y_i - y_i| <= 3.96e-5 · y_i + 2.2e-8`

([workload.bound](workload.py)). Since `y_i <= 1`, this uses less than 40% of the criterion `atol + rtol · |y_i|`, uniformly, with no premise on the data.

**Rocq theorems (#418).** [NumericalPolicy.v](../../../../../../src/policies/kernelbench_softmax/online/NumericalPolicy.v) proves the bound: `softmax_online_bound` states that for every row of 393216 finite FP32 words, every output of the six-stage source at the tree `(16, 16, 24, 64)` is finite and satisfies `|Y_i - y_i| <= 3.95e-5 · y_i + 2.2e-8`, which implies the written bound. It depends only on the four reviewed real-number foundations of `ci/floating_foundation_policy.json`.

- The source is the Rocq function `softmax_output`, which mirrors the six stages operation by operation: the same strict FP32 `floating_compute_binary` additions, subtractions, products and division, the same `floating_compute_compare` comparisons and selections, and the declared `fp32_exp_approx` graph, in the source order.
- `softmax_binary_source`, `softmax_exp_source`, `softmax_compare_source` and `softmax_select_source` prove that on valid words each of these operations is exactly the source evaluation `eval_floating` of the decoded operation (`arith.addf/subf/mulf/divf`, `math.exp {kcert.arithmetic = "fp32-exp-approx/v1"}`, `arith.cmpf`, `arith.select`).
- [NumericalPolicyCases.v](../../../../../../src/policies/kernelbench_softmax/online/NumericalPolicyCases.v), generated by policy_cases.py, checks by `vm_compute` that the model returns the NumPy trace's words on all 15 families of two small trees, including `±inf`, NaN, signed zeros and subnormals.
- [SourceExecution.v](../../../../../../src/policies/kernelbench_softmax/online/SourceExecution.v) proves `softmax_source_word`. The FP32 word in output allocation 7 at `row * 393216 + i` equals `softmax_output 16 16 24 64` on that row of the original input allocation. The proof follows both packet carries, the strided maxima and sums, the reciprocal and the final store through the evaluator's byte memory.
- [SourceLaunchAccuracy.v](../../../../../../src/policies/kernelbench_softmax/online/SourceLaunchAccuracy.v) proves `softmax_pipeline_accuracy` for every successful admitted candidate pipeline outcome with the original six decoded bodies and caller bindings. For `0 ≤ active_rows ≤ 4096`, the caller can read four initialized bytes for each element of every active finite FP32 row. Their decoded value is finite and satisfies the bound above. Only the row under consideration has to be finite. The [source regression](../../../../../../test/local/check_softmax_source_execution.py) takes the shipped MLIR through intake and the Rocq decoder and checks the full bodies, parameter IDs and shared caller bindings.

The proof follows steps 1–4 with two refinements. First, an addition of two FP32 words has no absolute error term, because a sum below `2^-125` is exact; the first addition of each fold to `+0` is exact too. A path therefore has `K = 17` exponentials and `A = 358` roundings. Second, the subtraction factors are averaged by convexity of `exp`: `Σ exp((1-u) d_i) <= W^u Σ exp(d_i)` and `Σ exp((1+u) d_i) >= W^-u Σ exp(d_i)` when the row maximum attains `d = 0`, with `W = 393216 <= e^13`. The reusable steps are in `spec/numerics`: `PolicySums` (finite sums and `γ_n` factors), `PolicyOperations` (one strict operation each), `PolicySelection` (exact ordered maxima), `PolicyTelescoping` (the averaged subtraction factors) and `PolicyBracket` (relative-error accumulation for nonnegative sums and trees). The rest is the budget for PyTorch's own error, an external premise checked by the measured agreement below. [test_softmax_online_reference.py](../../../../../../test/local/test_softmax_online_reference.py) checks the bound against an 80-digit softmax on every finite small family. The original-shape runner checks it at every element against an FP64 softmax on the device.

**Every tree.** [numerics/online/OnlineSoftmax.v](../../../../../../src/numerics/online/OnlineSoftmax.v) restates this model for every tree and proves `online_softmax_bound`: at the original tree the bound is `3.9401e-5 · y_i + 2.1929e-8`, again within the written policy. [PassBridge.v](../../../../../../src/policies/kernelbench_softmax/online/PassBridge.v) proves that `softmax_output` above is that model.

## From the three-pass reference: `loop.online_softmax`

The plain three-pass softmax (`rowmax`, `rowsum` with `1 / S`, `normalize`; [three_pass.py](three_pass.py), `three-pass-softmax/v1`) reaches this pipeline through the numerical source pass `loop.online_softmax` (online_pass.py, [numerics/registry/OnlineSoftmaxRegisteredPass.v](../../../../../../src/numerics/registry/OnlineSoftmaxRegisteredPass.v), [numerics/online/README.md](../../../../../../src/numerics/online/README.md)). The request is the packet and step split `[steps, lanes, rows2]`; at the original shape `[16, 16, 24]` gives exactly the six sources above. The candidate is accepted under policy `fp32-online-softmax/v1`: `online_softmax_pass_refines` bounds both forms against the exact softmax (`3.9401e-5 y + 2.1929e-8` for this pipeline, `2.4003e-2 y + 2.2454e-8` for the serial reference with `fp32-exp-approx/v1`), proves the candidate's envelope inside the reference's, and bounds the two outputs within the sum of the envelopes. The reference may declare `fp32-exp-approx/v1` or `fp32-exp-software/v2`; the candidate always uses the approximate graph, whose error is inside either reference's envelope.

```sh
python3 bench/problems/kernelbench_softmax/online/run.py --three-pass fp32-exp-approx/v1 --output outputs/softmax-1061/model
python3 -m unittest discover -s test/local -p test_online_softmax_pass.py
```

`run.py --three-pass` also builds the reference as an exact `SourcePipeline`, checks it against its NumPy trace over every caller byte, and checks both forms against the proved budgets with a 50-digit softmax on every complete finite row, and their output classes on every non-finite row. `experiment.py --three-pass` does the same construction at the original shape and checks the device outputs against the proved budget; the GH200 manifest runs it.

The original-shape A100 run from the three-pass approximate-exp reference passed the pinned PyTorch
accuracy gate in both directions. It checked all 1,610,612,736 outputs per seed against FP64 and
matched every output word from the independent C trace. The approximate-exp and software-exp
rewrites and the direct online control produced the same pipeline identity. The hardware trials
used the approximate-exp reference. A100 acceptance record

| Evaluator seed | Maximum absolute error vs FP64 | Maximum error / proved allowance |
| --- | ---: | ---: |
| 734796314 | 2.0630e-12 | 9.3403e-5 |
| 576165995 | 1.9501e-12 | 8.8291e-5 |

Reproduce both trials on the pinned A100 with `experiment.py --three-pass fp32-exp-approx/v1 --plans u4
--repetitions 5 --rounds 2 --output DIR`, once with `--trial 0 --label three-pass-trial0` and once
with `--trial 1 --label three-pass-trial1`.

## Independent references

- [workload.oracle](workload.py) is a NumPy trace with NumPy FP32 arithmetic and an exactly rounded FMA (float64 product plus TwoSum, with the tie decided by the residual). Its exponential equals the shared approximate fixtures word for word.
- oracle.c is a separate C trace for complete original-shape buffers (SSE scalar arithmetic, libm `fmaf`, `-ffp-contract=off`, rows in parallel). [oracle.py](oracle.py) builds it and checks it bitwise against the NumPy trace on every small family before each use.

## Reproduce

Build the proofs and both public compilers with the [reproduction guide](../../../../../../docs/REPRODUCTION_GUIDE.md). On a100-host:

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16
python3 extract/build_public.py
python3 extract/build_public.py --backend native
python3 -m unittest discover -s test/local -p test_softmax_online_reference.py
```

Small complete callers (modeled, then native on GPU 1 with 64-byte external guards and the normalize stage alone at pointer residues 0, 4 and 12):

```sh
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_softmax/online/run.py --plan u2 --native \
  --output outputs/softmax-238/native --shapes 3x256x2x16x2,2x512x4x16x2 --label=-small
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_softmax/online/run.py --plan u2 --native \
  --output outputs/softmax-238/native --shapes 1x6144x16x16x24 --label=-mid
CUDA_VISIBLE_DEVICES=1 compute-sanitizer --tool memcheck --target-processes all --launch-timeout 0 \
  --error-exitcode 99 python3 bench/problems/kernelbench_softmax/online/run.py --plan u2 --native --smoke \
  --output outputs/softmax-238/sanitized
```

The original-shape runner draws the pinned evaluator's trial input on the host (`torch.manual_seed(42)`, trial seeds, `get_inputs()`), computes every buffer with the C trace and writes no tensor to disk. It needs about 40 GiB of device memory and 30 GiB of host memory, and holds `/tmp/kcert-gpu.lock` for every device phase.

```sh
CUDA_VISIBLE_DEVICES=1 OMP_NUM_THREADS=32 <pytorch-python> bench/problems/kernelbench_softmax/online/experiment.py \
  --output <large-output-directory> --plans u4 --label trial0 --trial 0 --repetitions 20 --rounds 2 --stage-times
```

## Result

Status: **the optimization target is met.** The registered pipeline wins repeatably at the original shape on GPU 1 over the faster PyTorch baseline, warmed `torch.compile`. It is about 1.056× faster in queued device events and in CUDA-graph replay, on both evaluator trial inputs. No compiler, proof or shared-layer file changed.

- KDV revision: `origin/main` at `b99b2ed3`. KernelBench revision `423217d9`, level 1 problem 23.
- Compiler executable SHA-256 `a868e914…a527`, build identity `bc5f60a5…47cc`.
- Device: A100 80GB PCIe, physical GPU 1 (`GPU-REDACTED`), torch `2.11.0+cu128`. No other compute process used GPU 1 during the measured runs.
- Strict backend: CUDA 12.3 ptxas, strict FP32 with no flush-to-zero or fast math. The PTX has no `ex2`, `.approx` or `.ftz` operation, and the SASS has no `MUFU`.
- Pipeline identity SHA-256 `6c27e747977d21cffcb79635d4f2784cd4157d0e3a16b524b0d9b5e6bc001cc2`, identical in both runs.

### Selected registered schedule

Plan `u4` applies only registered passes to the unchanged sources at the tree `(4096, 393216, 16, 16, 24)`:

| Stage | Passes | Launch | Registers | Alone, queued (ms) |
| --- | --- | --- | ---: | ---: |
| partial | `index.narrow_readonly [32]`, `loop.unroll_hint 4`, `loop.map_output_folds_tiled [4096, 256, 6]` static | 24576 × 256 | 40 | 3.791 |
| rowmax_a | `index.narrow_readonly [32]`, `loop.unroll_hint 16`, `loop.map_output_folds_tiled [4096, 64, 1]` static | 4096 × 64 | 48 | 0.028 |
| rowmax_b | `index.narrow_readonly [32]`, `loop.unroll_hint 16`, `loop.map_output_folds [4096, 32]` | 4096 × 32 | 34 | 0.014 |
| sum_a | `index.narrow_readonly [32]`, `loop.unroll_hint 16`, `loop.map_output_folds_tiled [4096, 64, 1]` static | 4096 × 64 | 32 | 0.047 |
| sum_b | `index.narrow_readonly [32]`, `loop.unroll_hint 16`, `loop.map_output_folds [4096, 32]` | 4096 × 32 | 36 | 0.013 |
| normalize | `loop.parallelize [3145728, 128]`, `loop.vectorize 4` | 3145728 × 128 | 27 | 7.563 |

No stage uses spills, local memory or shared memory.

- **partial** issues four `LDG.E.128` loads per owner step (64 contiguous bytes), 16 per unrolled iteration. It reads 6 GiB at 1.70 TB/s, slightly faster than PyTorch's own `amax` (3.90 ms).
- **normalize** issues one `LDG.E.128` and one `STG.E.128` per thread, with the original alignment fallback and scalar tail. It moves 12 GiB at 1.70 TB/s, as fast as the best copy kernel measured on this device (7.60 ms).

evidence/selected keeps the stage sources, emissions, replay and build records and SASS.

### Original-shape timing

Each run has 40 interleaved samples per operation and scope (2 rounds of 20, 3 warmups per round). Values are medians in ms.

| Run | Scope | KDSL | Eager | `torch.compile` | Speedup over faster |
| --- | --- | ---: | ---: | ---: | ---: |
| trial 0 | queued device events | **11.419** (11.403–11.439) | 15.930 | 12.063 (12.027–13.978) | **1.0564×** |
| trial 0 | CUDA-graph replay, queued | **11.416** (11.395–11.433) | 15.932 | 12.057 (12.025–12.087) | **1.0562×** |
| trial 0 | device events | 11.461 | 16.002 | 12.365 | 1.0789× |
| trial 0 | CUDA-graph replay | 11.438 | 15.940 | 12.057 | 1.0541× |
| trial 1, independent | queued device events | **11.421** (11.400–11.435) | 15.938 | 12.064 (11.995–12.094) | **1.0563×** |
| trial 1, independent | CUDA-graph replay, queued | **11.416** (11.398–11.435) | 15.930 | 12.054 (12.026–12.101) | **1.0559×** |
| trial 1, independent | device events | 11.476 | 16.008 | 12.388 | 1.0794× |
| trial 1, independent | CUDA-graph replay | 11.454 | 15.941 | 12.062 | 1.0531× |

Ranges are minimum–maximum. In both queued scopes the slowest KDSL sample is faster than the fastest `torch.compile` sample. The non-queued device-event scope includes `torch.compile`'s host dispatch; graph replay removes it.
Trial 0 and trial 1 retain every raw sample, device conditions, validations and plan records. Trial 1 is an independent run: fresh construction, fresh replay, a new build and the second evaluator input.

### Correctness gates

| Gate | Evidence |
| --- | --- |
| Original-shape outputs | Both trials compare all 1,610,612,736 outputs and every word of `pm`, `ps`, `q`, `maximum`, `t` and `inverse` with the independent C trace, before and after timing. The maxima match bitwise; arithmetic words match bitwise, with NaN compared by class (there are none). Every output meets the pinned `allclose(atol=rtol=1e-4)` against the actual eager Model in both argument orders. The eager and compiled Models also pass against the KDSL output. After timing, the captured graph replays into a poisoned output and is checked again. |
| Source bound | Against an FP64 softmax on the device, the largest error is 9.3e-5 (trial 0) and 8.8e-5 (trial 1) of the stated bound `3.96e-5·y + 2.2e-8`. The largest relative errors are 6.2e-7 against FP64 and 7.0e-7 against eager; the largest absolute difference from eager is 2.3e-12. |
| Inputs, guards and inactive bytes | Every input word is compared with the host input after each validated launch. Every 4096-byte guard is unchanged. With 7 and 0 active rows, every inactive workspace and output byte keeps its poison pattern (6.48 and 6.49 GB checked). With all rows and 37 fewer active elements, the 148 trailing output bytes are unchanged. |
| Evaluator input | The pinned evaluator protocol (`torch.manual_seed(42)`, trial seeds 734796314 and 576165995, `get_inputs()` on the host). The input SHA-256 values `27768553…9943` and `b257f4e5…7d7d` equal those of the Swish study, which uses the same draw. |
| Small complete callers | Modeled and native: 101 complete pipeline callers. The trees `(3,256,2,16,2)` and `(2,512,4,16,2)` (record) run all 15 families at 0, 1 and all active rows plus a partial final row. The tree `(1,6144,16,16,24)` (record) has the original steps, lanes and `rows2` and runs four families. In each one the candidate equals the ordered original sources over every byte, and the sources equal the NumPy trace. Maxima match bitwise; arithmetic cells compare NaN by class. The same callers run natively on GPU 1 with 64-byte external guards and match both. Ten callers of the first two trees also run the normalize stage alone at pointer residues 0, 4 and 12. The families are uniform, equal, shifted/scaled, peaked, ±80 offsets, ±3e38, increasing and decreasing ramps, wide range, signed zeros, subnormals, −inf entries with an all −inf row, +inf and NaN. Earlier-tree checks (3×64, wide) add 101 modeled callers at `(32,4,…)` and `(8,4,3)` trees, with the earlier 16-byte normalize contract. |
| Memory safety | Compute Sanitizer memcheck reports 0 errors on 10 pipeline callers (60 launches) and 15 normalize-stage launches at three pointer residues (record). |
| Replay | Every stage history and the pipeline replay byte-identically in fresh processes, for the small and original-shape sources. |

### Exploration and losing trials

Development screens of registered plans on a device-generated `torch.rand` input (queued events, 9 samples each, one process; summary). Values are medians in ms. `torch.compile` measured 12.06–12.08 ms in the same screens.

| Tree `(steps, lanes, rows2)` / plan | Operator | partial | 4 small stages | normalize |
| --- | ---: | ---: | ---: | ---: |
| `(32, 4, 48)` `u0` | 11.993 | 4.146 | 0.13 | 7.727 |
| `(32, 4, 48)` `u4` | 11.831 | 4.000 | 0.13 | 7.731 |
| `(32, 4, 48)` `u8`, `u16`, `u8-b128` | 11.81–11.82 | 3.96–3.98 | 0.13 | 7.73 |
| `(32, 4, 48)` `u8`, normalize `1572864×256`, `3145728×128`, `786432×256` | 11.708, 11.691, 11.818 | 3.97–3.99 | 0.13 | 7.58–7.73 |
| `(16, 8, 48)` `u4`, `u8` | 11.86 | 4.00–4.02 | 0.13 | 7.73 |
| `(8, 16, 48)` `u4`/`u8`, normalize `3145728×128` | 11.590 | 3.86 | 0.13 | 7.58 |
| `(8, 16, 48)` `u4`, blocks 128 / 512 | 11.601 / 11.617 | 3.88 / 3.90 | 0.13 | 7.58 |
| `(4, 32, 48)` `u4` | 11.801 | 4.081 | 0.13 | 7.59 |
| `(16, 16, 24)` `u2`, `u8`, `u16` | 11.492, 11.506, 11.620 | 3.82, 3.83, 3.98 | 0.075 | 7.59 |
| `(16, 16, 24)` `u4`, block 128 | 11.490 | 3.813 | 0.075 | 7.59 |
| `(16, 16, 12)` / `(16, 16, 48)` `u4` | 11.486 / 11.466 | 3.797 | 0.085 / 0.068 | 7.59 |
| **`(16, 16, 24)` `u4`** | **11.472** | **3.799** | **0.074** | **7.587** |

- Wider packets read more contiguous bytes per owner step and halve the partials. Sixteen lanes was the best width; thirty-two lanes over four steps lost.
- The normalize stage reaches copy speed with one four-lane packet per thread. Two packets per thread (grid 1572864 × 128) lost 0.15 ms.
- A first complete trial-0 run declared the normalize views of `x` and `y` 16-byte aligned (pipeline `b2ffeeff…bb52`). It passed the same checks and measured 11.440 ms queued and 11.436 ms in graph replay, against 12.063 and 12.060 ms (record). The selected sources declare four bytes there instead, so the stage also accepts displaced pointers (residues 4 and 12 in the small checks). The fallback costs nothing measurable.
- `(16, 16, 48)` is within noise of the selected `(16, 16, 24)`. The selected tree has the smaller path count among the fastest ones.
- An explicitly unverified hand-written CUDA prototype of the same byte plan (scalar `fmaxf`, one block per row for the combine) took about 11.85 ms (log). It motivated the source and is not compiler output.

Two fusion attempts did not reach a registered candidate. They were not timed:

- A lazy `scf.if` rescale admits and maps, but `index.narrow_readonly` and `loop.unroll_hint` refuse its fold with `unproved-premise`.
- A two-fold combine stage (local max, then rescaled sum) admits and maps, but its native observation is `unsupported-arithmetic-observation/v1`.

The four small stages take 0.10 ms together, so neither attempt was needed.

### Boundaries

- Each stage is an exact registered refinement of its own source, and `SourcePipeline` composes the six stages over complete caller memory. The host enqueues the six verified launches in order on one stream.
- The relation to the exact softmax is the uniform source bound above. It covers every finite row with no premise on the data. Rows with NaN or infinities follow PyTorch's classes, which the small families check. Agreement with PyTorch's own result is finite evidence plus its external accuracy premise.
- The bound is the Rocq theorem `softmax_online_bound` (#418) about the operation-by-operation model `softmax_output` of the six sources. Each model operation is proved equal to the source evaluation of the decoded operation, and the model equals the NumPy trace on every small family. Theorem `softmax_pipeline_accuracy` carries the bound through the six decoded stages to the caller's output allocation. The bound is also checked against 80-digit arithmetic on small rows and at every element of both original-shape inputs.
- Parser, printer, backend, ABI, driver and device correspondence remain external premises.
- Sanitizer coverage is bounded to small callers. The complete comparisons above check the original-shape runs.
- Clocks were not fixed. The margin holds on this device, shape and toolchain.
