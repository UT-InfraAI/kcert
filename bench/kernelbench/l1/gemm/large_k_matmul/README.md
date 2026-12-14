# KernelBench L1 #6: FP32 GEMM with large K

**Status: parity (#425), 0.972–0.977x in the queued and graph scopes on two seeds, with the ceiling shown below.** The registered split-K source pipeline replaces the strict order, which ran at 0.20x. Its numerical policy is proved for every finite input. This package is part of the [KernelBench campaign](https://github.com/ut-infraai/kcert/issues/264). The shared CPU workflow is in [`kernelbench_gemm_preload`](../gemm_preload/README.md).

- **Expression:** `torch.matmul(A, B)` with `A = torch.rand(256, 524288)` and `B = torch.rand(524288, 256)`, in FP32.
- **Upstream:** `upstream/6_Matmul_with_large_K_dimension_.py`, at KernelBench `423217d9`. The SHA-256 is `18287323c43d000af0eaf384d8e142424182fb48e17cc317fc7009bb345bd7b0`.
- **Source:** the ordered GEMM template, `Shape(256, 256, 524288)`. Each output starts at +0 and receives one nearest-even `math.fma` for each increasing K.
- **Contract:** arbitrary initialized FP32 words in A and B, and a write-only C that is separated from A and B. The row count is `0..256`, the K count is `0..524288`, and there are 256 columns.

## CPU results

- **Intake and replay:** pass for `full/` and the 2x3x5 fixture. The unscheduled emission replays identically in a fresh process.
- **Modeled callers:** 16 complete fixture callers equal an independent libm `fmaf` chain on every byte.

**Numerics.** The strict order meets `atol = rtol = 1e-4` against a CPU FP64 product at every one of the 65,536 outputs. The margin is thin. The bound is `1e-4 + 1e-4·|candidate|`, which is about 13.1 at these outputs (about 131,000).

| Inputs | Max abs error | Ratio to bound | Mean abs error |
|---|---:|---:|---:|
| seed 731 | 11.0 | 0.840 | 5.53 |
| evaluator trial 734796314 | 10.4 | 0.796 | 5.53 |
| evaluator trial 576165995 | 10.9 | 0.828 | 5.52 |
| evaluator trial 2197670066 | 10.7 | 0.813 | 5.53 |
| evaluator trial 839703249 | 10.9 | 0.836 | 5.54 |
| evaluator trial 2584932063 | 10.5 | 0.801 | 5.52 |

The mean error is half of the maximum. So the error is a systematic drift of the long chain, not a random walk. The evaluator compares with the Model, not with FP64. Against the actual Model the ratios are the same within 0.001 (see "GPU results").

## Candidate schedules

These schedules use `contraction.ordered_fp32_tiles` on current main. Each one was constructed, replayed fresh and built to a cubin on the CPU (`evidence/candidates.json.gz`); the GPU sweep is under "GPU results".

| Tile `[BM,BN,BK,WM,WN,LM,blocks]` | Grid x block | Regs | Static smem |
|---|---|---:|---:|
| `[16,32,16,16,32,4,8]` | 128 x 32 | 108 | 6,656 B |
| `[32,32,16,16,32,4,8]` | 64 x 64 | 105 | 8,704 B |
| `[32,64,8,32,64,4,4]` | 32 x 32 | 155 | 6,400 B |
| `[16,32,32,16,32,4,8]` (package `TILE`, best in the sweep) | 128 x 32 | 130 | 13,312 B |
| `[64,128,8,32,64,4,3]` (#1/#2 tile) | 8 x 128 | 137 | 12,544 B |

The pass requires 4x4 or larger outputs per thread. So the 65,536 outputs give no more than 4,096 threads: 128 warps for 108 SMs. Each thread runs 524,288 dependent K steps. Under the strict order this is the parallelism limit, and no tile parameter can change it.

**Actual cuBLAS kernel.** Eager and `torch.compile` both run only `ampere_sgemm_128x32_sliced1x4_nn`, with no split-K reduction. The sliced kernel splits K four ways inside each CTA, so it is not the k-ascending chain. It differs from the strict source in all 65,536 words.

## Split-K pipeline (#425)

### Source

`split.py` declares a fixed split of K into `S = 512` slices of `KS = 1024`. It uses two ordinary sources, each admitted unchanged:

1. **`partials`.** This is the tiled-GEMM template with a batched A and a batched B ([docs](../../../../../docs/ORDERED_TILE_GEMM.md#operand-layouts-411)).
   - Workspace row `r = q*256 + i` of `W [S*256, 256]` is slice `q` of output row `i`.
   - It reads `A[(r/256)*KS + (r mod 256)*K + k]` and `B[(r/256)*KS*256 + k*256 + c]`, a k-ascending FMA chain from +0 over `k < KS`.
2. **`reduce`.** This is an ordered output fold: `C[i, c] = (((+0 + W[0,i,c]) + W[1,i,c]) + ...) + W[S-1,i,c]`.

Every output is a fixed function of the inputs. It is a different FP32 function from the strict chain, so it has a numerical policy.

### Numerical policy

`NumericalPolicy.v` mirrors the two stages operation by operation (`split_output`). `split_slice_source` proves that each slice is the chain `gt_chain` that the tiled pass publishes for its workspace row. The library is `spec/numerics/PolicyChains.v`: signed FMA chains and FP32 addition folds, built on #418.

- **`split_bound`.** This holds for every finite input with `T = sum |a_k b_k| <= 2^120`, which excludes overflow, and needs no sign premise:
  `|C - sum a_k b_k| <= ((1+u)^(S+KS) - 1)*T + S*KS*(1+u)^(S+KS)*2^-150`.
- **`split_original_bound`** (`S = 512`, `KS = 1024`): `|C - exact| <= 3/32765 * T + 2^-130`. Here `3/32765 < 9.16e-5`.
- **`split_original_nonnegative`.** With non-negative words, `T = |exact|`, so the output meets `atol = rtol = 1e-4` against the exact product.
  - `torch.rand` gives such words.
  - The v1 contract cannot state a sign premise. So the sign is a property of the pinned inputs, and the theorem says so.
  - The criterion compares with the Model (cuBLAS), not with the exact product. That agreement is measured: the largest ratio to the bound is 0.016 (below).

Each output path has at most `KS + S = 1536` roundings, while the strict chain has 524,288. The worst-case factor is therefore 0.92 of `rtol` instead of 323 times `rtol`. The strict order's measured ratio was 0.80–0.84.

`S = 512` is the smallest power-of-two split whose bound meets `rtol`. `S = 256` would have 2,304 roundings, and `gamma > 1e-4`.

### Schedule

`split_schedule.py` registers the two stages as a checked `SourcePipeline` with immutable scalars:
- **`partials`:** `contraction.ordered_fp32_tiles [64,128,16,32,64,4,3]`. That is 4,096 blocks of 128 threads, 149 registers and 25,088 B of shared memory, and its refinement is exact.
- **`reduce`:** `index.narrow_readonly [32]`, `loop.unroll_hint [16]`, then `loop.map_output_folds [256, 256]`.

The screen of seven tiles (`split_sweep.py`, `evidence/gpu-split-sweep`) gave 0.93–0.976x against eager.

### Checks

- **`split_small.py`.** Two small splits, one with whole K windows and one with a partial last window, each with six value families: uniform, mixed signs, cancellation, signed zeros, subnormal/overflow and non-finite.
  - The modeled pipeline equals the ordered original sources, and an independent libm `fmaf`/FP32-add oracle on every workspace and output word.
  - Natively, at pointer residues 0 and 4 with 4096-byte guards, every caller byte equals the modeled original sources (`evidence/split-small-native`).
  - The non-finite family is checked only modeled, because the device NaN payload differs from the modeled NaN word. This is the same boundary as the tiled pass's native checks.
- **`split_gpu.py`.** The original shape:
  - fresh replay of both stages and a receipt-bound pipeline build;
  - the pinned `get_inputs` order on the CPU;
  - 0 mismatched bits at all 33,554,432 workspace words and all 65,536 outputs against the independent CPU split-order oracle (`split_reference.cpp`);
  - `allclose` against eager and against `torch.compile`;
  - unchanged inputs and guards, after validation and after timing.

| Seed | max abs error vs FP64 (ratio to bound) | eager vs FP64 (ratio) | vs Model (ratio) |
|---|---|---|---|
| 731 | 0.179 (0.0136) | 0.068 (0.0052) | 0.203 (0.0155) |
| 19 | 0.177 (0.0136) | 0.080 (0.0061) | 0.188 (0.0143) |

### Timing

Medians over 33 interleaved samples per operation and scope:

| Seed | scope | KDSL ms | eager ms | `torch.compile` ms | vs faster |
|---|---|---:|---:|---:|---:|
| 731 | device / queued / graph | 4.018 / 3.758 / 3.967 | 4.093 / 3.660 / 3.874 | 4.430 / 3.655 / 3.865 | 1.019 / 0.972 / 0.974 |
| 19 | device / queued / graph | 4.040 / 3.800 / 4.019 | 3.946 / 3.700 / 3.910 | 4.051 / 3.700 / 3.908 | 0.977 / 0.974 / 0.972 |

The seed-731 device-event lead comes from slow eager samples; the queued and graph scopes are 0.972–0.974x. The label is **parity, within 3%**.

**Ceiling.** In the screen, the partials stage alone takes 3.68 ms. That is 68.7 GFLOP at 18.7 TFLOPS, or 96% of the A100's 19.5 TFLOPS FP32 peak. The reduction reads the 128 MiB workspace in 0.10 ms, about 1.3 TB/s or 83% of HBM bandwidth. cuBLAS `ampere_sgemm_128x32_sliced1x4_nn` reaches 3.66–3.70 ms (queued) because it splits K four ways inside each CTA, which needs no workspace. A proved split needs `S >= 512` slices, so a 128 MiB workspace and its 0.10 ms reduction cannot be removed. A win would need a source form that joins several slices inside a block.

## What split-K needed (before #425)

The strict order already meets the criterion. Split-K is needed for performance, not for accuracy. The CPU measured these split-K sources against FP64 on seed 731:

| Source | Max abs error | Ratio to bound |
|---|---:|---:|
| strict chain | 11.0 | 0.840 |
| 16 slices, join left to right | 0.346 | 0.026 |
| 16 slices, pairwise tree | 0.346 | 0.026 |
| 128 slices, join left to right | 0.090 | 0.0068 |
| 128 slices, pairwise tree | 0.048 | 0.0037 |

A registered split-K schedule needs these items:

1. **A declared source order.** S fixed K slices of `K/S` positions. Each slice is a k-ascending FMA chain from +0. The S partials are joined by a fixed FP32 tree. This is a different FP32 function from the template, so `contraction.ordered_fp32_tiles` cannot map it exactly.
2. **A #243 numerical policy.** The policy binds the candidate to that order and states an error bound for the evaluator criterion.
   - The worst-case bound of a chain of n roundings is `γ_n·Σ|a_k·b_k|`, with `γ_n = n·u/(1 − n·u)` and `u = 2^-24`.
   - On these inputs, `Σ|a·b|` is about 131,072 and the tolerance is about 13.1, so n must be at most 1,677.
   - The strict chain (n = 524,288) has a worst-case bound 323 times the tolerance, even though it measures 0.84. 128 slices with a tree (n = 4,103) have 2.4 times the tolerance. 512 slices of 1,024 with a tree (n = 1,033) have 0.62 times the tolerance.
   - A proved policy therefore needs S ≥ 512. It also needs `Σ|a·b| = |C|`, which requires non-negative A and B words. The v1 contract cannot state that premise. Without it, a measured, input-bound policy is the only route, as for matvec #236.
   - The criterion compares with the Model. The policy must also bound or measure the error of the Model (cuBLAS `ampere_sgemm_128x32_sliced1x4_nn`, which splits K four ways in each CTA).
3. **Two stages.** Stage one is a grid of (output tiles x S) blocks, each writing a partial `[256,256]` slice (256 KiB per slice). Stage two is the fixed-tree join. Atomic accumulation would not give a fixed order. The composition of an exact stage and a budget stage is the subject of #417 (SourcePipeline).

## GPU results

**Strict order against the actual Model.** The ratio to the bound is 0.840 on seed 731. On the five evaluator trial seeds it is 0.796, 0.827, 0.813, 0.837 and 0.800. There are no violations, so the evaluator accepts the strict order. These ratios equal the CPU FP64 ratios within 0.001.

**Sweep** (seed 731, one round of 5 samples; `evidence/gpu-sweep-summary`):

| Tile | KDSL ms | eager ms |
|---|---:|---:|
| `[16,32,32,16,32,4,8]` | 18.17 | 3.74 |
| `[16,32,16,16,32,4,8]` | 21.25 | 3.91 |
| `[32,32,16,16,32,4,8]` | 21.66 | 3.75 |
| `[32,64,8,32,64,4,4]` | 53.37 | 3.72 |
| `[64,128,8,32,64,4,3]` | 54.65 | 3.71 |

**Matched timing** with `[16,32,32,16,32,4,8]`: medians over 20 interleaved samples per operation and scope (device events, queued, CUDA graph and graph-queued).

| Seed | KDSL ms | eager ms | `torch.compile` ms | vs faster: device / queued / graph / graph-queued |
|---|---:|---:|---:|---|
| 731 | 18.141 | 3.757 | 3.931 | 0.207 / 0.204 / 0.203 / 0.204 |
| 19 | 18.078 | 3.743 | 3.860 | 0.207 / 0.204 / 0.203 / 0.204 |

Each run passed the complete validation of `tiled.py`:
- fresh replay and a receipt-bound cubin;
- 0 mismatched bits against the CPU ordered-FMA oracle, and the evaluator's `allclose` against the Model;
- a 64-sample libm spot check;
- unchanged inputs and 4096-byte guards, after validation and after timing.

**Why.** The strict order gives each output one chain of 524,288 dependent FMAs. With 4x4 outputs per thread, the 65,536 outputs give 128 one-warp CTAs. cuBLAS reaches 3.7 ms with 16 CTAs only by splitting K four ways inside each CTA. That is a reassociation the exact pass cannot express. The split-K source and #243 policy in "What split-K needs" are the only route. The strict margin (0.80–0.84) leaves room for them, and the measured split-K sources use only 0.004–0.026 of the bound.

Native edge cases for all five tiles pass plain and under compute-sanitizer (shared record in [`kernelbench_gemm_preload`](../gemm_preload/README.md)).

## Reproduce

Split-K (#425):

```sh
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_large_k_matmul/split_small.py --native --output OUT/split-small
CUDA_VISIBLE_DEVICES=1 $TORCH bench/problems/kernelbench_large_k_matmul/split_gpu.py --output OUT/6-731 --seed 731
CUDA_VISIBLE_DEVICES=1 $TORCH bench/problems/kernelbench_large_k_matmul/split_sweep.py --output OUT/sweep.json
```

The strict order:

```sh
CUDA_VISIBLE_DEVICES= $TORCH -m bench.problems.kernelbench_gemm_preload.numerics_cpu --problem kernelbench_large_k_matmul \
  --data NFS/data/large-k-731 --output OUT/large-k-731.json --seed 731 --split 16 128
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_large_k_matmul/tiled.py --output OUT/6-731 --data NFS/data/large-k-731 --seed 731
```
