# KernelBench L1 #7: FP32 GEMM with small K

**Current status (#445): win, 1.234–1.246×, certified to the evaluator's tolerance (0.283×; #451).** The split-TF32 result is in [split-TF32 results](../split_tf32/README.md#results). Refer to [KernelBench results](../../../../../docs/KERNELBENCH_RESULTS.md).

The exact FP32 result follows; #445 supersedes it. **Earlier status: parity (0.967–0.971x), with a demonstrated ceiling; not a win.** The registered tiled pass is exact and equals the Model bit for bit. This package is part of the [KernelBench campaign](https://github.com/ut-infraai/kcert/issues/264). The shared CPU workflow is in [`kernelbench_gemm_preload`](../gemm_preload/README.md).

- **Expression:** `torch.matmul(A, B)` with `A = torch.rand(32768, 64)` and `B = torch.rand(64, 32768)`, in FP32. The output is 4 GiB.
- **Upstream:** `upstream/7_Matmul_with_small_K_dimension_.py`, at KernelBench `423217d9`. The SHA-256 is `66b12b830db873ab706900ffb52abd9fa43321829eee40a27d395441db2f2966`.
- **Source:** the ordered GEMM template, `Shape(32768, 32768, 64)`.
- **Contract:** arbitrary initialized FP32 words in A and B, and a write-only C that is separated from A and B. The row count is `0..32768`, the K count is `0..64`, and there are 32,768 columns.

## CPU results

- **Intake and replay:** pass for `full/` and the 2x3x5 fixture.
- **Modeled callers:** 16 complete fixture callers equal an independent libm `fmaf` chain.
- **Numerics:** checked on seed 731, at all 1,073,741,824 outputs against a CPU FP64 product. The largest error is 1.37e-5, which is 0.0066 of the `1e-4` bound, with zero violations. No numerical policy is needed.

## Candidate schedules

These schedules use `contraction.ordered_fp32_tiles` on current main. Each one was constructed, replayed fresh and built to a cubin on the CPU; the GPU sweep is under "GPU results".

| Tile | Grid x block | Regs | Static smem | Note |
|---|---|---:|---:|---|
| `[64,128,8,32,64,4,3]` (package `TILE`, best in the sweep) | 131,072 x 128 | 137 | 12,544 B | #1/#2 tile |
| `[128,128,16,32,64,4,2]` | 65,536 x 256 | 128 | 33,280 B | #16/#17 tile |
| `[64,128,16,32,64,4,3]` | 131,072 x 128 | 155 | 25,088 B | #11 tile |
| `[128,128,8,32,64,4,2]` | 65,536 x 256 | 128 | 16,640 B | #18 tile |
| `[128,64,8,64,32,8,3]` | 131,072 x 128 | 140 | 12,544 B | #2 runner-up |
| `[64,128,32,32,64,4,2]` | — | — | 50,176 B | refused: static shared memory above 48 KB |
| `[64,128,64,32,64,4,2]` | — | — | 100,352 B | refused: static shared memory above 48 KB |

**Expected limits.** The work is 1.37e11 FP32 operations, about 7.0 ms at the FP32 peak. The output write is 4 GiB, about 2.1 ms at 2 TB/s. The kernel is still bound by compute, but each tile has only 8 windows of 8 K positions, so the prologue and the epilogue are a large share. The epilogue stores 64 scalar `STG.E` words per thread.

**Actual cuBLAS kernel.** Eager and `torch.compile` run `ampere_sgemm_128x64_nn`. It is the k-ascending chain: the Model equals the strict source bit for bit at seed 731.

## What it still needs

The pass maps the problem exactly, and the sweep found no tile above 0.971x. The ncu comparison below puts the remaining 3% in occupancy: 137 registers give 3 CTAs per SM, against 4 for cuBLAS. These printer features are not implemented and are the levers left:
- fewer registers at 8x8 outputs per thread, for 4 CTAs per SM without the hint (the 4-CTA hint gives 126 registers but no gain);
- 16-byte vector stores in the epilogue;
- a single-buffered stage when the contract bounds `kact <= BK`, so that BK = 64 fits in 48 KB.

## GPU results

**Sweep** (seed 731, one round of 5 samples): `[64,128,8,32,64,4,3]` 0.967x is the best. Then `[64,128,8,32,64,4,4]` 0.971x (126 registers, a 4-CTA hint), `[64,128,16,…,3]` 0.945x, `[128,64,8,32,64,4,4]` 0.940x, the 256-thread tiles 0.91x, and `[128,64,8,64,32,8,3]` 0.80x.

**Matched timing** with `[64,128,8,32,64,4,3]`: medians over 60 interleaved samples per operation and scope (device events, queued, CUDA graph and graph-queued).

| Seed | KDSL ms | eager ms | `torch.compile` ms | vs faster: device / queued / graph / graph-queued |
|---|---:|---:|---:|---|
| 731 | 8.820 | 8.568 | 8.720 | 0.971 / 0.968 / 0.967 / 0.967 |
| 19 | 8.899 | 8.634 | 8.769 | 0.970 / 0.967 / 0.969 / 0.967 |

Each run passed the complete validation of `tiled.py`:
- fresh replay and a receipt-bound cubin;
- 0 mismatched bits against the CPU ordered-FMA oracle, and the evaluator's `allclose` against the Model, and bitwise equality with the Model;
- a 64-sample libm spot check;
- unchanged inputs and 4096-byte guards, after validation and after timing.

**Ceiling (ncu, one launch each at the locked base clock; `kernelbench_gemm_preload/evidence/gpu-ncu-small-k`).**
- KDSL takes 11.15 M cycles, at 90.8% SM throughput.
- cuBLAS takes 10.80 M cycles, at 94.9% SM throughput.
- Both use 128 threads, 8x8 outputs per thread and 131,072 CTAs.
- The 3.3% gap is occupancy. cuBLAS uses 122 registers and runs 4 CTAs per SM. The KDSL kernel uses 137 registers and runs 3.
- The 4-CTA hint brings it to 126 registers, but it is not faster here.

cuBLAS is within 5% of the SM peak, so the remaining lever is code generation, not the tile. The candidates are ptxas register use and 16-byte epilogue stores.
