# KernelBench L1 #9: tall-skinny FP32 GEMM

**Status: parity (0.996–1.010x), with a demonstrated ceiling; not a repeatable win.** The registered tiled pass is exact and equals the Model bit for bit. Only the device-event scope is above 1. This package is part of the [KernelBench campaign](https://github.com/ut-infraai/kcert/issues/264). The shared CPU workflow is in [`kernelbench_gemm_preload`](../gemm_preload/README.md).

- **Expression:** `torch.matmul(A, B)` with `A = torch.rand(32768, 32)` and `B = torch.rand(32, 32768)`, in FP32 (`M = 16384*2`, `N = 16*2`). The output is `[32768, 32768]`, which is 4 GiB.
- **Upstream:** `upstream/9_Tall_skinny_matrix_multiplication_.py`, at KernelBench `423217d9`. The SHA-256 is `06a133f60f0d704b70014b210031e3937d7a183c90ea11800357ce6b55c89c18`.
- **Layout:** the docstring mentions `(K, M)` operands, but the pinned `get_inputs` makes row-major `A[M,N]` and `B[N,M]`. So this is a plain row-major GEMM with K = 32: a tall A times a wide B, which gives a large output. It is not the skinny-output case, and no transposed layout of draft #415 is needed.
- **Source:** the ordered GEMM template, `Shape(32768, 32768, 32)`.
- **Contract:** arbitrary initialized FP32 words in A and B, and a write-only C that is separated from A and B. The row count is `0..32768`, the K count is `0..32`, and there are 32,768 columns.

## CPU results

- **Intake and replay:** pass for `full/` and the 2x3x5 fixture.
- **Modeled callers:** 16 complete fixture callers equal an independent libm `fmaf` chain.
- **Numerics:** checked on seed 731, at all 1,073,741,824 outputs against a CPU FP64 product. The largest error is 5.3e-6, which is 0.0048 of the `1e-4` bound, with zero violations. No numerical policy is needed.

## Candidate schedules

These schedules use `contraction.ordered_fp32_tiles` on current main. Each one was constructed, replayed fresh and built to a cubin on the CPU. The GPU sweep then selected `[64,128,16,32,64,4,4]`, the 4-CTA hint of the third row (128 registers); see "GPU results".

| Tile | Grid x block | Regs | Static smem | Note |
|---|---|---:|---:|---|
| `[64,128,8,32,64,4,3]` | 131,072 x 128 | 141 | 12,544 B | #1/#2 tile |
| `[128,128,16,32,64,4,2]` | 65,536 x 256 | 118 | 33,280 B | #16/#17 tile |
| `[64,128,16,32,64,4,3]` | 131,072 x 128 | 130 | 25,088 B | #11 tile |
| `[128,128,8,32,64,4,2]` | 65,536 x 256 | 125 | 16,640 B | #18 tile |
| `[128,64,8,64,32,8,3]` | 131,072 x 128 | 147 | 12,544 B | #2 runner-up |
| `[64,128,32,32,64,4,2]` | — | — | 50,176 B | refused: static shared memory above 48 KB |

**Expected limits.** The work is 6.9e10 FP32 operations, about 3.5 ms at the FP32 peak. The 4 GiB output write takes about 2.1 ms at 2 TB/s. This is the GEMM in this set with the largest store share. Each tile has only four 8-position K windows before its epilogue of 64 scalar `STG.E` per thread. The register counts differ from those of #7 with the same tiles. The two contract-facts emissions differ in the K bound.

**Actual cuBLAS kernel.** Eager and `torch.compile` run `ampere_sgemm_128x64_nn`. The Model equals the strict source bit for bit.

## What it still needs

Nothing for parity: the 4-CTA tile reaches cuBLAS's cycle count. A repeatable win would need a lever cuBLAS does not have. These printer features are not implemented:
- 16-byte epilogue stores (the 4 GiB output is 43% of DRAM throughput);
- a single-buffered stage when `kact <= BK`, so that BK = 32 fits in 48 KB with `BN = 128`.

## GPU results

**Sweep** (seed 731, one round of 5 samples):
- `[64,128,16,32,64,4,4]` is 1.036x on device events and 0.983x queued, with 128 registers and 4 CTAs per SM.
- The same tile with the 3-CTA hint is 0.963x, with 130 registers.
- `[64,128,8,…,4]` is 0.985x.
- The 256-thread tiles are 0.83–0.93x, and `[128,64,8,64,32,8,3]` is 0.66x.
- One `[64,128,8,…,3]` run overlapped other device work; its re-run is 0.91x.

**Matched timing** with `[64,128,16,32,64,4,4]` (package `TILE`): medians over 60 interleaved samples (device events, queued, CUDA graph and graph-queued).

| Seed | KDSL ms | eager ms | `torch.compile` ms | vs faster: device / queued / graph / graph-queued |
|---|---:|---:|---:|---|
| 731 | 4.861 | 4.904 | 5.108 | 1.009 / 0.999 / 0.996 / 0.999 |
| 19 | 4.840 | 4.890 | 5.057 | 1.010 / 0.999 / 0.999 / 0.999 |

The 3-CTA-hint tile `[64,128,16,32,64,4,3]` measured 0.935–0.969x on the same two seeds (`evidence/gpu-tall-skinny-seed*`).

Each run passed the complete validation of `tiled.py`:
- fresh replay and a receipt-bound cubin;
- 0 mismatched bits against the CPU ordered-FMA oracle, and the evaluator's `allclose` against the Model, and bitwise equality with the Model;
- a 64-sample libm spot check;
- unchanged inputs and 4096-byte guards, after validation and after timing.

**Ceiling (ncu at the locked base clock).** The selected tile takes 5.686 M cycles and cuBLAS takes 5.682 M. The SM throughput is 88.3% against 91.3%, and the occupancy is the same (24.6%). The 3-CTA tile took 6.106 M cycles at 18.4% occupancy. The kernel is therefore at cuBLAS's cycle count, and the scopes outside device events are within 0.4%.

Native edge cases of the 4-CTA cubin pass plain and under memcheck, racecheck and synccheck (`kernelbench_gemm_preload/tiled_small_cases_b4.json`).
