# KernelBench L1 #15: GEMM of lower-triangular matrices

**Status: win (#425), 1.883–1.894x on two seeds.** The faithful masked source is registered with `contraction.ordered_fp32_tiles`. Its masked epilogue skips the tiles the predicate discards entirely. The full-product template stays at parity (below). The registered tiled pass on the full-product template is exact and equals the Model bit for bit. This package is part of the [KernelBench campaign](https://github.com/ut-infraai/kcert/issues/264). It mirrors [#14](../upper_triangular_matmul/README.md). The shared CPU workflow is in [`kernelbench_gemm_preload`](../gemm_preload/README.md).

- **Expression:** `torch.tril(torch.matmul(A, B))`, in FP32. The pinned `get_inputs` runs `A = torch.rand(4096, 4096)`, `B = torch.rand(4096, 4096)`, `A = torch.tril(A)` and `B = torch.tril(B)`. This consumes the generator in the same order as #14.
- **Upstream:** `upstream/15_Matmul_for_lower_triangular_matrices.py`, at KernelBench `423217d9`. The SHA-256 is `eb1491ef5450d332f680c390e23fb6bed47bb09702f0027168ce5b121b6077d3`.

## What the inputs and output are

- **Inputs:** both are `tril` of `torch.rand`. The words are finite and non-negative, and every word above the diagonal is +0.
- **Output:** `tril` of the full product. The Model writes +0 above the diagonal.
- **On the pinned inputs:** the strict chain is exactly +0 above the diagonal. This was checked at all 8,386,560 outputs. So the `tril` changes nothing.

## Sources and contract

The sources and contract are those of #14, with the mask predicate reversed:
- `source.mlir` / `full/` is the full-product template.
- `masked/` keeps the chain where `arith.cmpi ule, %column, %row` holds and stores +0 elsewhere.

The v1 contract cannot state the zero triangle, for the same reasons as #14.

## CPU results

- **Intake and replay:** pass for all four source directories.
- **Modeled callers:** 32 complete callers equal the libm chain on every byte. The template and the masked source agree on triangular `rand` callers.
- **Numerics:** checked on seed 731 against a CPU FP64 product. The largest error is 0.0035, which is 0.038 of the bound, with zero violations.
- **Triangular-bounds chain:** the chain over `k = j..i` only equals the strict chain on all output bits.

## Candidate schedules

| Source | Pass | Result |
|---|---|---|
| template, `[64,128,8,32,64,4,3]` (package `TILE`) | `contraction.ordered_fp32_tiles` | built: 2,048 x 128, 137 registers, 12,544 B |
| template, `[128,128,16,32,64,4,2]` | same | built: 1,024 x 256, 128 registers, 33,280 B, 8 B stack |
| `masked/full` | `contraction.ordered_fp32_tiles` | **refused** (`unproved-premise`) |
| `masked/full` | `loop.map_output_folds [64,128]` | accepted (untiled) |

The actual kernels are listed under "GPU results".

## Masked source with zero-tile skipping (#425)

The faithful `masked/` source is now registered. `contraction.ordered_fp32_tiles` accepts its epilogue (`arith.cmpi ule, %column, %row`, then `arith.select %keep, %dot, +0`) and maps it exactly ([docs](../../../../../docs/ORDERED_TILE_GEMM.md#masked-epilogue-425)). Its refinement theorem covers every input the contract admits, with no premise: the published word is the chain where `column <= row` and `+0` elsewhere.

The kernel stores `select(keep, acc, +0)`. A block whose owned outputs the predicate discards entirely (`row0 + BM <= col0`) skips the staging and the FMAs and stores `+0`. With the tile `[64,128,8,32,64,4,3]` that is 992 of the 2,048 tiles. The source is the Model for all inputs, so it does not rely on the zero triangle of the pinned inputs.

**Matched timing** (`bench/problems/kernelbench_gemm_masked/tiled.py --problem 15`): medians over 33 interleaved samples per operation and scope.

| Seed | KDSL ms | eager ms | `torch.compile` ms | vs faster: device / queued / graph / graph-queued |
|---|---:|---:|---:|---|
| 731 | 3.903 | 7.363 | 7.542 | 1.886 / 1.890 / 1.883 / 1.890 |
| 19 | 3.933 | 7.449 | 7.630 | 1.894 / 1.890 / 1.887 / 1.890 |

Each run passed the complete validation of the harness:
- fresh replay and a receipt-bound cubin;
- 0 mismatched bits at all 16,777,216 outputs against the masked CPU ordered-FMA oracle. The oracle is the independent full-product oracle with `+0` stored where the predicate discards the chain. No discarded oracle word was nonzero;
- bitwise equality with the Model and its `allclose`;
- a 64-sample libm spot check;
- unchanged inputs and 4096-byte guards, after validation and after timing.

The masked emission was also checked natively on small callers. These include zero tiles and shifted diagonal tiles (`kernelbench_gemm_masked/README.md`).

The evidence is in `evidence/gpu-masked-lower-seed*-{construction,validation,result}`.

## What it still needed (before #425)

These are the same items as [#14](../upper_triangular_matmul/README.md#what-it-still-needs), mirrored:
1. The masked epilogue (`cmpi ule`, `select`, +0) in the tiled template and printer.
2. Zero-tile skipping. It is exact for all inputs and skips 992 of 2,048 tiles for `[64,128,…]`. These are the tiles whose every column is above every row.
3. Optional K-window skipping inside the tiles that are not all zero. Only the windows with `col0 <= k < row0 + BM` contribute nonzero terms. It needs the same value-clause contract extension as #14.

## GPU results

**Actual kernels.** Eager runs `ampere_sgemm_128x64_nn` and `at::native::triu_tril_kernel<float, int, false, …>`. `torch.compile` runs `ampere_sgemm_128x64_nn` and `triton_poi_fused_tril_0`. The Model equals the strict template source bit for bit at all 16,777,216 outputs.

**Sweep** (seed 731): `[64,128,8,32,64,4,3]` is about 1.00–1.02x. `[64,128,8,32,64,4,4]` is 0.996x (#14). `[128,128,16,32,64,4,2]` is 0.95–0.96x. One `[128,128,16,…]` run overlapped other device work: every operation took twice as long.

**Matched timing** with `[64,128,8,32,64,4,3]`: medians over 60 interleaved samples per operation and scope (device events, queued, CUDA graph and graph-queued).

| Seed | KDSL ms | eager ms | `torch.compile` ms | vs faster: device / queued / graph / graph-queued |
|---|---:|---:|---:|---|
| 731 | 7.352 | 7.402 | 7.558 | 1.007 / 0.999 / 0.999 / 0.999 |
| 19 | 7.373 | 7.429 | 7.565 | 1.008 / 0.998 / 1.003 / 0.998 |

Each run passed the complete validation of `tiled.py`:
- fresh replay and a receipt-bound cubin;
- 0 mismatched bits against the CPU ordered-FMA oracle, and the evaluator's `allclose` against the Model, and bitwise equality with the Model;
- a 64-sample libm spot check;
- unchanged inputs and 4096-byte guards, after validation and after timing.

**Ceiling.** The KDSL kernel is #1's tile at #1's shape. There, ncu measured it within 0.4% of `ampere_sgemm_128x64_nn` in cycles, with both capped by power ([#1](../square_matmul/README.md#where-the-gap-is)). The fused store saves the Model's separate `tril` pass, which gives the narrow lead on device events. The other scopes tie.

A real win needs the zero-tile skipping below, which removes 48% of the tiles.
