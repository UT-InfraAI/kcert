# KernelBench L1 #14: GEMM of upper-triangular matrices

**Status: win (#425), 1.883–1.892x on two seeds.** The faithful masked source is registered with `contraction.ordered_fp32_tiles`. Its masked epilogue skips the tiles the predicate discards entirely. The full-product template stays at parity (below). The registered tiled pass on the full-product template is exact and equals the Model bit for bit. This package is part of the [KernelBench campaign](https://github.com/ut-infraai/kcert/issues/264). The shared CPU workflow is in [`kernelbench_gemm_preload`](../gemm_preload/README.md). [#15](../lower_triangular_matmul/README.md) is the lower-triangular mirror of this package.

- **Expression:** `torch.triu(torch.matmul(A, B))` with `A = torch.triu(torch.rand(4096, 4096))` and `B = torch.triu(torch.rand(4096, 4096))`, in FP32.
- **Upstream:** `upstream/14_Matmul_for_upper_triangular_matrices.py`, at KernelBench `423217d9`. The SHA-256 is `b661589687579a277b660c781f6f1e65921f7005e5fe85fb3de87e4cf9ea73aa`.

## What the inputs and output are

- **Inputs:** both are `triu` of `torch.rand`. Every word is finite with a clear sign bit, and every word below the diagonal is +0. This was checked at seed 731.
- **Output:** `triu` of the full product. The Model writes +0 below the diagonal for any inputs.
- **On the pinned inputs:** every term that reaches a below-diagonal output is `(+0)·b` or `a·(+0)` with finite non-negative words. So the strict chain is exactly +0 there, and the `triu` changes nothing. The CPU check confirms +0 bits at all 8,386,560 below-diagonal outputs.

## Sources and contract

There are two sources. The contract of both is the template's: arbitrary initialized FP32 words, a separated write-only C, row and K counts `0..4096`, and 4096 columns.

- **`source.mlir` / `full/`:** the ordered GEMM template, `Shape(4096, 4096, 4096)`. It is the full product. It equals the Model bit for bit on the pinned inputs (measured on the GPU). It is not the Model for inputs with nonzero words below the diagonal. This is the same position as #13, where the contract does not use symmetry.
- **`masked/`:** the faithful source. It is the same chain, then `%keep = arith.cmpi uge, %column, %row` and `%value = arith.select %keep, %dot, +0` before the store. It is the Model's `triu` for any inputs.

The v1 contract cannot state the zero triangle. Its clauses are scalar ranges, initialized byte regions, alignment and separation. No clause states word values. The zero triangle is also a row-dependent family of byte ranges, which its offset expressions cannot express.

## CPU results

- **Intake and replay:** pass for `full/`, the 4x4x4 fixture, `masked/full/` and `masked/`.
- **Modeled callers:** 32 complete callers on the fixtures. 16 are on the template and 16 on the masked source, with a triangular `rand` family among them. Every caller byte equals the libm `fmaf` chain, with the triangle zeroed for `masked/`. On triangular `rand` callers the two sources give identical bytes.
- **Numerics:** checked on seed 731, at all outputs against a CPU FP64 product. The largest error is 0.0039, which is 0.042 of the bound, with zero violations.
- **Triangular-bounds chain:** the chain over `k = i..j` only (`triangular_reference.cpp`) equals the strict full chain on all 16,777,216 output bits. A schedule that skips the zero terms would therefore publish the same words on these inputs.

## Candidate schedules

| Source | Pass | Result |
|---|---|---|
| template, `[64,128,8,32,64,4,3]` (package `TILE`) | `contraction.ordered_fp32_tiles` | built: 2,048 x 128, 137 registers, 12,544 B shared memory |
| template, `[128,128,16,32,64,4,2]` | same | built: 1,024 x 256, 128 registers, 33,280 B, 8 B stack |
| `masked/full` | `contraction.ordered_fp32_tiles` | **refused** (`unproved-premise`) |
| `masked/full` | `loop.map_output_folds [64,128]` | accepted (untiled scalar folds: one output chain per thread) |

The template schedules are #1's schedule at the same shape. They do all 4096³ FMAs.

The actual kernels are listed under "GPU results".

## Masked source with zero-tile skipping (#425)

The faithful `masked/` source is now registered. `contraction.ordered_fp32_tiles` accepts its epilogue (`arith.cmpi uge, %column, %row`, then `arith.select %keep, %dot, +0`) and maps it exactly ([docs](../../../../../docs/ORDERED_TILE_GEMM.md#masked-epilogue-425)). Its refinement theorem covers every input the contract admits, with no premise: the published word is the chain where `column >= row` and `+0` elsewhere.

The kernel stores `select(keep, acc, +0)`. A block whose owned outputs the predicate discards entirely (`col0 + BN <= row0`) skips the staging and the FMAs and stores `+0`. With the tile `[64,128,8,32,64,4,3]` that is 992 of the 2,048 tiles. The source is the Model for all inputs, so it does not rely on the zero triangle of the pinned inputs.

**Matched timing** (`bench/problems/kernelbench_gemm_masked/tiled.py --problem 14`): medians over 33 interleaved samples per operation and scope.

| Seed | KDSL ms | eager ms | `torch.compile` ms | vs faster: device / queued / graph / graph-queued |
|---|---:|---:|---:|---|
| 731 | 3.905 | 7.363 | 7.521 | 1.886 / 1.883 / 1.884 / 1.884 |
| 19 | 3.881 | 7.333 | 7.419 | 1.889 / 1.892 / 1.891 / 1.891 |

Each run passed the complete validation of the harness:
- fresh replay and a receipt-bound cubin;
- 0 mismatched bits at all 16,777,216 outputs against the masked CPU ordered-FMA oracle. The oracle is the independent full-product oracle with `+0` stored where the predicate discards the chain. No discarded oracle word was nonzero;
- bitwise equality with the Model and its `allclose`;
- a 64-sample libm spot check;
- unchanged inputs and 4096-byte guards, after validation and after timing.

The masked emission was also checked natively on small callers. These include zero tiles and shifted diagonal tiles (`kernelbench_gemm_masked/README.md`).

The evidence is in `evidence/gpu-masked-upper-seed*-{construction,validation,result}`.

## What it still needed (before #425)

1. **A masked epilogue in the tiled pass.** The refusal is in `GemmSourceTemplate.gm_source_checkb`. The tail after the K fold must be exactly `cidx = cbase + column`, and the stored word must be the fold result. The extension must accept `cmpi(uge|ule, column, row)` and `select(keep, dot, +0)` before the store. The printer must store +0 where `keep` is false. The generic `loop.map_output_folds` already accepts this source, so only the template and printer lack it.
2. **Zero-tile skipping.** With the masked epilogue, a tile with every output below the diagonal can store +0 without staging or FMAs. This is exact for every input, because `select` discards the chain, and loads and FP32 steps have no effects. No contract premise is needed. It skips 992 of 2,048 tiles (48%) for `[64,128,…]`.
3. **K-window skipping (optional, needs a contract extension).** Inside tiles above the diagonal, the windows `k < row0` and `k ≥ col0 + BN` contribute only zero terms. Together with zero-tile skipping, this leaves about 1/6 of the FMAs.
   - Skipping is bit-exact only with a premise: A and B words are finite with a clear sign bit, and the zero-triangle words are +0.
   - The premise is necessary. `0·inf` is NaN. Also `fma(a, +0, −0) = +0`, so a −0 accumulator can change bits.
   - A sound contract needs a value clause over row-dependent regions. v1 has neither.
   - An alternative is a source with triangular K bounds, `k = row..column`. The template refuses it, because the K loop must run from the constant 0 to a caller scalar. This alternative was not tried.

## GPU results

**Actual kernels.** Eager runs `ampere_sgemm_128x64_nn` and `at::native::triu_tril_kernel<float, int, true, …>`. `torch.compile` runs `ampere_sgemm_128x64_nn` and `triton_poi_fused_triu_0`. The Model equals the strict template source bit for bit at all 16,777,216 outputs.

**Sweep** (seed 731): `[64,128,8,32,64,4,3]` is about 1.00–1.02x. `[64,128,8,32,64,4,4]` is 0.996x (#14). `[128,128,16,32,64,4,2]` is 0.95–0.96x.

**Matched timing** with `[64,128,8,32,64,4,3]`: medians over 60 interleaved samples per operation and scope (device events, queued, CUDA graph and graph-queued).

| Seed | KDSL ms | eager ms | `torch.compile` ms | vs faster: device / queued / graph / graph-queued |
|---|---:|---:|---:|---|
| 731 | 7.346 | 7.367 | 7.511 | 1.003 / 0.999 / 0.999 / 0.999 |
| 19 | 7.363 | 7.416 | 7.572 | 1.007 / 0.999 / 0.998 / 0.998 |

Each run passed the complete validation of `tiled.py`:
- fresh replay and a receipt-bound cubin;
- 0 mismatched bits against the CPU ordered-FMA oracle, and the evaluator's `allclose` against the Model, and bitwise equality with the Model;
- a 64-sample libm spot check;
- unchanged inputs and 4096-byte guards, after validation and after timing.

**Ceiling.** The KDSL kernel is #1's tile at #1's shape. There, ncu measured it within 0.4% of `ampere_sgemm_128x64_nn` in cycles, with both capped by power ([#1](../square_matmul/README.md#where-the-gap-is)). The fused store saves the Model's separate `triu` pass, which gives the narrow lead on device events. The other scopes tie.

A real win needs the zero-tile skipping below, which removes 48% of the tiles.
