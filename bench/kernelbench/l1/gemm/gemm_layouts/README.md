# Ordered FP32 GEMM with operand layouts (#411)

This is the shared module behind the six KernelBench L1 GEMM-variant packages of [#411](https://github.com/ut-infraai/kcert/issues/411) in the [campaign](https://github.com/ut-infraai/kcert/issues/264). It serves them with the registered exact pass `contraction.ordered_fp32_tiles`, extended with operand layouts ([docs](../../../../../docs/ORDERED_TILE_GEMM.md#operand-layouts-411)).

| L1 | Package | Layout | Tile | Seeds 731 / 19, 4 scopes | Label |
|---|---|---|---|---:|---|
| #3 | [batched](../batched_matmul/README.md) | batched B, 128 × 512 rows | `[64,128,8,32,64,4,2]` | 0.991–0.994x | parity (within 1%) |
| #10 | 3D tensor | row-major, 16,384 rows | `[64,128,8,32,64,4,2]` | 0.973–0.981x | parity (within 3%) |
| #11 | 4D tensor | row-major, 1,048,576 rows, K = 256 | `[64,128,16,32,64,4,3]` | 0.986–0.994x | parity (within 1.5%) |
| #16 | [Aᵀ·B](../transposed_a_matmul/README.md) | transposed A | `[128,128,16,32,64,4,2]` | 0.990–1.009x | parity (within 1%) |
| #17 | [A·Bᵀ](../transposed_b_matmul/README.md) | transposed B | `[128,128,16,32,64,4,2]` | **1.001–1.008x** | narrow win (0.1–0.8%) |
| #18 | [Aᵀ·Bᵀ](../transposed_both_matmul/README.md) | both transposed | `[128,128,8,32,64,4,2]` | 0.976–0.984x | parity (within 2.5%) |

The ratios are against the faster of eager PyTorch and warmed `torch.compile`, over 60 interleaved resident samples per operation in four scopes: device events, queued, CUDA graph and graph-queued.

Every run validated with:
- 0 mismatched bits against the independent CPU ordered-FMA oracle;
- the evaluator's `allclose(1e-4, 1e-4)`;
- unchanged inputs and 4096-byte guards, after validation and after timing;
- a fresh replay and a receipt-bound cubin.

## Numerics

The strict order is the k-ascending FMA chain from +0. For #3, #10, #17 and #18 it is **bit for bit equal to the cuBLAS reference**: the non-sliced cuBLAS kernels accumulate each output in the same order.

#16 and #11 differ, because cuBLAS uses sliced or split-K kernels there:
- **#16:** 8.15 M of 8.39 M words differ. The largest difference is 0.066 of the bound against the Model and 0.063 against FP64.
- **#11:** 20,928 of 805 M words differ, at 0.010 of the bound.

No numerical policy is needed (#243), and no variant needs split-K to reach 0.95x.

## Ceiling

`profile_launch.py` profiles one launch each of the KDSL kernel and the reference kernel under Nsight Compute, at its locked base clock (`evidence/shared-profiles`). Both kernels are compute-bound on the FP32 CUDA-core pipes, and the wall-clock gap follows the cycle gap. This is the regime #1 and #2 hit under the 300 W cap.

| L1 | KDSL cycles, SM % | cuBLAS cycles, SM % | KDSL vs cuBLAS cycles |
|---|---|---|---:|
| #3 | 20.49 M, 97.5% | 20.30 M, 98.1% (`128x128_nn`) | +0.9% |
| #10 | 4.10 M, 92.5% | 4.01 M, 94.6% (`128x32_nn`) | +2.2% |
| #11 | 31.46 M, 96.5% | 31.01 M, 97.7% (`128x64_nn`, plus about 15 k for a small remainder kernel and split-K reduce) | +1.4% |
| #16 | 10.70 M, 92.4% | 10.94 M, 92.3% (`32x32_sliced1x4_nt`) | −2.2% |
| #17 | 10.79 M, 92.6% | 10.80 M, 92.9% (`128x64_tn`) | 0.0% |
| #18 | 10.68 M, 92.7% | 10.48 M, 95.2% (`32x128_tt`) | +1.9% |

The remaining 1–2% for #10 and #18 comes from:
- **#10:** 1,536 blocks at 4.74 waves, against cuBLAS's 7.11 waves, so more of the time is in the tail.
- **#18:** issue efficiency.

Larger or rebalanced tiles within the register budget did not close the gap (tile sweeps below). Closing it would need split-K or mixed tile sizes for the last wave, which are outside this pass (#243).

## What is here

- **`workload.py`.** `LayoutShape` prints each layout's source (the forms `GemmSourceTemplate.v` accepts), its contract and callers.
- **`tiled.py`.** The original-shape harness from the irregular package, made layout-aware. It adds:
  - the pinned Model's own tensor shapes;
  - the margins to the 1e-4 bound against the Model and FP64;
  - the cuBLAS kernel names of the reference.
- **`oracle.py`.** The irregular package's C++ ordered-FMA oracle, called once per batch. Transposed operands are first copied to row-major, which moves words only.
- **`layouts_small.py`.** Multi-block native edge cases against an nvcc ordered oracle. They cover:
  - every layout, with one- and four-warp tiles;
  - partial rows and K;
  - inactive bytes and every guard.

  All 47 cases pass (`evidence/shared-layouts-small-report`). Under compute-sanitizer (`--launch-timeout 0`), memcheck finds 0 errors, racecheck 0 hazards and synccheck 0 errors.

The modeled native check `test/native/check_ordered_tile_gemm_api.py --cases layouts` also passes. It runs all five layout cases with 10 complete callers each, and compares every caller byte with the extracted model behind 4096-byte guards (`evidence/shared-native-check-*`).
- **`evidence.py`, `profile_launch.py`.** Evidence archiving, and one launch each for Nsight Compute.

## Row-major emission is unchanged

The extension prints exactly the previous text for the row-major template. `evidence/shared-emission-corpus` compares the sha256 of the contract-facts artifact from main (`340cdb78`) and from this branch. All 9 cases are identical:
- #8 `[48,64,8,48,64,4,8]`;
- #1, #2 and #13 `[64,128,8,32,64,4,3]`;
- five test shapes with FMA and multiply/add bodies, including wide and BK=4 tiles.

## Tile sweeps

The sweeps are in `evidence/shared-tile-sweeps`: seed 731, one short round per tile.

Tiles with `BN = 192` became printable once the B fetch strip width became `gcd(NT, BN)`. That width equals `min(NT, BN)` for every previously accepted tile. These tiles do not help, and neither do the 256-thread tiles:
- **#10:** `[64,192,8,32,96,4,2]` runs at 0.973x against 0.981x for 64x128.
- **256-thread tiles:** 0.78–0.96x.

`[128,192,8,64,96,4,1]` stays refused. Its 16x12 = 192 accumulators per thread exceed the printer's 128-accumulator register budget and would spill.

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py && python3 extract/build_public.py --backend native
KCERT_TEST_EXECUTABLE=outputs/public-native/source_core python3 test/compiler/test_ordered_tile_gemm_source_api.py
CUDA_VISIBLE_DEVICES=1 python3 -m bench.problems.kernelbench_gemm_layouts.layouts_small --output OUT/layouts-small
CUDA_VISIBLE_DEVICES=1 python3 test/native/check_ordered_tile_gemm_api.py --cases layouts --output OUT/native-layouts
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_transposed_b_matmul/tiled.py --output OUT/17-731 \
  --data OUT/data/17-731 --seed 731 --rounds 4 --repetitions 15
```

The harness needs the PyTorch environment (`torch` 2.11.0+cu128). Put `--data` on NFS: #11's inputs and oracle output take 4 GiB.
