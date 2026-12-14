# KernelBench L1 #2: standard FP32 GEMM

This package is [#387](https://github.com/ut-infraai/kcert/issues/387) in the [KernelBench campaign](https://github.com/ut-infraai/kcert/issues/264). It computes `torch.matmul(A, B)` with FP32 `A: [2048, 8192]` and `B: [8192, 4096]` from `torch.rand`. The upstream model and license are pinned under `upstream/` to KernelBench `423217d9` (SHA-256 `136a33c4…`).

**Current status (#445): win, 1.438–1.452× (split-K, S = 8), certified to a proved bound (4.60× the tolerance).** The split-TF32 result is in [split-TF32 results](../split_tf32/README.md#results). Refer to [KernelBench results](../../../../../docs/KERNELBENCH_RESULTS.md).

The exact FP32 result follows; #445 supersedes it. **Earlier status: parity (within ~5%), not a win.** The registered tiled pass is exact and passes the evaluator's criterion. Per scope, against the faster of eager and `torch.compile`:
- **seed 731:** device 0.950x, queued 0.947x, graph 0.948x, graph-queued 0.947x;
- **seed 19:** 0.948x, 0.946x, 0.944x, 0.945x;
- **post-#393 re-run (seed 731):** 0.948x, 0.946x, 0.945x, 0.946x.

Seed 731 gives 8.232 ms against 7.820 ms. The user accepted this as parity under the 95% rule. The cause and the revisit path are under "Where the gap is".

## Source, contract and numerics

The source is the ordered GEMM template of the [irregular package](../irregular_matmul/README.md), here `Shape(2048, 4096, 8192, 'kernelbench_standard_matmul')`. It is a k-ascending FP32 FMA chain from +0. The contract matches #1's: row and K counts `0..2048` and `0..8192`, with 4096 columns.

**Reference.** torch 2.11.0+cu128 with `allow_tf32=False`. At this shape `torch.matmul` runs cuBLAS `ampere_sgemm_128x32_sliced1x4_nn`. That kernel splits K four ways inside each CTA, so it is not the k-ascending chain. On seed 731 it differs from the strict source in 8,153,568 of 8,388,608 words.

**Strict source against the criterion.** The strict source still meets it with a wide margin (`numerics.py`, `evidence/seed731-numerics`):
- Against the Model, the largest difference is 0.0137, which is 0.066 of the `allclose(1e-4, 1e-4)` bound.
- Against FP64, the largest error is 0.0126, which is 0.062 of the bound.

At K = 8192 the k-ascending source is therefore acceptable as is. It needs no reordering, no source-bound policy (#243) and no fixed-tree split. The `torch.rand` inputs are non-negative, so there is no cancellation. The contract accepts arbitrary FP32 inputs, but the source then computes exactly the ordered chain. It is not the sliced reference algorithm, as for matvec #236. The pinned evaluator's inputs are the ones measured here.

## Schedule

`contraction.ordered_fp32_tiles` with `[64, 128, 8, 32, 64, 4, 3]`, the same tile as #1:
- four warps of 32x64;
- 8x8 outputs per thread;
- grid 1,024 by block 128;
- 137 registers.

In the sweep (`../kernelbench_square_matmul/evidence/tile-sweeps`, `standard-*`), the next best tile was `[128,64,8,64,32,8,3]`, at 0.943–0.956x. Every 2,048-block tile (64x64, 32x128 and 128x32 with 8x8 thread tiles) is slower, at 0.88–0.94x.

## Results

Medians in ms over 60 interleaved resident samples per operation and scope.

| Seed | Scope | KDSL | eager | torch.compile | KDSL vs faster |
| --- | --- | ---: | ---: | ---: | ---: |
| 731 | device | 8.232 | 7.820 | 7.921 | 0.950x |
| 731 | queued | 7.940 | 7.521 | 7.521 | 0.947x |
| 731 | graph | 8.218 | 7.792 | 7.790 | 0.948x |
| 731 | graph, queued | 7.940 | 7.520 | 7.522 | 0.947x |
| 19 | device | 8.047 | 7.626 | 7.718 | 0.948x |
| 19 | queued | 7.770 | 7.349 | 7.350 | 0.946x |
| 19 | graph | 8.031 | 7.580 | 7.578 | 0.944x |
| 19 | graph, queued | 7.769 | 7.344 | 7.350 | 0.945x |

Each seed's run passed these checks:
- **Pipeline:** fresh replay and a receipt-bound cubin.
- **Outputs:** all 8,388,608 outputs match the CPU ordered-FMA oracle bit for bit and pass the evaluator's allclose against the Model. A 64-sample libm spot check also matches.
- **Memory:** inputs and guards are unchanged after validation and after timing.

**After #393 (alignment facts).** Only the alignment assumes left the emitted MLIR, and the SASS instruction mix is identical. A seed-731 re-run gives 7.880 ms against eager 7.473 ms, 0.945–0.948x (`evidence/post393-seed731-*`).

## Where the gap is

This is a measured ncu comparison at a locked base clock (`../kernelbench_square_matmul/evidence/profile`).

- **The schedule's own gap.** The KDSL grid is 1,024 blocks of 128 threads at three blocks per SM, which is 3.16 waves. The SMs are active for 10.27 M of 10.98 M elapsed cycles, so 6.4% is tail.
- **cuBLAS.** It runs 2,048 blocks of 256 threads, 18.96 waves, and is active for 10.17 M of 10.51 M cycles.
- **Per active cycle.** The KDSL kernel is within 1% of cuBLAS.

A strict-order schedule cannot split K. Splitting K is how cuBLAS gets its block count. The tiles that give 2,048 blocks lose more per operation than the tail costs. **Revisit path.** The direct fix is a split-K variant: K partitioned into fixed slices with a fixed reduction tree, giving 2,048 or more blocks as cuBLAS does. That changes the accumulation order, so it would need a source-bound numerical policy under #243 against `atol = rtol = 1e-4`. The measured margin of the strict chain, 0.066 of the bound, suggests that policy is attainable. Without reordering, a mixed tile size for the last wave is the only lever, and it is bounded by the about 5% tail. Neither exists in the pass today, and no capability issue is opened without a measured prototype.

## Balanced last wave (`contraction.ordered_fp32_tiles_balanced`): no gain

The pass [`contraction.ordered_fp32_tiles_balanced`](../../../../../docs/ORDERED_TILE_GEMM.md#balanced-last-wave) cuts the last rows into smaller tiles of the same thread count, in one launch, with every output still one k-ascending chain. It was tried on this package with `--tile 64 128 8 32 64 4 3 31 64 64 32 32 4` (31 full tile rows of 64x128, then 64x64 tiles with 8x4 outputs per thread; 1,056 blocks). The package runner validated all 8,388,608 outputs bit for bit against the CPU ordered-FMA oracle (0 mismatches), so the kernel is exact. It is not faster: against the faster of eager and compile, 0.942-0.948x (`evidence/balanced-731`, `evidence/balanced-19`):

| Seed | device | queued | graph | graph, queued | KDSL / eager / compile (device, ms) |
| --- | ---: | ---: | ---: | ---: | --- |
| 731 | 0.947 | 0.943 | 0.942 | 0.943 | 8.164 / 7.730 / 7.899 |
| 19 | 0.948 | 0.944 | 0.942 | 0.943 | 8.164 / 7.736 / 7.890 |

Against eager alone the device ratio is 0.947 and against compile alone 0.967 (seed 731). GEMM-only sweeps of the schedule at several split points and second tiles (`r1` 28-31 with 32x128 or 64x64 second tiles; 128x128 first tiles with 64x128 second tiles) measured 8.07-8.80 ms against 8.045 ms for the shipped single tile. The smaller second tile's 4x8 or 8x4 thread tile is less efficient per output than the 8x8 tile, and the SMs that run the last blocks have fewer resident blocks than the three the tile needs to fill the pipe, so the saving of the last wave was not realised. The shipped tile stays `[64, 128, 8, 32, 64, 4, 3]`.

## Balanced re-sweep and the 48x128 tile (2026-11-28)

A joint-window sweep of 26 balanced and plain schedules (`study/compiler_requests/a100-eval-cells/fp32-gap/NOTES.md`,
section "L1 #2 balanced last wave") was followed by package runs at seeds 731 and 42, each run twice, all bit-exact
against the CPU ordered-FMA oracle (0 mismatches; `evidence/i1332-*`). Ratios are per torch mode over the four scopes:

| Schedule | eager | compile |
| --- | ---: | ---: |
| shipped `[64, 128, 8, 32, 64, 4, 3]` (same session) | 0.942–0.951 | 0.944–0.971 |
| balanced `[64, 128, 8, 32, 64, 4, 3, 30, 32, 64, 16, 32, 4]` (grid 1,216) | 0.950–0.959 | 0.950–0.982 (one scope 0.9496) |
| plain `[48, 128, 8, 48, 32, 4, 3]` (grid 1,376) | 0.957–0.964 | 0.957–0.984 |

The best balanced schedule reaches the 0.95 line but not robustly. The plain 48x128 tile (four warps of 48x32, 12x4
outputs per thread) of the existing pass reaches parity in every run and is now the PyTorch-default A100 record for
#2 (`study/compiler_requests/a100-eval-cells`). The runner's default tile is unchanged; pass `--tile 48 128 8 48 32 4 3`.

## Reproduce

```sh
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_standard_matmul/tiled.py \
  --output OUT/standard-731 --data OUT/data/standard-731 --seed 731 --rounds 4 --repetitions 15
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_standard_matmul/numerics.py --data OUT/data/standard-731 \
  --model bench/problems/kernelbench_standard_matmul/upstream/2_Standard_matrix_multiplication_.py --output OUT/numerics.json
```

The modeled and native edge checks of the shared tile are in [#1's package](../square_matmul/README.md).
