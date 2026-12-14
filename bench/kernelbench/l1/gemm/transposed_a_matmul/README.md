# KernelBench L1 #16: FP32 GEMM with transposed A

This package is part of [#411](https://github.com/ut-infraai/kcert/issues/411) in the [KernelBench campaign](https://github.com/ut-infraai/kcert/issues/264). It computes `torch.matmul(A.T, B)` with `A: [8192, 2048]` and `B: [8192, 4096]` in FP32 from `torch.rand`. The upstream model `upstream/16_Matmul_with_transposed_A.py` and the license are pinned to KernelBench `423217d9` (SHA-256 `d3b2abe0…`).

**Status: win, certified to a proved bound (9.19× the evaluator's tolerance; measured 0.38 of it), 1.86–1.88× over the faster PyTorch, with the split-TF32 split-K pipeline at S = 4 (#457, [kernelbench_split_tf32](../split_tf32/README.md#16-and-18-split-k-over-a-transposed-a-457)).** The strict FP32 result below stays at parity (within 1%). The registered exact pass `contraction.ordered_fp32_tiles` serves it through the operand layouts of #411. See the [shared module](../gemm_layouts/README.md) for the harness, the checks and the other variants.

## Source, contract and numerics

A is stored `[K, M]`, so the body computes `a_base = k * 2048` and `a_index = a_base + row`. The kernel fetches A in K rows of consecutive tile rows and stores them into the K-major A buffer. Each output starts at +0 and receives one nearest-even FP32 `math.fma` per increasing K: `LayoutShape(2048, 4096, 8192, a_transposed=True)`.

The contract takes arbitrary initialized FP32 A and B, a write-only C separated from both, and row counts `0..2048` (at most the A pitch) and K counts `0..8192`; the column count is fixed. `source.mlir`, `contract.json` and `witness.json` are the small modeled fixture; `full/` holds the original capacities with a zero-active witness.

**Reference.** torch 2.11.0+cu128 with `allow_tf32=False` and precision `highest`; the eager Model launches `ampere_sgemm_32x32_sliced1x4_nt`. The strict order meets the evaluator's `allclose(1e-4, 1e-4)` (below), so no numerical policy is needed (#243).

## Schedule

`[BM,BN,BK,WM,WN,LM,blocks] = [128, 128, 16, 32, 64, 4, 2]`: grid 512 by block 256, 128 registers, 33,280 B static shared memory. It is the best tile of the sweep in `../kernelbench_gemm_layouts/evidence/shared-tile-sweeps`.

## Results

Medians in ms over 60 interleaved resident samples per operation and scope. Setup, compilation and transfers are excluded.

| Seed | Scope | KDSL | eager | torch.compile | KDSL vs faster |
| --- | --- | ---: | ---: | ---: | ---: |
| 731 | device | 8.870 | 8.946 | 8.975 | 1.009x |
| 731 | queued | 8.517 | 8.541 | 8.503 | 0.998x |
| 731 | graph | 8.935 | 8.910 | 8.856 | 0.991x |
| 731 | graph, queued | 8.571 | 8.597 | 8.506 | 0.992x |
| 19 | device | 8.965 | 8.940 | 9.133 | 0.997x |
| 19 | queued | 8.425 | 8.440 | 8.473 | 1.002x |
| 19 | graph | 8.944 | 8.916 | 8.852 | 0.990x |
| 19 | graph, queued | 8.423 | 8.505 | 8.396 | 0.997x |

Each run passed public intake, the registered pass, contract-facts emission, a fresh replay in an independent process, and a receipt-bound cubin, then:

- **seed 731:** 0 of 8,388,608 words differ from the oracle; bitwise equal to the Model: False; largest difference to the Model 0.066 of the bound (8,153,310 words differ); against FP64 0.063 of the bound (eager PyTorch: 0.016). Inputs and guards unchanged after validation and after timing; the post-timing recomputation matches; libm spot check 0 of 64 mismatches.
- **seed 19:** 0 of 8,388,608 words differ from the oracle; bitwise equal to the Model: False; largest difference to the Model 0.068 of the bound (8,153,133 words differ); against FP64 0.063 of the bound (eager PyTorch: 0.016). Inputs and guards unchanged after validation and after timing; the post-timing recomputation matches; libm spot check 0 of 64 mismatches.

## Where the gap is

Nsight Compute, one launch each at its locked base clock (`../kernelbench_gemm_layouts/evidence/shared-profiles`):

- KDSL: 10,699,098 cycles, 92.37 % SM throughput, grid 512, 2.37 waves per SM
- cuBLAS `ampere_sgemm_32x32_sliced1x4_nt`: 10,938,450 cycles, 92.33 % SM throughput, grid 8192, 15.17 waves per SM

Both kernels run at 92–98% SM throughput, so the FP32 CUDA-core pipes are the ceiling. Under the 300 W cap the wall-clock difference follows the cycle difference, as for #1 and #2.

Records are in `evidence/` (`manifest.json`).

## Reproduce

```sh
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_transposed_a_matmul/tiled.py --output OUT/16-731 \
  --data OUT/data/16-731 --seed 731 --rounds 4 --repetitions 15
python3 -m bench.problems.kernelbench_gemm_layouts.evidence --run OUT/16-731 --data OUT/data/16-731 \
  --package kernelbench_transposed_a_matmul --label seed731
```
