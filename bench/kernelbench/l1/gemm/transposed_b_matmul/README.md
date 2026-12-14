# KernelBench L1 #17: FP32 GEMM with transposed B

This package is part of [#411](https://github.com/ut-infraai/kcert/issues/411) in the [KernelBench campaign](https://github.com/ut-infraai/kcert/issues/264). It computes `torch.matmul(A, B.T)` with `A: [2048, 8192]` and `B: [4096, 8192]` in FP32 from `torch.rand`. The upstream model `upstream/17_Matmul_with_transposed_B.py` and the license are pinned to KernelBench `423217d9` (SHA-256 `00ef34b7…`).

**Status: narrow win: 1.001–1.008x in all eight seed/scope comparisons.** The registered exact pass `contraction.ordered_fp32_tiles` serves it through the operand layouts of #411. See the [shared module](../gemm_layouts/README.md) for the harness, the checks and the other variants.

## Source, contract and numerics

B is stored `[N, K]`, so the body computes `b_base = column * 8192` and `b_index = b_base + k`. The kernel fetches B in columns of 8 consecutive K words and stores them K-major into a B buffer padded to `BN+4` words. Each output starts at +0 and receives one nearest-even FP32 `math.fma` per increasing K: `LayoutShape(2048, 4096, 8192, b_transposed=True)`.

The contract takes arbitrary initialized FP32 A and B, a write-only C separated from both, and row counts `0..2048` and K counts `0..8192` (at most the B pitch); the column count is fixed. `source.mlir`, `contract.json` and `witness.json` are the small modeled fixture; `full/` holds the original capacities with a zero-active witness.

**Reference.** torch 2.11.0+cu128 with `allow_tf32=False` and precision `highest`; the eager Model launches `ampere_sgemm_128x64_tn`. The strict order meets the evaluator's `allclose(1e-4, 1e-4)` (below), so no numerical policy is needed (#243).

## Schedule

`[BM,BN,BK,WM,WN,LM,blocks] = [128, 128, 16, 32, 64, 4, 2]`: grid 512 by block 256, 128 registers, 33,792 B static shared memory. It is the best tile of the sweep in `../kernelbench_gemm_layouts/evidence/shared-tile-sweeps`.

## Results

Medians in ms over 60 interleaved resident samples per operation and scope. Setup, compilation and transfers are excluded.

| Seed | Scope | KDSL | eager | torch.compile | KDSL vs faster |
| --- | --- | ---: | ---: | ---: | ---: |
| 731 | device | 7.851 | 7.910 | 7.990 | 1.008x |
| 731 | queued | 7.616 | 7.649 | 7.650 | 1.004x |
| 731 | graph | 7.862 | 7.876 | 7.871 | 1.001x |
| 731 | graph, queued | 7.633 | 7.651 | 7.651 | 1.002x |
| 19 | device | 7.889 | 7.955 | 8.027 | 1.008x |
| 19 | queued | 7.695 | 7.729 | 7.728 | 1.004x |
| 19 | graph | 7.868 | 7.900 | 7.900 | 1.004x |
| 19 | graph, queued | 7.696 | 7.726 | 7.727 | 1.004x |

Each run passed public intake, the registered pass, contract-facts emission, a fresh replay in an independent process, and a receipt-bound cubin, then:

- **seed 731:** 0 of 8,388,608 words differ from the oracle; bitwise equal to the Model: True; largest difference to the Model 0.000 of the bound (0 words differ); against FP64 0.064 of the bound (eager PyTorch: 0.064). Inputs and guards unchanged after validation and after timing; the post-timing recomputation matches; libm spot check 0 of 64 mismatches.
- **seed 19:** 0 of 8,388,608 words differ from the oracle; bitwise equal to the Model: True; largest difference to the Model 0.000 of the bound (0 words differ); against FP64 0.065 of the bound (eager PyTorch: 0.065). Inputs and guards unchanged after validation and after timing; the post-timing recomputation matches; libm spot check 0 of 64 mismatches.

## Where the gap is

Nsight Compute, one launch each at its locked base clock (`../kernelbench_gemm_layouts/evidence/shared-profiles`):

- KDSL: 10,793,852 cycles, 92.62 % SM throughput, grid 512, 2.37 waves per SM
- cuBLAS `ampere_sgemm_128x64_tn`: 10,796,475 cycles, 92.87 % SM throughput, grid 1024, 2.37 waves per SM

Both kernels run at 92–98% SM throughput, so the FP32 CUDA-core pipes are the ceiling. Under the 300 W cap the wall-clock difference follows the cycle difference, as for #1 and #2.

Records are in `evidence/` (`manifest.json`).

## Reproduce

```sh
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_transposed_b_matmul/tiled.py --output OUT/17-731 \
  --data OUT/data/17-731 --seed 731 --rounds 4 --repetitions 15
python3 -m bench.problems.kernelbench_gemm_layouts.evidence --run OUT/17-731 --data OUT/data/17-731 \
  --package kernelbench_transposed_b_matmul --label seed731
```
