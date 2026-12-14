# KernelBench L1 #18: FP32 GEMM with both operands transposed

This package is part of [#411](https://github.com/ut-infraai/kcert/issues/411) in the [KernelBench campaign](https://github.com/ut-infraai/kcert/issues/264). It computes `torch.matmul(A.T, B.T)` with `A: [8192, 2048]` and `B: [4096, 8192]` in FP32 from `torch.rand`. The upstream model `upstream/18_Matmul_with_transposed_both.py` and the license are pinned to KernelBench `423217d9` (SHA-256 `58f61b72…`).

**Status: win, certified to a proved bound (9.19× the evaluator's tolerance; measured 0.42 of it), 1.57–1.58× over the faster PyTorch, with the split-TF32 split-K pipeline at S = 4 (#457, [kernelbench_split_tf32](../split_tf32/README.md#16-and-18-split-k-over-a-transposed-a-457)).** The strict FP32 result below stays at parity (within 2.5%). The registered exact pass `contraction.ordered_fp32_tiles` serves it through the operand layouts of #411. See the [shared module](../gemm_layouts/README.md) for the harness, the checks and the other variants.

## Source, contract and numerics

Both transposed forms combine: `A[k*2048 + row]` and `B[column*8192 + k]`. Each output starts at +0 and receives one nearest-even FP32 `math.fma` per increasing K: `LayoutShape(2048, 4096, 8192, a_transposed=True, b_transposed=True)`.

The contract takes arbitrary initialized FP32 A and B, a write-only C separated from both, and row counts `0..2048` and K counts `0..8192`; the column count is fixed. `source.mlir`, `contract.json` and `witness.json` are the small modeled fixture; `full/` holds the original capacities with a zero-active witness.

**Reference.** torch 2.11.0+cu128 with `allow_tf32=False` and precision `highest`; the eager Model launches `ampere_sgemm_32x128_tt`. The strict order meets the evaluator's `allclose(1e-4, 1e-4)` (below), so no numerical policy is needed (#243).

## Schedule

`[BM,BN,BK,WM,WN,LM,blocks] = [128, 128, 8, 32, 64, 4, 2]`: grid 512 by block 256, 125 registers, 16,896 B static shared memory. It is the best tile of the sweep in `../kernelbench_gemm_layouts/evidence/shared-tile-sweeps`.

## Results

Medians in ms over 60 interleaved resident samples per operation and scope. Setup, compilation and transfers are excluded.

| Seed | Scope | KDSL | eager | torch.compile | KDSL vs faster |
| --- | --- | ---: | ---: | ---: | ---: |
| 731 | device | 8.058 | 7.913 | 7.994 | 0.982x |
| 731 | queued | 7.743 | 7.606 | 7.607 | 0.982x |
| 731 | graph | 8.049 | 7.871 | 7.875 | 0.978x |
| 731 | graph, queued | 7.797 | 7.609 | 7.608 | 0.976x |
| 19 | device | 8.114 | 7.985 | 8.065 | 0.984x |
| 19 | queued | 7.849 | 7.685 | 7.685 | 0.979x |
| 19 | graph | 8.100 | 7.950 | 7.949 | 0.981x |
| 19 | graph, queued | 7.857 | 7.687 | 7.684 | 0.978x |

Each run passed public intake, the registered pass, contract-facts emission, a fresh replay in an independent process, and a receipt-bound cubin, then:

- **seed 731:** 0 of 8,388,608 words differ from the oracle; bitwise equal to the Model: True; largest difference to the Model 0.000 of the bound (0 words differ); against FP64 0.061 of the bound (eager PyTorch: 0.061). Inputs and guards unchanged after validation and after timing; the post-timing recomputation matches; libm spot check 0 of 64 mismatches.
- **seed 19:** 0 of 8,388,608 words differ from the oracle; bitwise equal to the Model: True; largest difference to the Model 0.000 of the bound (0 words differ); against FP64 0.067 of the bound (eager PyTorch: 0.067). Inputs and guards unchanged after validation and after timing; the post-timing recomputation matches; libm spot check 0 of 64 mismatches.

## Where the gap is

Nsight Compute, one launch each at its locked base clock (`../kernelbench_gemm_layouts/evidence/shared-profiles`):

- KDSL: 10,677,479 cycles, 92.67 % SM throughput, grid 512, 2.37 waves per SM
- cuBLAS `ampere_sgemm_32x128_tt`: 10,481,182 cycles, 95.20 % SM throughput, grid 2048, 4.74 waves per SM

Both kernels run at 92–98% SM throughput, so the FP32 CUDA-core pipes are the ceiling. Under the 300 W cap the wall-clock difference follows the cycle difference, as for #1 and #2.

Records are in `evidence/` (`manifest.json`).

## Reproduce

```sh
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_transposed_both_matmul/tiled.py --output OUT/18-731 \
  --data OUT/data/18-731 --seed 731 --rounds 4 --repetitions 15
python3 -m bench.problems.kernelbench_gemm_layouts.evidence --run OUT/18-731 --data OUT/data/18-731 \
  --package kernelbench_transposed_both_matmul --label seed731
```
