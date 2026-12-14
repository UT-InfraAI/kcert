# KernelBench L1 #11: 4D tensor-matrix FP32 GEMM

This package is part of [#411](https://github.com/ut-infraai/kcert/issues/411) in the [KernelBench campaign](https://github.com/ut-infraai/kcert/issues/264). It computes `torch.einsum("bijl,lk->bijk", A, B)` with `A: [8, 256, 512, 256]` and `B: [256, 768]` in FP32 from `torch.rand`. The upstream model `upstream/11_4D_tensor_matrix_multiplication.py` and the license are pinned to KernelBench `423217d9` (SHA-256 `f4e0b2e7…`).

**Current status (#445): win, 1.427–1.440×, certified to a proved bound (1.14× the tolerance).** The split-TF32 result is in [split-TF32 results](../split_tf32/README.md#results). Refer to [KernelBench results](../../../../../docs/KERNELBENCH_RESULTS.md).

The exact FP32 result follows; #445 supersedes it. **Earlier status: parity (within 1.5%), not a win.** The registered exact pass `contraction.ordered_fp32_tiles` serves it through the operand layouts of #411. See the [shared module](../gemm_layouts/README.md) for the harness, the checks and the other variants.

## Source, contract and numerics

The leading dimensions of A are flattened into 1,048,576 rows over the same words (K = 256). This is the original row-major template (#252), so the pass needed no change for it. The output is 3 GiB. Each output starts at +0 and receives one nearest-even FP32 `math.fma` per increasing K: `LayoutShape(1048576, 768, 256)`.

The contract takes arbitrary initialized FP32 A and B, a write-only C separated from both, and row counts `0..1048576` and K counts `0..256`; the column count is fixed. `source.mlir`, `contract.json` and `witness.json` are the small modeled fixture; `full/` holds the original capacities with a zero-active witness.

**Reference.** torch 2.11.0+cu128 with `allow_tf32=False` and precision `highest`; the eager Model launches `ampere_sgemm_128x64_nn`, `ampere_sgemm_32x32_sliced1x4_nn`, `void cublasLt::splitKreduce_kernel<32, 16, int, float, float, float, float, false, float, float, float, true, false, false>`. The strict order meets the evaluator's `allclose(1e-4, 1e-4)` (below), so no numerical policy is needed (#243).

## Schedule

`[BM,BN,BK,WM,WN,LM,blocks] = [64, 128, 16, 32, 64, 4, 3]`: grid 98,304 by block 128, 151 registers, 25,088 B static shared memory. It is the best tile of the sweep in `../kernelbench_gemm_layouts/evidence/shared-tile-sweeps`.

## Results

Medians in ms over 60 interleaved resident samples per operation and scope. Setup, compilation and transfers are excluded.

| Seed | Scope | KDSL | eager | torch.compile | KDSL vs faster |
| --- | --- | ---: | ---: | ---: | ---: |
| 731 | device | 23.591 | 23.335 | 23.385 | 0.989x |
| 731 | queued | 23.311 | 22.988 | 22.987 | 0.986x |
| 731 | graph | 23.397 | 23.252 | 23.249 | 0.994x |
| 731 | graph, queued | 23.312 | 22.983 | 22.983 | 0.986x |
| 19 | device | 23.881 | 23.671 | 23.763 | 0.991x |
| 19 | queued | 23.621 | 23.327 | 23.289 | 0.986x |
| 19 | graph | 23.860 | 23.525 | 23.526 | 0.986x |
| 19 | graph, queued | 23.631 | 23.311 | 23.323 | 0.986x |

Each run passed public intake, the registered pass, contract-facts emission, a fresh replay in an independent process, and a receipt-bound cubin, then:

- **seed 731:** 0 of 805,306,368 words differ from the oracle; bitwise equal to the Model: False; largest difference to the Model 0.010 of the bound (20,928 words differ); against FP64 0.013 of the bound (eager PyTorch: 0.013). Inputs and guards unchanged after validation and after timing; the post-timing recomputation matches; libm spot check 0 of 64 mismatches.
- **seed 19:** 0 of 805,306,368 words differ from the oracle; bitwise equal to the Model: False; largest difference to the Model 0.010 of the bound (20,703 words differ); against FP64 0.014 of the bound (eager PyTorch: 0.014). Inputs and guards unchanged after validation and after timing; the post-timing recomputation matches; libm spot check 0 of 64 mismatches.

## Where the gap is

Nsight Compute, one launch each at its locked base clock (`../kernelbench_gemm_layouts/evidence/shared-profiles`):

- KDSL: 31,458,321 cycles, 96.48 % SM throughput, grid 98304, 303.41 waves per SM
- cuBLAS `ampere_sgemm_128x64_nn`: 31,013,996 cycles, 97.74 % SM throughput, grid 98304, 227.56 waves per SM
- cuBLAS `ampere_sgemm_32x32_sliced1x4_nn`: 10,739 cycles, 12.23 % SM throughput, grid 96, 0.22 waves per SM
- cuBLAS `void cublasLt::splitKreduce_kernel<32, 16, int, float, float`: 4,804 cycles, 3.90 % SM throughput, grid 48, 0.11 waves per SM

Both kernels run at 92–98% SM throughput, so the FP32 CUDA-core pipes are the ceiling. Under the 300 W cap the wall-clock difference follows the cycle difference, as for #1 and #2.

Records are in `evidence/` (`manifest.json`).

## Reproduce

```sh
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_4d_tensor_matmul/tiled.py --output OUT/11-731 \
  --data OUT/data/11-731 --seed 731 --rounds 4 --repetitions 15
python3 -m bench.problems.kernelbench_gemm_layouts.evidence --run OUT/11-731 --data OUT/data/11-731 \
  --package kernelbench_4d_tensor_matmul --label seed731
```
