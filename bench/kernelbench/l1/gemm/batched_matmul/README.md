# KernelBench L1 #3: batched FP32 GEMM

This package is part of [#411](https://github.com/ut-infraai/kcert/issues/411) in the [KernelBench campaign](https://github.com/ut-infraai/kcert/issues/264). It computes `torch.bmm(A, B)` with `A: [128, 512, 1024]` and `B: [128, 1024, 2048]` in FP32 from `torch.rand`. The upstream model `upstream/3_Batched_matrix_multiplication.py` and the license are pinned to KernelBench `423217d9` (SHA-256 `310fb3bd…`).

**Current status (#445): win, 1.487–1.498×, certified to a proved bound (4.58× the tolerance).** The split-TF32 result is in [split-TF32 results](../split_tf32/README.md#results). Refer to [KernelBench results](../../../../../docs/KERNELBENCH_RESULTS.md).

The exact FP32 result follows; #445 supersedes it. **Earlier status: parity (within 1%), not a win.** The registered exact pass `contraction.ordered_fp32_tiles` serves it through the operand layouts of #411. See the [shared module](../gemm_layouts/README.md) for the harness, the checks and the other variants.

## Source, contract and numerics

The 128 batches are flattened into 65,536 output rows: A and C are row-major `[65536, 1024]` and `[65536, 2048]`. The row prefix computes `bq = row / 512` and `bbat = bq * (1024*2048)`, and every B index adds `bbat`. The tile row 64 divides the batch, so every tile stages one batch's B window (`gt_row_base_batch`). Each output starts at +0 and receives one nearest-even FP32 `math.fma` per increasing K: `LayoutShape(65536, 2048, 1024, batch_rows=512)`.

The contract takes arbitrary initialized FP32 A and B, a write-only C separated from both, and row counts `0..65536` (whole and partial batches) and K counts `0..1024`; the column count is fixed. `source.mlir`, `contract.json` and `witness.json` are the small modeled fixture; `full/` holds the original capacities with a zero-active witness.

**Reference.** torch 2.11.0+cu128 with `allow_tf32=False` and precision `highest`; the eager Model launches `ampere_sgemm_128x128_nn`. The strict order meets the evaluator's `allclose(1e-4, 1e-4)` (below), so no numerical policy is needed (#243).

## Schedule

`[BM,BN,BK,WM,WN,LM,blocks] = [64, 128, 8, 32, 64, 4, 2]`: grid 16,384 by block 128, 137 registers, 12,544 B static shared memory. It is the best tile of the sweep in `../kernelbench_gemm_layouts/evidence/shared-tile-sweeps`.

## Results

Medians in ms over 60 interleaved resident samples per operation and scope. Setup, compilation and transfers are excluded.

| Seed | Scope | KDSL | eager | torch.compile | KDSL vs faster |
| --- | --- | ---: | ---: | ---: | ---: |
| 731 | device | 15.086 | 14.998 | 15.172 | 0.994x |
| 731 | queued | 14.850 | 14.717 | 14.715 | 0.991x |
| 731 | graph | 15.059 | 14.921 | 14.924 | 0.991x |
| 731 | graph, queued | 14.849 | 14.716 | 14.731 | 0.991x |
| 19 | device | 15.368 | 15.255 | 15.387 | 0.993x |
| 19 | queued | 15.060 | 14.943 | 14.921 | 0.991x |
| 19 | graph | 15.354 | 15.217 | 15.219 | 0.991x |
| 19 | graph, queued | 15.036 | 14.926 | 14.930 | 0.993x |

Each run passed public intake, the registered pass, contract-facts emission, a fresh replay in an independent process, and a receipt-bound cubin, then:

- **seed 731:** 0 of 134,217,728 words differ from the oracle; bitwise equal to the Model: True; largest difference to the Model 0.000 of the bound (0 words differ); against FP64 0.027 of the bound (eager PyTorch: 0.027). Inputs and guards unchanged after validation and after timing; the post-timing recomputation matches; libm spot check 0 of 64 mismatches.
- **seed 19:** 0 of 134,217,728 words differ from the oracle; bitwise equal to the Model: True; largest difference to the Model 0.000 of the bound (0 words differ); against FP64 0.024 of the bound (eager PyTorch: 0.024). Inputs and guards unchanged after validation and after timing; the post-timing recomputation matches; libm spot check 0 of 64 mismatches.

## Where the gap is

Nsight Compute, one launch each at its locked base clock (`../kernelbench_gemm_layouts/evidence/shared-profiles`):

- KDSL: 20,486,044 cycles, 97.49 % SM throughput, grid 16384, 50.57 waves per SM
- cuBLAS `ampere_sgemm_128x128_nn`: 20,299,937 cycles, 98.12 % SM throughput, grid 8192, 37.93 waves per SM

Both kernels run at 92–98% SM throughput, so the FP32 CUDA-core pipes are the ceiling. Under the 300 W cap the wall-clock difference follows the cycle difference, as for #1 and #2.

Records are in `evidence/` (`manifest.json`).

## Reproduce

```sh
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_batched_matmul/tiled.py --output OUT/3-731 \
  --data OUT/data/3-731 --seed 731 --rounds 4 --repetitions 15
python3 -m bench.problems.kernelbench_gemm_layouts.evidence --run OUT/3-731 --data OUT/data/3-731 \
  --package kernelbench_batched_matmul --label seed731
```
