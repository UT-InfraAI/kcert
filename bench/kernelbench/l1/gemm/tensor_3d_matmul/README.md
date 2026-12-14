# KernelBench L1 #10: 3D tensor-matrix FP32 GEMM

This package is part of [#411](https://github.com/ut-infraai/kcert/issues/411) in the [KernelBench campaign](https://github.com/ut-infraai/kcert/issues/264). It computes `torch.matmul(A, B)` with `A: [16, 1024, 2048]` and `B: [2048, 768]` in FP32 from `torch.rand`. The upstream model `upstream/10_3D_tensor_matrix_multiplication.py` and the license are pinned to KernelBench `423217d9` (SHA-256 `bd4013a4…`).

**Current status (#445): win, 1.379–1.403×, certified to a proved bound (9.17× the tolerance).** The split-TF32 result is in [split-TF32 results](../split_tf32/README.md#results). Refer to [KernelBench results](../../../../../docs/KERNELBENCH_RESULTS.md).

The exact FP32 result follows; #445 supersedes it. **Earlier status: parity (within 3%), not a win.** The registered exact pass `contraction.ordered_fp32_tiles` serves it through the operand layouts of #411. See the [shared module](../gemm_layouts/README.md) for the harness, the checks and the other variants.

## Source, contract and numerics

The leading dimensions of A are flattened into 16,384 rows over the same words. This is the original row-major template (#252) at this shape, so the pass needed no change for it. Each output starts at +0 and receives one nearest-even FP32 `math.fma` per increasing K: `LayoutShape(16384, 768, 2048)`.

The contract takes arbitrary initialized FP32 A and B, a write-only C separated from both, and row counts `0..16384` and K counts `0..2048`; the column count is fixed. `source.mlir`, `contract.json` and `witness.json` are the small modeled fixture; `full/` holds the original capacities with a zero-active witness.

**Reference.** torch 2.11.0+cu128 with `allow_tf32=False` and precision `highest`; the eager Model launches `ampere_sgemm_128x32_nn`. The strict order meets the evaluator's `allclose(1e-4, 1e-4)` (below), so no numerical policy is needed (#243).

## Schedule

`[BM,BN,BK,WM,WN,LM,blocks] = [64, 128, 8, 32, 64, 4, 2]`: grid 1,536 by block 128, 137 registers, 12,544 B static shared memory. It is the best tile of the sweep in `../kernelbench_gemm_layouts/evidence/shared-tile-sweeps`.

## Results

Medians in ms over 60 interleaved resident samples per operation and scope. Setup, compilation and transfers are excluded.

| Seed | Scope | KDSL | eager | torch.compile | KDSL vs faster |
| --- | --- | ---: | ---: | ---: | ---: |
| 731 | device | 3.033 | 2.976 | 3.044 | 0.981x |
| 731 | queued | 2.883 | 2.808 | 2.807 | 0.974x |
| 731 | graph | 3.019 | 2.944 | 2.944 | 0.975x |
| 731 | graph, queued | 2.883 | 2.808 | 2.808 | 0.974x |
| 19 | device | 3.100 | 3.035 | 3.109 | 0.979x |
| 19 | queued | 2.885 | 2.821 | 2.821 | 0.978x |
| 19 | graph | 3.085 | 3.001 | 3.001 | 0.973x |
| 19 | graph, queued | 2.885 | 2.821 | 2.822 | 0.978x |

Each run passed public intake, the registered pass, contract-facts emission, a fresh replay in an independent process, and a receipt-bound cubin, then:

- **seed 731:** 0 of 12,582,912 words differ from the oracle; bitwise equal to the Model: True; largest difference to the Model 0.000 of the bound (0 words differ); against FP64 0.036 of the bound (eager PyTorch: 0.036). Inputs and guards unchanged after validation and after timing; the post-timing recomputation matches; libm spot check 0 of 64 mismatches.
- **seed 19:** 0 of 12,582,912 words differ from the oracle; bitwise equal to the Model: True; largest difference to the Model 0.000 of the bound (0 words differ); against FP64 0.033 of the bound (eager PyTorch: 0.033). Inputs and guards unchanged after validation and after timing; the post-timing recomputation matches; libm spot check 0 of 64 mismatches.

## Where the gap is

Nsight Compute, one launch each at its locked base clock (`../kernelbench_gemm_layouts/evidence/shared-profiles`):

- KDSL: 4,097,241 cycles, 92.46 % SM throughput, grid 1536, 4.74 waves per SM
- cuBLAS `ampere_sgemm_128x32_nn`: 4,010,298 cycles, 94.59 % SM throughput, grid 3072, 7.11 waves per SM

Both kernels run at 92–98% SM throughput, so the FP32 CUDA-core pipes are the ceiling. Under the 300 W cap the wall-clock difference follows the cycle difference, as for #1 and #2.

Records are in `evidence/` (`manifest.json`).

## Reproduce

```sh
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_3d_tensor_matmul/tiled.py --output OUT/10-731 \
  --data OUT/data/10-731 --seed 731 --rounds 4 --repetitions 15
python3 -m bench.problems.kernelbench_gemm_layouts.evidence --run OUT/10-731 --data OUT/data/10-731 \
  --package kernelbench_3d_tensor_matmul --label seed731
```
