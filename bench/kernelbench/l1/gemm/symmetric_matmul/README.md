# KernelBench L1 #13: GEMM of "symmetric" matrices

This package is [#388](https://github.com/ut-infraai/kcert/issues/388) in the [KernelBench campaign](https://github.com/ut-infraai/kcert/issues/264). It computes `torch.matmul(A, B)` with FP32 `A, B: [4096, 4096]`. The upstream model and license are pinned under `upstream/` to KernelBench `423217d9` (SHA-256 `5ee7c491…`).

**Current status (#445): win, 1.432–1.437×, certified to a proved bound (18.4× the tolerance).** The split-TF32 result is in [split-TF32 results](../split_tf32/README.md#results). Refer to [KernelBench results](../../../../../docs/KERNELBENCH_RESULTS.md).

The exact FP32 result follows; #445 supersedes it. **Earlier status: parity (within 1.4%), not a win.** It shares #1's schedule. Over two seeds and four scopes it runs at **0.986–0.993x** the faster of eager and `torch.compile`; seed 731 gives 7.757 ms against 7.680 ms.

## Inputs and contract

The pinned `get_inputs` does symmetrize. It runs `A = torch.rand(N, N); A = (A + A.T) / 2`, then the same for B. The issue text says the inputs are plain `torch.rand`, but the pinned file symmetrizes. `workload.symmetric_inputs` reproduces that sequence on CPU from one seeded generator.

Neither the contract nor the proof uses symmetry. A and B are arbitrary initialized FP32 words, exactly as in #1, and the source computes the full product.

## Shared with #1

The shape and computation are #1's, so the source is #1's with only the kernel name changed (`kernelbench_symmetric_matmul`). The contract is the same bytes, and the pass and tile are the same: `contraction.ordered_fp32_tiles` with `[64, 128, 8, 32, 64, 4, 3]`. `tiled.py` imports `TILE` from `kernelbench_square_matmul.tiled`.

The tile sweep, profiles, modeled checks and native edge checks are in [#1's package](../square_matmul/README.md). So is the explanation of the gap: about 0.4% fewer cycles than cuBLAS `ampere_sgemm_128x64_nn` at a locked clock, but a 2–3% lower sustained clock at the 300 W cap.

**Numerics.** The strict source equals the pinned Model, which runs cuBLAS `ampere_sgemm_128x64_nn`, bit for bit on all outputs. Against FP64 its largest error is 0.0051, which is 0.050 of the allclose bound (`evidence/seed731-numerics`).

## Results

Medians in ms over 60 interleaved resident samples per operation and scope.

| Seed | Scope | KDSL | eager | torch.compile | KDSL vs faster |
| --- | --- | ---: | ---: | ---: | ---: |
| 731 | device | 7.757 | 7.680 | 7.756 | 0.990x |
| 731 | queued | 7.436 | 7.383 | 7.388 | 0.993x |
| 731 | graph | 7.742 | 7.650 | 7.652 | 0.988x |
| 731 | graph, queued | 7.436 | 7.422 | 7.383 | 0.993x |
| 19 | device | 7.671 | 7.597 | 7.671 | 0.990x |
| 19 | queued | 7.357 | 7.303 | 7.303 | 0.993x |
| 19 | graph | 7.654 | 7.567 | 7.550 | 0.986x |
| 19 | graph, queued | 7.357 | 7.301 | 7.302 | 0.992x |

Each seed's run passed these checks:
- **Pipeline:** fresh replay and a receipt-bound cubin.
- **Outputs:** all 16,777,216 outputs match the CPU ordered-FMA oracle and the Model bit for bit.
- **Memory:** inputs and guards are unchanged after validation and after timing.

## Reproduce

```sh
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_symmetric_matmul/tiled.py \
  --output OUT/symmetric-731 --data OUT/data/symmetric-731 --seed 731 --rounds 4 --repetitions 15
```
