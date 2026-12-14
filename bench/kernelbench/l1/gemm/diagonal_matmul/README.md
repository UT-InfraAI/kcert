# KernelBench FP32 row scaling

This package uses KernelBench Level 1 Problem 12.
The pinned source computes `A.unsqueeze(1) * B`.
Each output element is `C[i,j] = A[i] * B[i,j]`.
The full workload has 4096 rows and 4096 columns.
Each matrix has 16,777,216 FP32 elements.

**Current result (2026-10-26, #389):** the flat vector study meets the target. Its flat source computes `C[k] = A[k / 4096] * B[k]` and uses registered `loop.parallelize [4096, 1024]` and width-four `loop.vectorize`. It measures 0.0837 ms per graph replay against 0.0851 ms for `torch.compile` and 0.0920 ms for eager (1.017×, queued scope), and is 1.023× faster in single-replay captured events. Two evaluator trials agree. The rectangular checkpoint below is historical.

The [upstream record](problem.json) identifies the source commit, exact source hash, and MIT license.
The upstream source and license retain their exact fetched bytes.

## Serial source and caller contract

The [serial MLIR](source.mlir) uses two loops and rank-one views.
Its small capacity is four rows with four columns.
The source loads one scale per row and multiplies each matrix element by that scale.
The index expression is `i*4 + j`.

The [contract](contract.json) permits zero through four active rows.
Both inputs are readable and initialized.
The output is writable and has a separate allocation from each input.
The inputs can share an allocation.
The [witness](witness.json) includes initialized allocation padding.

The compiler derives source admission and applies `loop.map_rectangular/v1`.
Its shared proofs establish complete modeled observation refinement for every valid caller.
This package adds no kernel-specific production theorem.
The [pass guide](../../../../../src/forms/loop_rectangular/README.md) gives the exact supported fragment.

## Full workload experiment

The experiment creates a separate admitted source with full-capacity views and a constant pitch of 4096.
It freezes that source, its caller contract, and its seeded FP32 input files before candidate construction.
The satisfiability witness uses zero active rows.
The measured caller uses all 4096 rows.

Run the initial choices on the pinned A100 host:

```sh
python3 bench/problems/kernelbench_diagonal_matmul/optimizations/rectangular/experiment.py \
  --output outputs/kernelbench-diagonal-matmul/rectangular \
  --label initial --shape 108x256 --shape 4096x256
```

Each candidate uses a public pass proposal, fresh receipt replay, and a receipt-bound native build.
Complete finite comparisons include inputs, output, inactive rows, and 32-byte allocation tails.
The independent CPU oracle uses FP32 multiplication on finite inputs.
The shared native edge record covers arithmetic special values.

The experiment compares resident PyTorch output and allocating PyTorch output.
It records GPU event times and synchronized host times separately.
Compilation, setup, correctness checks, and transfers occur outside timed calls.
Finite native checks retain the external correspondence and numerical execution coupling obligations.

The checkpoint report records the completed timing comparison and 24 complete native confirmation checks.
The selected `4096 x 512` launch has an event median of 0.096256 ms.
Resident PyTorch has an event median of 0.097280 ms.
Their sample ranges overlap.
The selection record binds the chosen artifacts and evidence.
Use `--validate-only` to repeat correctness checks without collecting timing samples.
Use `--confirm` to confirm selected launches after the initial timing comparison.
