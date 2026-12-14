# KernelBench FP32 minimum reduction

This package implements pinned KernelBench Level 1 problem 53.
The upstream source calls `torch.min(x, dim=1)[0]`.
The original input shape is `128 x 4096 x 4095` and the output shape is `128 x 4095`.
[problem.json](problem.json) records the revision, SHA-256 hashes, and MIT license.

The [small source](source.mlir) uses two batches, four rows, and four columns.
Input address `(batch*rows + row)*columns + column` flattens the contiguous tensor.
Output address `batch*columns + column` flattens the output.
Row zero initializes each output. The fold visits subsequent rows in increasing order.
An ordered `acc <= x` comparison retains the first equal minimum.
A separate `acc <= acc` comparison retains the first NaN's original storage bits.
Selection preserves signed zero and NaN payloads. There is no floating arithmetic or relaxed policy.
The input MLIR defines this exact storage behavior.
[PyTorch documents first-minimum indices](https://docs.pytorch.org/docs/2.11/generated/torch.min.html).
PyTorch agreement is tested for recorded callers; its API does not guarantee every NaN payload bit.

The [contract](contract.json) requires initialized readable input, separate writable output,
four-byte alignment, and zero through two active batches.
The full-shape generator retains all 128 batches in the original contract.
Its zero-active compact witness establishes satisfiability without executing a billion-element serial probe.
The [independent oracle](reference.py) selects original storage encodings.

**Current result (#60):** the narrowed unroll-16 tiled schedule measures **5.561 / 5.559 ms**.
That is against `torch.compile` 5.635 / 5.632 ms and eager 6.299 / 6.312 ms in two fresh processes (1.013×), with bit-exact outputs.
The paragraphs below record the earlier column-tiles checkpoint.

The selected checked plan uses `loop.map_output_folds_tiled/v1` at site `[5]`,
integers `[128,1024,4]`, and strings `["static_grid"]`.
The shared pass maps independent columns to four physical blocks per batch and specializes
the checked grid dimension while retaining the block-dimension query and row order.
Typed-loop admission and output-fold refinement remain in the shared compiler.
This workload requires no kernel-specific production theorem or new target premise.

The selected 512-block, 1024-thread launch measures 5.683200 ms in fresh full-shape confirmation.
PyTorch eager measures 6.171648 ms; `torch.compile` measures 5.636608 ms.
The remaining median gap is 0.83%, with overlapping sample ranges.
The continuation report records the shared proofs,
69 complete original-shape comparisons, 720 small native callers, failed hypotheses,
raw samples, and the latency graph. The initial study
retains the prior mapping and its 13.1% compiled gap as a historical checkpoint.

Run with the [pinned toolchain](../../../../../docs/REPRODUCTION_GUIDE.md#environment):

```sh
PYTHONPATH=. python3 bench/problems/kernelbench_min_reduction/run.py \
  --output outputs/kernelbench-min-reduction/model
PYTHONPATH=. python3 bench/problems/kernelbench_min_reduction/full_fixture.py \
  --output outputs/kernelbench-min-reduction/full-shape
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 \
  bench/problems/kernelbench_min_reduction/native_checks.py --torch --grid 2 --block 8 \
  --output outputs/kernelbench-min-reduction/mapped-native
```

The experiment builds explicit checked launches,
replays them in a fresh process, compares complete allocations, and measures resident calls.
Default input generation creates every original-shape value with a seeded uniform FP32 distribution.
It uses the upstream distribution with a different RNG. NumPy checks every output.
The optional periodic input is a separate development workload.
Generated inputs, binaries, receipts, and raw records remain under `outputs/`.
Native evidence retains parser, printer, backend, ABI, driver, and device correspondence premises.
