# KernelBench FP32 max reduction

This package uses KernelBench Level 1 Problem 49.
The pinned Python source computes `torch.max(x, dim=1)[0]`.
The input shape is `128 x 4096 x 4095`.
The output shape is `128 x 4095`.
The reduction visits the middle dimension of the input.

The input has 2,146,959,360 FP32 elements, or 8,587,837,440 bytes.
The [upstream record](problem.json) retains the commit, source hash, and license hash.
The MIT license retains its original bytes.

## Verified optimization

**Current result (#391):** the narrowed unroll-16 tiled schedule beats both baselines at the original shape.
It measures **5.560 / 5.559 ms** against `torch.compile` 5.627 / 5.621 ms and eager 6.287 / 6.321 ms in two fresh processes (1.011–1.012×).
Outputs are bit-exact on uniform and exceptional inputs.
The record below is the earlier checkpoint.


The shared `loop.map_output_folds/v1` pass maps independent outputs and retains each serial reduction.
The selected full-shape launch is `128 x 1024`.
Fresh confirmation gives 6.338048 ms, compared with 6.201344 ms for the original PyTorch expression.
The candidate is 2.2% slower for the recorded finite periodic input.
The report gives launch choices, proofs, complete native checks,
measurement scope, raw records, and reproduction commands.
The [pass guide](../../../../../docs/OUTPUT_FOLD_MAPPING.md) explains the reusable compiler work.

## Admitted serial baseline

The [source MLIR](source.mlir) has capacity `2 x 4 x 4`.
It uses a flat identity input view and a flat output view.
The source address is `batch*16 + row*4 + column`.
The output address is `batch*4 + column`.
Each output starts with row zero and folds rows one through three in increasing order.

The [contract](contract.json) permits zero through two active batches.
It requires all input view bytes to be initialized and readable.
The output is writable and has a separate allocation.
The [witness](witness.json) includes allocation guards.

The source retains the first maximum on equal comparisons.
It also retains the first NaN's storage bits.
The comparison/select sequence preserves signed-zero and NaN payload bits.
The [typed-loop tutorial](../../../../../docs/TYPED_LOOP_GUIDE.md) explains that sequence.
The [independent oracle](reference.py) checks the same source behavior using storage bits.

The shared `region.typed-serial/v1` admission extension establishes complete modeled execution for every permitted caller.
The kernel package adds no production Rocq theorem.
Admission, typed yields, carried values, result bindings, and empty-range completion are shared compiler capabilities.

## Exact workload shape

full_fixture.py generates the exact KernelBench capacities and caller bounds.
A compact pattern buffer supplies a zero-active satisfiability witness.
It avoids creating an 8 GiB input file for admission.
The source still permits all 128 batches through its contract.
Universal admission follows from the shared checker proof.
The concrete execution probe has zero active batches and four 16-byte observation windows.

```sh
python3 bench/problems/kernelbench_max_reduction/full_fixture.py \
  --output outputs/kernelbench-max-reduction/full-shape
```

The [full-shape record](full-shape-admission.json) reports successful admission and fresh receipt replay.
It contains no native full-shape timing measurement.

## Native correctness checks

Run the receipt-bound small-case checks on the existing host:

```sh
CUDA_VISIBLE_DEVICES=1 \
  <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_max_reduction/native_checks.py \
  --torch --output outputs/kernelbench-max-reduction/serial-native
```

Use the tool environment from the [reproduction guide](../../../../../docs/REPRODUCTION_GUIDE.md#environment).
The script builds and verifies exact compiler emission.
It compares complete initialized input and output allocations, including inactive output cells and guards.
It also compares PyTorch's active output bits.
GPU sharing is authorized for this study.
The script records GPU conditions and process lists and collects correctness evidence only.

The [native record](native-checks.json) contains 24 passing cases on A100 GPU 1.
Coverage includes finite values, equal negative values, signed zeros, quiet and signaling NaNs,
infinities, subnormals, zero active batches, and an empty inner reduction.
These finite checks retain the external parser, source correspondence, lowering, ABI, and device obligations.

## Further optimization passes

The shared mapping request is complete for the documented output-fold fragment.
The experiment records checked full-shape candidates and launch selection.
The existing `loop.map_rectangular/v1` pass retains its straight body limit.
Use `loop.map_output_folds/v1` for readonly serial folds inside output loops.
A parallel fold tree, shared staging, or nested vectorization requires a further verified transformation.
