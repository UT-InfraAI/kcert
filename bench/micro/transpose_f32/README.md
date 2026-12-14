# Exact FP32 storage transpose

This current source package computes `output[column * height + row] = input[row * width + column]`.
The input and output are flattened, contiguous matrices.
The input MLIR supplies two serial loops and defines their execution order.
The package adds no production Rocq kernel theorem.

## Contract and example

Height and width can each range from zero through 16, inclusive.
The views each have a fixed capacity of 256 FP32 elements.
The active input contains `height * width` elements in row order.
The active output contains the transposed matrix in row order.
The contract requires four-byte alignment, initialized input capacity, a readable input, a writable output, and separate allocations.

For a 2-by-3 input, the values are arranged as follows:

```text
input:                 output:
a b c                  a d
d e f                  b e
                       c f
```

The operation copies storage bits.
It preserves signaling NaN bits, NaN payloads, both zero signs, subnormals, and infinities.
The native observation descriptor is `exact-initialized-bytes/v1`.
Input bytes, inactive output bytes, guard bytes after each view, and an extra unused allocation remain exact.
The witness uses 256 distinct raw FP32 bit patterns and initialized output sentinels.
Distinct active words help detect address permutations in the full-capacity case.

## Run the compiler workflow

Build the public compiler with the [pinned tools](../../../docs/REPRODUCTION_GUIDE.md#environment).
Then run these commands from the repository root:

```sh
python3 test/compiler/test_transpose_source_api.py
python3 bench/problems/transpose_f32/run.py
```

The runner admits the source and checks eleven shapes.
These include zero dimensions, one row, one column, non-square matrices, and the full 16-by-16 capacity.
It checks both the original source and the transformed candidate against an independent raw-byte reference.
It replays each emitted program in a fresh compiler session.

The [plan](plan.json) applies `integer.multiply.swap/v1` at `[2, 0]` and `integer.add.swap/v1` at `[2, 1, 0]`.
Both passes use existing shared proofs.
They exchange index operands without changing loop order or launch dimensions.
The plan exercises the checked transformation workflow and has no performance claim.

For example, the first pass changes this instruction:

```mlir
%input_row = arith.muli %row, %width : index
```

The candidate uses this instruction:

```mlir
%input_row = arith.muli %width, %row : index
```

On the authorized A100 host, run:

```sh
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/transpose_f32/run.py --native
```

Select a Python environment with NumPy and the pinned native tools on its path.
The runner obtains the actual device UUID, builds each exact emission, checks build receipts, and compares complete initialized allocations.
Generated MLIR, replay records, native receipts, and `validation.json` appear under `outputs/transpose-f32/`.
Native checks retain the external compiler, ABI, and device conformance premises.

## Validation record

The [native check record](native-checks.json) records 22 successful A100 comparisons across the original and transformed stages.
All eleven shapes passed with complete initialized allocation observations.
Five public API regression tests also passed, including invalid callers, capacity and initialization checks, fresh replay, emission verification, and unsupported mapping rejection.
The migration required no new production Rocq theorem or machine-model premise.

## Current limits and next optimization

The launch has one block and one thread.
The existing flat parallelizer accepts a narrower direct-access body.
The current rectangular mapper requires a constant column pitch and row-major element accesses.
This source has a runtime width and a transposed output address, so both mapping requests are rejected.
Public regressions check these rejections and preserve the current candidate.

The shared extension request gives expected mapped MLIR and its generic proof obligations.
A parallel transpose will require reusable access and ownership support for the transposed affine index.
A tile pass can then add shared storage and coalesced transfers, with its own checked transformation proof.
Keep those proofs in shared compiler modules.

The 16-by-16 capacity is an initial workflow baseline.
During migration, a 128-by-128-capacity source passed admission, but a complete modeled observation exceeded a 120-second request budget with a 3-by-5 active shape.
Larger complete observations require interpreter and observation-cost work before a reproducible large benchmark.
No latency comparison is reported for this package.

Older dynamic-memref examples and unused `Problem.v` records were removed from the active tree; prior contents remain in Git history at revision `27dc4e4`.
