# Loops, folds and reductions

This guide shows how KCert admits loops, loop-carried values and reductions, and how it maps them to GPU threads and warps.
You will learn which source shapes the shared admission rules accept, which passes map them, and where each capability stops.

All examples use the Python `Compiler` session from the [quickstart](../get-started/quickstart.md).
Every pass on this page keeps the serial order of the source reduction unless the section says otherwise.

## Nested loops

KCert admits nested `scf.for` loops recursively.
Each loop rule adds the induction interval to the facts of its body.
Index arithmetic rules then derive address intervals from those facts.

This source increments a rectangular region of a sixteen-element buffer with a row stride of four:

```mlir
scf.for %i = %lower to %rows step %step {
  %row = arith.muli %i, %stride : index
  scf.for %j = %lower to %cols step %step {
    %k = arith.addi %row, %j : index
    %x = memref.load %input[%k] : memref<16xi32>
    %y = arith.addi %x, %one : i32
    memref.store %y, %output[%k] : memref<16xi32>
  }
}
```

The caller contract gives `0 <= rows <= 4` and `0 <= cols <= 4`.
Admission derives `0 <= i < 4`, then `0 <= row <= 12`, then `0 <= j < 4`, and finally `0 <= k <= 15`.
These intervals prove that every access stays inside both views, for every permitted caller.

### Read a rejection

Admission is universal over the contract, not over one sample input.
If you widen the contract to `cols <= 5`, the compiler refuses the source:

```json
{"path": [4, 1, 1], "reason": "no-instruction-admission-rule"}
```

The path selects the inner load.
With `i = 3` and `j = 4`, the index `k = 16` is outside the view.
The sample witness can still be valid, but some permitted caller is not.

See [nested-loop guide](https://github.com/ut-infraai/kcert/blob/main/docs/NESTED_LOOP_GUIDE.md) and [`docs/examples/`](https://github.com/ut-infraai/kcert/tree/main/docs/examples) for runnable tutorials.

### Map independent rows

`loop.map_rectangular/v1` maps two independent nested loops to blocks and threads.
The inner body can have readonly row setup, for example one scale load per row:

```python
compiler.apply(compiler.propose("loop.map_rectangular", [3], integers=[2, 2]))
```

The compiler checks ownership, bounds, independence, target limits and candidate admission.
Loops with dependent updates, such as an accumulation into one output element, are outside this pass.

## Loop-carried values

A serial loop can carry scalar values between iterations with `scf.for iter_args` and `scf.yield`.
The shared `region.typed-serial/v1` rule admits these loops.

```mlir
%init = arith.constant 0 : i32
%sum = scf.for %i = %zero to %count step %one
    iter_args(%acc = %init) -> (i32) {
  %x = memref.load %input[%i] : memref<4xi32>
  %next = arith.addi %acc, %x : i32
  scf.yield %next : i32
}
```

The certificate proves that every iteration returns defined values of the declared types and keeps initialized memory valid.
An empty range returns the initial values directly.

| Feature | Current support |
| --- | --- |
| Carry types | `index`, `i1`, `i8`, `i16`, `i32`, `i64`, `f16`, `f32` |
| Several carries | Yes, in a fixed order; each position keeps one type |
| Memref, vector and tensor carries | Not supported |
| General invariant synthesis | Not supported |

### Preserve comparison order

A max reduction must say what happens on ties, signed zeros and NaNs.
KernelBench Level 1 problem 49 uses this fold body:

```mlir
%acc_ordered = arith.cmpf ole, %acc, %acc : f32
%keep_acc = arith.cmpf ole, %x, %acc : f32
%picked = arith.select %keep_acc, %acc, %x : f32
%next = arith.select %acc_ordered, %picked, %acc : f32
scf.yield %next : f32
```

The fold keeps the first maximum on ties and the first NaN it meets, with its exact payload bits.
A later parallel reduction must keep the same selection behavior, or declare a separate numerical relation.

## Readonly conditionals

A readonly `scf.if` runs only one of two complete computations:

```mlir
%selected = scf.if %condition -> (i32) {
  %loaded = memref.load %left[%zero] : memref<1xi32>
  scf.yield %loaded : i32
} else {
  %loaded = memref.load %right[%zero] : memref<1xi32>
  scf.yield %loaded : i32
}
```

Each branch must be readonly.
Loads, scalar arithmetic, bounded readonly loops and nested conditionals are allowed.
Stores, barriers, packet nodes and vector nodes in a branch are refused.

### Skip an expensive function

A `select` evaluates both operands.
To run a declared software exponential only where it is needed, put it in this exact conditional shape:

```mlir
%e = scf.if %c -> (f32) {
  %t = math.exp %x {kcert.arithmetic = "fp32-exp-software/v2"} : f32
  scf.yield %t : f32
} else {
  scf.yield %x : f32
}
```

The compiler decodes this shape as one guarded instruction.
A proof shows that the decoding keeps the meaning of the conditional.
Because the decoded body has no nested control, `loop.parallelize` and `loop.vectorize` accept it.
The ELU and SELU KernelBench sources use this form.
See [math functions](math-functions.md) for the declared exponentials.

## Map output folds to threads

`loop.map_output_folds/v1` maps two output loops to blocks and threads.
Each thread keeps the complete serial fold for each output that it owns.

```python
compiler.apply(compiler.propose("loop.map_output_folds", [5], integers=[2, 8]))
mlir, replay = compiler.artifact()
```

The generated loops have this shape:

```text
batch:  block_id.x  .. batches, step grid_dim.x
column: thread_id.x .. columns, step block_dim.x
row:    one         .. rows,    step one
```

A block can process several batches.
A thread can process several columns, one column or none.
The fold body, comparison order, accumulator and store keep their source operations.

The compiler checks these conditions:

- the output loops start at zero with unit steps;
- the row setup is readonly and does not depend on the column;
- each nested fold is readonly;
- stores after the folds use the checked row-major output address;
- the contract separates the arguments that have conflicting access modes.

An epilogue after the last fold can read and then write one caller buffer once per output, at the same checked index.
Shared independence and confluence proofs extend the result to every complete schedule.
No kernel-specific theorem is necessary.

!!! note "Current limits"
    The public text path supports rank-one identity memrefs and one scalar loop result.
    Nested fold stores, barriers and GPU-dependent fold bodies are refused.
    Parallel reduction trees, shared-memory staging and general layouts need other passes.

### Spread columns across several blocks

`loop.map_output_folds_tiled/v1` assigns the columns of one batch to several blocks.
The three integers are batch groups, threads per block and column tiles:

```python
compiler.apply(compiler.propose(
    "loop.map_output_folds_tiled", [5], integers=[128, 256, 16]))
```

The optional mode strings `static_launch`, `static_grid` and `static_block` replace launch-dimension queries with literals.
All modes use the same ownership and refinement proofs.

## Warp-cooperative reductions

Two passes use warp shuffles and keep a bitwise-equal result.
They do this by running the reduction tree that the source itself writes.

### Fold trees

`loop.warp_fold_tree/v1` maps each output of a strict FP32 row reduction to one 32-lane warp:

```python
c.apply(c.propose('loop.warp_fold_tree', [], integers=[32, warps]))
mlir, replay = c.artifact(argument_metadata='contract-facts')
```

The source must have 32 carries per family, one per lane.
After the fold, it must combine them with the explicit tree `s[j] = s[j] + s[j + h]` for `h = 16, 8, 4, 2, 1`.
Lane `j` runs component `j`, and the tree runs as XOR shuffles.
The pass refuses other lane counts, sequential trees and swapped operands.

### Row softmax

`loop.warp_row_softmax` maps each row of a strict FP32 softmax to a group of `G = 2^levels` lanes.
It has two orders:

| Order | Request | Relation to the source |
| --- | --- | --- |
| `tree` (v1) | `integers=[G, warps], strings=['tree']` | Bitwise equal; combines row statistics with the source's own XOR trees |
| `single` (v2) | `integers=[G, warps], strings=['single']` | A strict FP32 reordering: a max pass, then `exp(x - M)` summed in registers, then a reciprocal |

## Further reading

- [Pass pipelines](pipelines.md): compose several sessions.
- [Pass catalogue](../reference/passes.md): every registered pass.
- Maintainer guides:
  [nested loops](https://github.com/ut-infraai/kcert/blob/main/docs/NESTED_LOOP_GUIDE.md),
  [typed loops](https://github.com/ut-infraai/kcert/blob/main/docs/TYPED_LOOP_GUIDE.md),
  [scalar control](https://github.com/ut-infraai/kcert/blob/main/docs/SCALAR_CONTROL_GUIDE.md),
  [scoped folds](https://github.com/ut-infraai/kcert/blob/main/docs/SCOPED_FOLD_ADMISSION.md),
  [fold access](https://github.com/ut-infraai/kcert/blob/main/docs/STRUCTURED_FOLD_ACCESS.md),
  [output-fold mapping](https://github.com/ut-infraai/kcert/blob/main/docs/OUTPUT_FOLD_MAPPING.md),
  [tiled output-fold mapping](https://github.com/ut-infraai/kcert/blob/main/docs/TILED_OUTPUT_FOLD_MAPPING.md),
  [warp fold trees](https://github.com/ut-infraai/kcert/blob/main/docs/WARP_FOLD_TREE.md) and
  [warp-row softmax](https://github.com/ut-infraai/kcert/blob/main/docs/WARP_ROW_SOFTMAX.md).
