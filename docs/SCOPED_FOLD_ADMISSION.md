# Launch admission for serial scalar folds

A mapping pass can assign one output to a GPU thread while that thread runs a serial fold.
The output loops use generated block and thread indices.
The inner fold retains its source operations, carried scalar, and yield order.

The shared scoped admission layer can now describe this program.
It checks finite local execution and retains evidence through each small step.
Shared [access analyses](STRUCTURED_FOLD_ACCESS.md) now establish nested caller provenance and check affine output addresses.
The shared [output-fold mapping pass](OUTPUT_FOLD_MAPPING.md) now supplies output ownership through fold boundaries, collective independence, and source refinement.
The public `loop.map_rectangular/v1` pass retains its current straight-line body limit.

## Example: one owner computes one max output

The mapped max program has this structure:

```mlir
%block = gpu.block_id x
%grid = gpu.grid_dim x
%thread = gpu.thread_id x
%threads = gpu.block_dim x
scf.for %batch = %block to %batches step %grid {
  // Derive the batch input and output offsets.
  scf.for %column = %thread to %columns step %threads {
    %first = memref.load %input[%first_index] : memref<32xf32>
    %maximum = scf.for %row = %one to %rows step %one
        iter_args(%acc = %first) -> (f32) {
      // Load the next row and retain the source comparisons and selects.
      scf.yield %next : f32
    }
    memref.store %maximum, %output[%out_index] : memref<8xf32>
  }
}
```

A physical thread can have no columns, one column, or several columns.
Its lower indices depend on the launch.
The checker derives ranges from the launch scope and caller bounds.
It checks the row fold under the resulting batch and column facts.
It requires a defined FP32 accumulator on entry and after each yield.

The same structure can use `arith.addi` and an integer accumulator.
An ordered FP32 sum can also use the shared control certificate.
Its numerical observation and native arithmetic obligations remain separate.

## Compose the evidence

| Module | Responsibility |
| --- | --- |
| [ContextualValueAdmission](../src/analyses/contextual/ContextualValueAdmission.v) | Compose typed terminators, instruction sequences, and finite loops under a context premise |
| [ContextualValueAdmissionTree](../src/analyses/contextual/ContextualValueAdmissionTree.v) | Check the program structure and retain body and continuation certificates |
| [ContextualValueControlAdmission](../src/analyses/contextual/ContextualValueControlAdmission.v) | Preserve admission through loop entry, primitive steps, yields, and result binding |
| [ContextualValueSourceAdmission](../src/analyses/contextual/ContextualValueSourceAdmission.v) | Bind contract-derived parameter facts and compact launch participants |
| [ReadonlyRegion](../src/analyses/readonly/ReadonlyRegion.v) | Check nested readonly effects and prove unchanged memory after successful execution |
| [ReadonlyValueRegion](../src/analyses/readonly/ReadonlyValueRegion.v) | Combine typed completion and unchanged memory in one certificate |

A compiler extension can call `certify_contextual_mapped_value_execution` with the decoded body,
parameter declarations, caller contract, target index width, memory settings, and launch shape.
The returned certificate applies to each valid physical context of that launch.
The checker derives symbolic intervals and stores one structural tree.
Quantified context premises cover every hardware thread through this single tree.

For a fold segment, `certify_readonly_value_region` also checks its memory effect.
Its totality theorem returns defined values and the same memory supplied on entry.
The effect checker traverses nested loops and both branch arms.
The current typed admission checker still rejects branches.
A branch effect result therefore needs separate admission evidence before it can become a completion certificate.

## What a saved fold frame contains

Consider an accumulator `%acc` after several reduction rows.
The active body environment contains the induction index and this carried value.
The saved frame retains:

- The parent environment and its entry facts.
- The identifiers and types for the carried arguments and final results.
- The checked fold body and enclosing continuation.
- The next row, upper bound, and positive step.

At `scf.yield`, the checker supplies evidence that the value is defined and has the declared type.
The control theorem can enter the next iteration or bind the final result in the parent environment.
Body-local bindings stay in their lexical scope.
A decreasing control rank establishes completion.
These arguments apply while other participants make memory changes that preserve the initialized-memory premise.

A statically empty range returns its initial values.
The empty-loop certificate needs no body execution evidence.
The readonly effect query still checks syntax throughout the body, so it can conservatively reject an unreachable write.

## Evidence still needed for the mapping pass

Local completion and readonly effects supply reusable premises for the pass.
The [access analyses](STRUCTURED_FOLD_ACCESS.md) now derive caller allocation provenance for nested loads.
They check affine output addresses and prove separation and distinct-coordinate byte independence.
The mapping invariant must show that each actual output store retains its batch and column owner through fold frames.
Then it must establish complete output coverage, nonconflicting accesses, schedule independence,
and equality with the admitted serial source observations.

The mapping request tracks those obligations.
It also requires retained arithmetic order, compact participants, fresh replay, and receipt-bound native validation.
No mapped reduction candidate is accepted by the public registry at this checkpoint.
No new mapped native result or timing is recorded.

## Validation

The [regression suite](../test/problem/ContextualValueAdmissionRegression.v) contains 25 examples.
It checks FP32 max, integer sum, ordered FP32 sum, nested mixed carries, inactive owners,
and the full `128 x 4096 x 4095` shape with a `128 x 256` launch.
It also checks missing bounds, short input views, incorrect yields, scope conflicts, and nested writes.

Run the proof and focused regression checks with:

```sh
make contextual-value-admission-regression
```

The full-shape example checks symbolic admission.
It does not execute the large input tensor.
The [validation record](SCOPED_FOLD_ADMISSION.md) records this checkpoint's build and audit results.
