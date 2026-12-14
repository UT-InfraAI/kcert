# Map independent output folds

`loop.map_output_folds/v1` maps two serial output loops to blocks and threads.
Each thread retains the serial fold that computes its assigned output.
The compiler checks the source, the caller contract, and the selected launch.
It returns a source refinement certificate with the accepted candidate.

## Example

KernelBench L1-049 computes a maximum over the middle dimension of an FP32 input.
Its small source uses this structure:

```mlir
scf.for %batch = %zero to %batches step %one {
  %base = arith.muli %batch, %batch_pitch : index
  %out_base = arith.muli %batch, %columns : index
  scf.for %column = %zero to %columns step %one {
    %first_index = arith.addi %base, %column : index
    %first = memref.load %input[%first_index] : memref<32xf32>
    %maximum = scf.for %row = %one to %rows step %one
        iter_args(%acc = %first) -> (f32) {
      // Load this row and select the next accumulator.
      scf.yield %next : f32
    }
    %out_index = arith.addi %out_base, %column : index
    memref.store %maximum, %output[%out_index] : memref<8xf32>
  }
}
```

The complete [source](../bench/problems/kernelbench_max_reduction/source.mlir)
retains the first equal maximum and the first NaN's storage bits.
The caller [contract](../bench/problems/kernelbench_max_reduction/contract.json)
requires initialized readable input, writable output, bounded batches, and separate allocations.

Apply the pass through the public compiler:

```python
from pathlib import Path
import json
from kcert import Session

package = Path("bench/problems/kernelbench_max_reduction")
s0 = Session(
    (package / "source.mlir").read_bytes(),
    json.loads((package / "contract.json").read_text()),
    witness=json.loads((package / "witness.json").read_text()),
    target="a100@v0",
    device="example-a100",
)
stage = s0.stages()[0].id
s1 = s0.lower(stage, "loop.map_output_folds", at=[5], groups=2, block=8)
mlir = s1.emit_one(stage)
recipe = s1.recipe()
```

Site `[5]` selects the outer loop after the five constant instructions.
The pass produces four GPU coordinate queries and these loop ranges:

```text
batch:  block_id.x  .. batches, step grid_dim.x
column: thread_id.x .. columns, step block_dim.x
row:    one         .. rows,    step one
```

The fold body, comparison order, accumulator, and output store retain their source operations.
Blocks can process more than one batch.
Threads can process more than one column.
Inactive owners complete without a store.

## What the compiler checks

The two output loops start at zero and use unit source strides.
Their bounds and IDs satisfy the checked rectangular skeleton.
The row setup uses readonly scalar instructions and does not depend on the column.
The retained output body is context independent and has bounded SSA identities.
The outer and inner output loops may retain the existing single bounded
intrinsic unroll annotation. Its count must be 2..64; other operation attributes
reject. The annotation erases from decoded semantics and remains on the emitted
loop header. See the shared composition request.
Each nested fold is readonly.
Stores outside the folds use the checked row-major output address.

Typed contextual admission proves local completion for every admitted caller and valid thread context.
Caller allocation provenance and contract separation exclude conflicts between different arguments.
Affine output addresses and residue ownership exclude conflicts between owners using the same output argument.

A caller buffer can be read once and written once per output in the straight-line epilogue after the last fold.
The load must precede the store, and both must have the same checked affine index.
The buffer must have an initialized readable view and a writable view through the same argument.
Reads of that argument in row setup or inside a fold are refused.
The same rule applies to the tiled mapping with its checked strided store index.
[OutputFoldEpilogue.v](../src/analyses/mapping/OutputFoldEpilogue.v) checks the source restrictions.
[FoldEpilogueEvents.v](../src/analyses/execution/FoldEpilogueEvents.v) connects each executing read to the affine index.
The [batch-norm source-API test](../test/compiler/test_batch_norm_fold_source_api.py) covers the serial stats and final shifted-split reduction with both running-stat updates.
A scoped fold frame retains the output owner's current bindings through nested loop continuations.
The complete-launch constructor supplies participants without enumerating them in the checker.

Canonical execution preserves each source output computation.
The shared collective independence and confluence proofs extend that result to every complete candidate schedule.
The certificate preserves caller observations and establishes candidate completion on the admitted source domain.
No kernel-specific production theorem is required.

## Shared implementation

| Layer | Files | Purpose |
| --- | --- | --- |
| Structured execution | [StructuredBodyCorrespondence.v](../src/analyses/execution/StructuredBodyCorrespondence.v), [StructuredMappingRefinement.v](../src/analyses/mapping/StructuredMappingRefinement.v) | Transport a retained structured body between contexts and reuse the canonical scheduler |
| Fold scope | [ScopedFoldFrame.v](../src/analyses/execution/ScopedFoldFrame.v), [FoldControlOwnership.v](../src/analyses/execution/FoldControlOwnership.v), [FoldIndexOwnership.v](../src/analyses/execution/FoldIndexOwnership.v) | Preserve the owner and affine facts above the enclosing output-loop boundary |
| Actual accesses | [FoldAccessEvents.v](../src/analyses/execution/FoldAccessEvents.v), [FoldAccessIndependence.v](../src/analyses/execution/FoldAccessIndependence.v) | Connect successful memory events to checked caller allocations and output slots |
| Collective evidence | [ContextualValueCollectiveAdmission.v](../src/analyses/contextual/ContextualValueCollectiveAdmission.v), [IndependentCollectiveAdmission.v](../src/analyses/admission/IndependentCollectiveAdmission.v), [FoldCollectiveIndependence.v](../src/analyses/collective/FoldCollectiveIndependence.v) | Derive progress, completion, conflict freedom, and phase admission |
| Public pass | [loop_output_fold/](../src/forms/loop_output_fold/) | Check normalized rewrites and construct the source refinement step |

The integer sum [fixture](../test/compiler/fixtures/output_folds/integer_sum/source.mlir)
uses the same pass with an integer carry and a different inner operation.
Formal examples also exercise ordered FP32 addition.

## Current limits

The public text path uses rank-one identity memrefs and one scalar loop result.
It requires separation between distinct arguments with conflicting access modes and the supported row-major output address.
Nested fold stores, barriers, GPU-dependent fold bodies, and untracked derived views are rejected.
The outer output body has the documented leaf operations and readonly `scf.for` folds.
Text intake for `scf.if` needs a separate extension.

The pass retains the serial reduction order.
Parallel reduction trees, shared staging, nested vectorization, and general layouts need additional verified passes.
Native parser, backend, driver, and hardware correspondence remain external obligations of the conditional model.

## Native validation and timing

Use [native_checks.py](../bench/problems/kernelbench_max_reduction/native_checks.py)
for complete small-buffer checks, including NaNs and signed zeros.
Use the [experiment](../bench/problems/kernelbench_max_reduction/optimizations/output_folds/experiment.py)
for explicit full-shape launch choices, independent replay, receipt-bound native builds, and resident measurements.
The benchmark records the physical GPU UUID even when CUDA renumbers the device.
An explicit sharing option permits measurements on an authorized shared GPU and records the process state.
For exact-storage sources, the benchmark's explicit output scale controls comparison and timing metadata.
The compiler certificate and native byte-comparison policy retain their checked source behavior.

The [column-tiled variant](TILED_OUTPUT_FOLD_MAPPING.md) assigns one batch's independent columns to several physical blocks while retaining the same source fold.
