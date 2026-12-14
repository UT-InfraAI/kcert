# Access evidence for nested scalar folds

The compiler can derive caller allocation provenance for loads and stores at every source depth.
It can also check affine output addresses after a readonly scalar fold.
These shared analyses support the registered [independent-output mapping pass](OUTPUT_FOLD_MAPPING.md).
The existing rectangular pass retains its previous fragment.

## Example: strided max

One batch and column select one output. Its owner reads all reduction rows.
This fragment retains the source comparison and selection order:

```mlir
%first_index = arith.addi %input_base, %column : index
%first = memref.load %input[%first_index] : memref<32xf32>
%maximum = scf.for %row = %one to %rows step %one
    iter_args(%acc = %first) -> (f32) {
  %offset = arith.muli %row, %columns : index
  %row_base = arith.addi %input_base, %offset : index
  %index = arith.addi %row_base, %column : index
  %value = memref.load %input[%index] : memref<32xf32>
  %acc_ordered = arith.cmpf ole, %acc, %acc : f32
  %keep_acc = arith.cmpf ole, %value, %acc : f32
  %picked = arith.select %keep_acc, %acc, %value : f32
  %next = arith.select %acc_ordered, %picked, %acc : f32
  scf.yield %next : f32
}
%out_index = arith.addi %output_base, %column : index
memref.store %maximum, %output[%out_index] : memref<8xf32>
```

For four columns, `%output_base` is `batch * 4`.
The store address is therefore `batch * 4 + column`.
The input load address changes on each reduction row.
Each load still uses the caller's input allocation.
The contract declares input/output separation.
This separation establishes that any input read cannot conflict with an output store.

The integer sum fixture uses the same access structure with an integer accumulator.
An ordered FP32 sum also uses these queries. Its numerical observation obligations remain separate.

## Evidence layers

| Layer | Evidence | Shared implementation |
| --- | --- | --- |
| Caller binding | Fresh results preserve existing bindings; typed results return to the saved parent environment | [StructuredBindingFrame](../src/analyses/execution/StructuredBindingFrame.v) |
| Residual execution | Each active region and saved frame belongs to the source; caller bindings survive each successful step | [StructuredControlFrame](../src/analyses/execution/StructuredControlFrame.v) |
| Access provenance | Each actual access has a checked caller argument, storage width, and mode | [StructuredFootprints](../src/analyses/execution/StructuredFootprints.v) |
| Read/store independence | Checked separation clauses imply no byte conflict for actual accesses within caller memory | [StructuredFootprints](../src/analyses/execution/StructuredFootprints.v) |
| Output address | Affine facts survive completed folds; enclosing stores use the checked row-major address | [OutputFoldAccess](../src/analyses/mapping/OutputFoldAccess.v) |
| Write/write independence | Distinct batch/column coordinates imply distinct output byte slots | [OutputFoldAccess](../src/analyses/mapping/OutputFoldAccess.v), [RectangularOwnership](../src/analyses/mapping/RectangularOwnership.v) |

Admission establishes bounds, defined values, and completion.
These access analyses compose with that evidence.
They require no kernel-specific production proof.

## Follow a read through saved frames

`structured_control_frame root P control` stores three facts for a running thread:

1. Its active region is a part of the source `root`.
2. Its active environment satisfies the property `P`.
3. Each saved parent environment satisfies `P`, and its body and continuation belong to `root`.

For caller provenance, use `P = parameter_environment parameters values`.
This property binds each source parameter to the corresponding caller value.
It remains true when an environment gains fresh SSA bindings.

Loop entry adds a fresh induction index and carried arguments.
A yield either enters another iteration or binds final results in the saved parent environment.
The parent keeps its caller bindings. The fold's local identifiers leave scope.
The frame theorem covers arbitrary loop nesting and branches.
The current scoped typed-admission checker still requires separate branch support.

`structured_execution_frame` preserves this invariant through any successful execution prefix.
`structured_caller_execution_event` starts from attached caller arguments and derives a footprint for the next actual access.
Its premises include a valid caller contract, distinct parameter identifiers, a successful source query,
a valid execution context, and the actual execution prefix.

A footprint records an argument position, storage width, extent, and read/write mode.
The event relation ties those fields to the runtime allocation and access event.
The relation permits the input read offset to vary with the reduction row.
The separate admission certificate establishes that the offset is valid.

## Check separation

The query `caller_footprints_separatedb schema reads writes` checks the relevant pairs.
Two reads can share an allocation. A pair that contains a write requires a declared allocation separation.
The proof uses the contract's actual allocation bindings and access intervals.
Either order of a separation clause is accepted.

For the max source, the nested query returns two read footprints for argument zero
and one write footprint for argument one.
A separation clause `[0, 1]` supplies the read/store premise.
Missing separation causes rejection by this query.
The initial fragment checks direct accesses through identity rank-one caller views.
A load through a derived cast or subview requires a later provenance extension.

Two stores to the same output allocation use the output ownership proof.
Their batch/column coordinates must differ, and both columns must be within the positive output pitch.
`output_fold_same_argument_writes_nonconflicting` then applies the existing row-major byte-disjointness theorem.

## Retain output facts around a fold

The output query follows the enclosing SSA sequence.
It derives affine facts from scalar constants and index arithmetic.
A readonly nested fold contributes no output store and leaves parent affine facts in place.
Its local addresses do not enter the parent fact list.

`check_output_fold_writes parameters facts pitch body` checks that every enclosing store uses
`row * pitch + column` and that the pitch is positive.
A store inside a fold, an unknown output base, a wrong pitch, or an escaped local address causes rejection.

`output_fold_store_event_at_prefix` connects a checked store to its actual byte event.
This theorem requires the derived affine facts to hold at that execution prefix.
The fold-aware mapping invariant supplies that premise while following outer output owners
and inner fold continuations. The caller-frame theorem already supplies allocation provenance at every depth.

## Completed integration

The [output-fold mapping layer](OUTPUT_FOLD_MAPPING.md) retains the current output owner across a fold's saved frames.
The enclosing output loops reuse complete stride coverage and distinct-owner coordinates.
Collective independence, progress, schedule agreement, and complete source refinement compose through shared interfaces.
The registered transformation emits mapped candidates for the full max-reduction study.

The mapping request tracks this work.
The [formal suite](../test/problem/StructuredFoldAccessRegression.v) contains 27 examples.
It checks max and sum reuse, nested access discovery, separation, output pitch, hidden writes,
and caller scope after several actual machine steps.
Run it with:

```sh
make structured-fold-access-regression
```

The target also runs the 25 scoped admission examples.
The [validation record](STRUCTURED_FOLD_ACCESS.md) records the complete checks for this checkpoint.
