# Ordered loop tiling

This work supports [issue #41](https://github.com/ut-infraai/kcert/issues/41).
The registered name is `loop.tile_ordered`, version 1, at the normalized GPU stage.
The AWQ follow-up retains four rows
with checked native facts at 25.456 us, versus 36.616 us for control and 12.364 us for matched Marlin.
The approved FP32 MMA target model is a separate checkpoint.

## Purpose

AWQ GEMV workers visit rows at a fixed stride.
A worker with lane 3 and stride 32 visits rows 3, 35, 67, and 99.
All four rows use quantization group zero when the group size is 128.
The next four rows use group one.
Tiling exposes this structure to a load-reuse transformation.
A stable-read proof must also justify reuse of memory loads.

The transformation retains every original callback and carried value in order.
It can carry floating-point storage bits and a validity flag.
It uses the exact arithmetic policy and adds no numerical error budget.

## Program example

The source has a carried loop:

```mlir
%sum, %valid = scf.for %row = %lane to %rows step %stride
    iter_args(%acc = %zero, %ok = %true) -> (f32, i1) {
  // Load operands. Update %acc and %ok for this row.
  scf.yield %next_acc, %next_ok : f32, i1
}
```

For a width of four, the candidate executes full groups followed by a cleanup loop:

```text
groups = rows / (4 * stride)
carry = initial values
for group = 0 .. groups:
    for offset = 0 .. 4:
        row = lane + group * 4 * stride + offset * stride
        carry = original_body(row, carry)
for row = lane + groups * 4 * stride .. rows step stride:
    carry = original_body(row, carry)
return carry
```

The actual normalized MLIR contains these loops inside a scoped wrapper:
`scf.for dummy = lane to stride step stride`.
The checked lane range makes this wrapper execute once.
All generated constants, counters, and intermediate results stay in its body.
The wrapper returns the original result identities to the parent region.
The original publication, barrier, and following instructions remain in place.

The original integration applies tiling to the admitted 32-worker stage.
The existing `gpu.coalesce_workgroups` pass can then produce the selected physical layout.
The prepared-prefix extension also accepts current coalesced and fused stages.
The [current AWQ report](../../../docs/PACKED_ARITHMETIC_INTEGRATION.md) records
23.04 us for registered fused-stage tiling, with a matched 12.34 us Marlin baseline.

## Files and established results

- [StridedOrderedChunks.v](../../spec/ir/StridedOrderedChunks.v) proves ordered grouping for a positive source stride, including a cleanup tail and an empty domain.
- [StridedLaneChunks.v](../../spec/ir/StridedLaneChunks.v) proves lane-aligned grouping, affine counter reindexing, complete counter tiling, and single-iteration wrapper execution.
- [BoundedSameContext.v](../../analyses/base/BoundedSameContext.v) transports original instructions and nested regions across fresh SSA bindings. It permits compiler-owned workgroup memory in the execution context.
- [DelayedInductionBinding.v](../../analyses/base/DelayedInductionBinding.v) proves that a tile counter can bind carried arguments before it computes and binds the original induction value.
- [OrderedTileControlPrefix.v](../../analyses/tiling/OrderedTileControlPrefix.v) proves the actual group count, tile span, cleanup start, and SSA frame.
- [OrderedTileIndexBounds.v](../../analyses/tiling/OrderedTileIndexBounds.v) derives signed index bounds from source ranges. Full tiles visit source rows; cleanup can start after the last row.
- [TiledRuntimeCallbacks.v](../../analyses/tiling/TiledRuntimeCallbacks.v) compares actual affine and cleanup callbacks across fresh bindings and different evaluation budgets.
- [OrderedTileLoopComparison.v](../../analyses/tiling/OrderedTileLoopComparison.v) lifts callback equality through actual offset and group loops.
- [OrderedTileRegionComparison.v](../../analyses/tiling/OrderedTileRegionComparison.v) connects all full groups and cleanup to the complete source loop.
- [OrderedTileScopedComparison.v](../../forms/loop_tile_ordered/OrderedTileScopedComparison.v) proves equal parent environments and memory after the complete scoped instruction.
- [Eligibility.v](Eligibility.v) derives source control ranges, carry types, and body premises with finite checks.
- [Checked.v](Checked.v) constructs the local certificate from actual decoded equality and typed loop admission. Its laws preserve completion, exact results, and publication.
- [AttributedControlInitialization.v](../../analyses/execution/AttributedControlInitialization.v) and [OwnedControlInitialization.v](../../framework/OwnedControlInitialization.v) pair initial participant controls under one checked kernel interface.
- [OrdinaryTerminalSuffix.v](../../analyses/base/OrdinaryTerminalSuffix.v) proves that an exact loop replacement can reuse the source publication suffix.
- [PairedPublicationFrontier.v](../../analyses/publication/PairedPublicationFrontier.v) and [OwnedPairedPublication.v](../../analyses/publication/OwnedPairedPublication.v) construct a shared waiting state for all participants.
- [OwnedOrderedTilePublication.v](../../forms/loop_tile_ordered/OwnedOrderedTilePublication.v) applies the finite tiling certificate to that shared constructor.
- [Correctness.v](Correctness.v) applies that law to the canonical decoded constructor and constructs its actual machine thread prefix.
- [TerminalLoopResultConstruction.v](../../analyses/execution/TerminalLoopResultConstruction.v) connects ordinary carried-loop results to actual scoped instruction evaluation and machine thread execution.
- [CommonCut.v](../../spec/machine/CommonCut.v) and [OwnedCommonCut.v](../../framework/OwnedCommonCut.v) prove exact finished observations and complete caller-memory refinement when two admitted programs reach the same state. The tiling integration must construct that shared publication state.
- [Rewrite.v](Rewrite.v) constructs actual normalized loops. The local certificate checks the requested stride against the source admission facts. The stride can come from a GPU launch query. Its structural laws retain the parent region and the original loop results.
- [StridedOrderedChunksRegression.v](../../../test/ir/StridedOrderedChunksRegression.v) checks row order and loop boundaries.
- [OrderedTileRewriteRegression.v](../../../test/ir/OrderedTileRewriteRegression.v) decodes and executes generated MLIR. It checks an order-sensitive carried fold, raw FP32 values, validity flags, source stride checks, and rejected candidates.
- [OrderedTileAdmissionRegression.v](../../../test/ir/OrderedTileAdmissionRegression.v) checks that the existing generic admission rules accept the generated FP32 and validity-flag loops.

Run the shared checks with the pinned Rocq toolchain:

```sh
make ordered-loop-tiling-regression
```

## Compiler use

Apply the pass to the worker loop after parallelization and before hints or workgroup coalescing:

```python
from runtime.search.source_structure import emitted_loop_paths

compiler.apply(compiler.propose(
    "parallel-half-dot-fp16", [13, 2, 8], integers=[32]))
worker = emitted_loop_paths(compiler.emit())[0]
compiler.apply(compiler.propose(
    "loop.tile_ordered", worker, integers=[4, 32]))
compiler.apply(compiler.propose(
    "gpu.coalesce_workgroups", [], integers=[8]))
emission, receipt = compiler.artifact()
```

The original constructor accepts the one-barrier worker protocol with an FP32
partial sum and an I1 validity flag. The current-stage constructor derives entry
facts and checks a readonly local replacement through a retained prefix. This
route also accepts coalesced, fused, and packed stages. Its finite context checker
supports sequences and void conditional ancestors. Enclosing carried-loop
contexts still need a shared context rule.

The integer parameters are `[tile_width, source_stride]`.
Width must be from 2 through 64. The finite checker derives lane, row, stride,
carry-type, and fresh-identity premises from the current source and launch.
It checks the actual decoded replacement and constructs complete candidate admission.
An unsupported stage, body, range, or parameter combination returns a refusal.
The original caller contract and selected numerical limit stay the same.
The exact step adds zero to the tracked error recipe.

[ParallelPhaseCandidate.v](../../domains/halfdot/ParallelPhaseCandidate.v) separates reusable phase checks
from the initial numerical parallelization template.
[ParallelPhaseOwnedStage.v](../../domains/halfdot/ParallelPhaseOwnedStage.v) constructs complete phase admission.
[OrderedTileOwnedRefinement.v](../../forms/loop_tile_ordered/OrderedTileOwnedRefinement.v) proves complete caller-memory refinement.
[OrderedTileOwnedStep.v](../../forms/loop_tile_ordered/OrderedTileOwnedStep.v),
[OrderedTileOwnedCheck.v](../../forms/loop_tile_ordered/OrderedTileOwnedCheck.v), and
[OrderedTileRegisteredPass.v](../../forms/loop_tile_ordered/OrderedTileRegisteredPass.v) assemble the current exact step,
check its premises, and expose it to receipts and replay.
The current tracked catalog version is `kcert.nested-numerical-execution/v14`.

Tiling preserves every original load and arithmetic operation.
A later metadata-reuse pass can use the exposed group structure and a stable-read proof.

## Original registration validation

The original integration passes its proof build, 135 axiom-free component checks,
37 formal examples, 51 public API tests, and 199 local tests.
Both sealed backends agree. Replay, exact model execution, invalid and stale proposals,
forged receipts, and composition with coalescing are covered.
The strict audit closes 9,660 declarations. All 410 numerical dependency sets remain unchanged.
Nine complete A100 cases and both matched timing datasets pass their output and guard checks.
The registered-pass validation record
retains the logs, exact source hashes, and evidence limits.
The earlier publication checkpoint
retains its own scope and results.

## Rocq integration example

For a 32-worker loop, source facts can give the lane range `[0, 32)`, a row range `[0, 4097)`,
and the constant stride range `[32, 33)`.
A width of four gives a tile span of 128.
The certifier checks these facts, the original body, the actual decoded candidate,
and the precise contextual completion result:

```text
certify_ordered_tile_local(
    index_width, launch_scope, source_facts, fresh_bound,
    width=4, stride=32, primitive_checker,
    decoded_source_loop, decoded_candidate_loop)
```

A successful result contains the checked row cap, decoded constructor equality, and candidate admission.
Shared theorems turn this record into completion and exact publication evidence.
The runtime caller supplies its normal input buffers and values.

## Previous proof checkpoint

Implementation `c86f541` passes all 116 component audit entries without axioms.
The complete proof build and 37 formal examples pass.
The checked-publication validation record records the proof inputs and checks.
The previous local-instruction checkpoint retains its own results.
No new kernel measurement is available at this checkpoint.

## Nested-body proof extension

The local tiling law now accepts bounded nested regions. A shared execution law
compares actual body results across different interpreter budgets and extra fresh
bindings. The original straight-body callback theorem stays available to the
quotient pass. Eight new examples cover capture regions, an order-sensitive
carry, empty iterations, full tiles, cleanup, fresh bindings, and refused ranges.

The shared complete-launch stage constructor is used by both fusion variants.
The public tiling consumer now checks the actual prepared current stage.
The original parallel-protocol constructor stays available as a fallback. The
[local rewrite guide](../../../docs/LOCAL_REWRITE_REUSE.md) explains the exact proof
and compiler boundaries.

## Prepared-prefix composition checkpoint

The local candidate checker now keeps exact capture facts through nested readonly
regions. It checks fresh exported results, operand types, and the exact decoded
scope. The shared prefix context checker can apply local tiling through sequences
and void conditional scopes. Unchanged publication tails reuse source execution
and actual write events. The preparation checker tests the actual source and
candidate barrier, suffix, signature, scratch declarations, and entry bounds.

Common-scope fusion uses the shared prepared-prefix launch consumer. The public
tiling extension now derives source-entry facts from the actual initializer and
uses the context-aware complete-launch consumer. Coalesced, fused, and packed
stages pass their registered replay and modeled-output tests. Native macro
copies receive fresh helper names with unchanged scalar expansions.
Run `make current-prefix-tiling-regression` for 59 model examples and both
component audits.
The [reuse guide](../../../docs/LOCAL_REWRITE_REUSE.md) describes the implemented
rules and remaining connection.
