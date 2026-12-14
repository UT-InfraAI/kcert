Private carry product, issue #252
================================

This is a durable implementation snapshot on
`codex/kernelbench-gemm-carry-product`. The lane mapper checkpoint is frozen
at `95a691bc72e2348316af96eb28181cf637fdb167` and has independently landed
through #295. This branch continues with private carries. The carry pass is
not yet registered, and no new performance claim follows from these proofs.

The fixed original source has M=8205, N=5921, K=2949, FP32 inputs/outputs,
increasing-K FMA and the existing immutable caller schema. The independent
strict multiply/add consumer remains a distinct arithmetic form. Neither
reassociation nor a narrower input domain/dtype is used. All outputs,
initialized inputs and guards must still be checked in bounded buffers.

Compiled proof components
-------------------------

* `DenseOutputSource` recovers actual output loops, row setup, one FP32 carried
  reduction, the source A/B loads/arithmetic and the retained C store.
  `DenseOutputIndices` recovers the A K-pitch and B/C N-pitch from actual SSA
  affine facts, refusing inconsistent storage indexing. `ActualAffinePrefix`
  connects those facts to actual prefix executions.
* `FiniteMemberExpansion` gives an exact finite expansion of actual strided
  source loops, with explicit count, representability and completion bounds.
  It retains callback and memory-effect order.
* `GuardedMemberLoop`, `GuardedMemberSource` and `GuardedMemberYield` identify
  an ordinary zero-or-one For with its selected actual callback, actual typed
  result binding and ordinary yield. The controller does not speculate a
  source dot load or floating operation for an inactive slot.
* `DenseMemberCallback` uses those ordinary loops as member row/column guards
  around the copied source dot body. Active execution yields actual source
  dot execution; inactive row/column paths retain the exact raw carry and
  complete memory. Row setup is retained; the initial compiler consumer will
  restrict it to source index instructions.
* `SourceMemberEnvironment` reuses scoped source execution and actual binding
  frames. `DenseMemberSourceBinding` moves the K binding across checked
  independent row setup, then matches actual source/member dot environments.
  `DenseMemberSourceStep.active_member_callback_matches_actual_source` compares
  their actual complete executions, including exact floating bindings and
  complete memory, without a floating arithmetic law.
  `DenseMemberConstruction.actual_dot_constructs_active_member` supplies
  productive guarded execution from a transported source dot, actual bound
  member environments and explicit fresh result/control premises; completed
  candidate callback execution is not assumed.
* `ReadonlyRegisterProduct` now exposes and reconstructs the exact component
  steps of the existing ordered independent carry product.
* `ScopedMemberProduct` generalizes the existing binary scoped application to
  a finite member list. Actual source executions produce its results; fresh
  result IDs retain each callback's local SSA scope.
* `ScopedRegisterProduct` binds those actual SSA regions to the unchanged
  source carry callbacks. `ScopedRegisterLoop.actual_common_register_loop`
  constructs actual common-K SSA execution with identical source control
  values, exact carry results, arbitrary complete memory and finite
  termination. Freshness, type, scope and budget premises are explicit.
* `DeferredMemberStores` delays independent readonly dots before their stores
  while preserving actual store order and complete resulting memory. The
  source consumer must discharge read transport/store frames using existing
  `ReadonlyFixedViews`, the actual decoded A/B loads and caller separation.
* `RegisterProductRegion` checks a canonical decoded private product, actual
  source index pitches, root K controls/seed and index-only row setup.
  `forms/loop_register_product/Rewrite.v` now constructs the ordinary normalized
  proposal. Seven decoded-source regressions pass for FMA/separate mul-add,
  tail slots, source indexing/arithmetic/SSA capture and resource refusals.
  The execution regression compares every declared allocation byte/header for
  18 modeled callers, with explicit completion checks. The current combined
  audit has 146 added strict declarations, 12,851 total strict closures, ten
  supplemental division/codec/target closures and 625 reviewed numerical sets.

`test/ir/DenseOutputSourceRegression.v` checks FMA and strict multiply/add
source recovery, inconsistent C pitch and reordered FMA operand refusals.
The independent ordinary-MLIR multi-carry intake probe under
`outputs/gemm-staging/private-product-intake` passes 72 full caller-byte
comparisons, but is explicitly an unverified source-algorithm prototype.
It is not a registered transformation from the original source.

Next integration obligations
---------------------------

1. Instantiate the compiled normalized proposal/decoded shape checker using
   source/caller-derived bounds, finite member coverage, representability and
   complete source identity freshness. There is no kernel-name or witness
   dispatch in proposal construction.
2. Instantiate finite output expansion and source/member callback coupling
   for every admitted output point. Couple root carry seeds and zero-K paths;
   derive full per-output ordered K runs and unchanged caller memory. The
   source-bound arithmetic form and rounding modes are copied.
3. Retain guarded actual C publication with copied store prefix/operands,
   preserving empty/partial dimensions, arbitrary caller offsets/alias rules,
   untouched inputs, guards and memory outside declared views.
4. Establish contextual candidate completion and physical output ownership,
   access independence and complete collective phase admission. Assemble the
   registered `source_step`; generic controller laws alone are insufficient.
5. Reconstruct through the public registry, fresh replay and own extracted
   compiler; validate both arithmetic consumers, positive/refusal cases,
   exact native memory, sanitizers and original dimensions.
6. Bind reusable K-window cooperative copies, all-cell initialization,
   publication/reuse barrier epochs, private reads, exact K tails and owned
   scratch retirement to actual source steps. Reuse the existing owned/cache
   source-read and publication infrastructure.
7. Measure complete matched operator scopes against actual pinned PyTorch
   eager/compile. Retain losses. Current registered lane results remain about
   179 ms against about 16 ms PyTorch, and the earlier 18.20 ms staged
   prototype remains experimental/unverified. #252 and #240 remain open.

Every native phase uses physical GPU 1 and the outer timing lock. New source
identities and executables require fresh evidence; prior receipts remain
historical.
