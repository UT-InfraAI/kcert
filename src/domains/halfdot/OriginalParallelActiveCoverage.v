(** The prepared invocation supplies all shared launch and event evidence. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Memref KernelArguments StaticAttributions
 AttributedInvocation NormalizedInvocation Invocation Interleaving Barrier Trace Progress PhaseAdmission LaunchCoverage.
From Kcert.Spec.problem Require Import InputContract FloatingObservation.
From Kcert.Analyses Require Import admission.MappedCollectiveAdmission collective.SingleBarrierCollective collective.IterationCollective collective.BlockPhaseConflicts.
From Kcert.Domains.halfdot Require Import CanonicalParallelStoreProvenance.
From Kcert.Analyses Require Import correspondence.CallerProjectionTraceFrames execution.SelectedCanonicalControl halfdot.SerialOutputFoldSourceFocus correspondence.OwnedScratchConstruction collective.BlockPoolConflicts correspondence.OriginalInputOutputEvents.
From Kcert.Domains.halfdot Require Import ActualCompletedMemoryFrames.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus NestedHalfDotSourceAdmission NestedHalfDotContextInitialization OriginalParallelSyntax OriginalParallelCandidate OriginalParallelEntryFreshness ActualOriginalOwnedEntry ActualOriginalColumnInputFrames OriginalParallelPreparedEventRoles.
From Kcert.Analyses Require Import boolean.CanonicalBooleanCapacity.
From Kcert.Domains.halfdot Require Import OriginalParallelActualCall OriginalParallelNumericalChecks OriginalParallelCallerBounds OriginalParallelSelectedPool.
From Kcert.Analyses Require Import publication.CheckedSelectedCanonicalRelease collective.CheckedSelectedCanonicalPool.
From Kcert.Domains.halfdot Require Import RectangularSourceSlots.
From Kcert.Spec.machine Require Import LaunchContext ByteEncoding AccessEvents OperationalCommutation.
From Kcert.Analyses Require Import halfdot.HalfDotLoopCoverage.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Domains.halfdot Require Import ParallelPhaseCandidate CheckedParallelWorkerEntry ParallelWorkerNumericalChecks ParallelWorkerActiveCoverage.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation actual_original_parallel_reachable_selected_pool := (actual_original_parallel_reachable_selected_pool (product_cap:=product_cap)).
Local Notation checked_original_parallel_entry := (checked_original_parallel_entry (product_cap:=product_cap)).
Local Notation checked_original_parallel_numerical_entry := (checked_original_parallel_numerical_entry (product_cap:=product_cap)).
Local Notation original_entry_candidate := (original_entry_candidate (product_cap:=product_cap)).
Local Notation original_numerical_column_pitch := (original_numerical_column_pitch (product_cap:=product_cap)).
Local Notation parallel_candidate_preparation := (parallel_candidate_preparation (product_cap:=product_cap)).
Local Notation prepared_original_parallel_constructs_actual_call := (prepared_original_parallel_constructs_actual_call (product_cap:=product_cap)).
Section ActualCall.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable initialized:compiled_halfdot_initialization target session bound.
Variable lanes:Z.
Variable source:normalized_module.
Variable entry:checked_original_parallel_entry target session bound initialized lanes source.
Let candidate:=original_entry_candidate _ _ _ _ _ _ entry.
Let preparation:=parallel_candidate_preparation _ _ _ _ _ _ candidate.
Let shape:=original_parallel_shape target session bound initialized lanes.
Let settings:=baseline_settings target shape.
Let plan:=owned_preparation_candidate _ _ _ _ preparation.
Let kernel:=owned_preparation_kernel _ _ _ _ preparation.
Let site:=initialized_nested_site _ _ _ initialized.
Let controls:=initialized_nested_controls _ _ _ initialized.
Let parameters:=decoded_function_parameters kernel.
Let declarations:=decoded_function_attributions kernel.
Variable input:normalized_invocation_input.
Variable focus:admitted_nested_source_focus target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
 (session_admission _ session)site controls input.
Variable invocation:prepared_invocation.
Theorem prepared_original_parallel_active_event_coverage:
 serial_source_contract _ _ _ _(session_admission _ session)input->
 owned_source_prepare _ _ _ _ preparation input=Returned invocation->
 checked_original_parallel_numerical_entry _ _ _ _ _ _ entry->
 forall state,reachable_collective(prepared_initial invocation)state->forall selected next events event,
 traced_action(AdvanceThread selected)state=Returned(next,events)->In(MemoryEvent event)events->
 global_write_output_coverage(admitted_nested_active_slots focus)event.
Proof.
 intros Caller Prepared Numerical.
 exact(@prepared_worker_active_event_coverage product_cap target session bound initialized lanes source (original_parallel_phase_candidate target session bound initialized lanes source candidate) (original_parallel_worker_entry target session bound initialized lanes source entry) input focus invocation
  Caller Prepared(original_parallel_worker_numerical_entry target session bound initialized lanes source entry Numerical)).
Qed.
End ActualCall.

End CapacityProductCap.
