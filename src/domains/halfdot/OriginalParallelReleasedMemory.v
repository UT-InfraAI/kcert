From Kcert.Domains.halfdot Require Import ParallelPhaseReleasedMemory ParallelPhaseCandidate.
(** Before the first release, candidate scratch publication frames all caller bytes. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Memref KernelArguments StaticAttributions
 AttributedInvocation NormalizedInvocation Invocation Interleaving Barrier Trace Progress PhaseAdmission LaunchCoverage.
From Kcert.Spec.problem Require Import InputContract FloatingObservation.
From Kcert.Analyses Require Import halfdot.SerialOutputFoldSourceFocus correspondence.CallerProjectionTraceFrames execution.UnreleasedCallerFrames memory.NumericalOutputStore.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus OriginalParallelActualCall OriginalColumnInitialBaseFrame.
From Kcert.Analyses Require Import correspondence.OwnedScratchConstruction collective.BlockPoolConflicts correspondence.OriginalInputOutputEvents.
From Kcert.Domains.halfdot Require Import ActualCompletedMemoryFrames.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus NestedHalfDotSourceAdmission NestedHalfDotContextInitialization OriginalParallelSyntax OriginalParallelCandidate OriginalParallelEntryFreshness ActualOriginalOwnedEntry ActualOriginalColumnInputFrames OriginalParallelPreparedEventRoles.
From Kcert.Analyses Require Import boolean.CanonicalBooleanCapacity.
Import ListNotations.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation checked_original_parallel_entry := (checked_original_parallel_entry (product_cap:=product_cap)).
Local Notation original_entry_candidate := (original_entry_candidate (product_cap:=product_cap)).
Local Notation parallel_candidate_preparation := (parallel_candidate_preparation (product_cap:=product_cap)).
Local Notation prepared_original_parallel_constructs_actual_call := (prepared_original_parallel_constructs_actual_call (product_cap:=product_cap)).
Section ReleasedMemory.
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
Theorem prepared_original_unreleased_capacity_frames_source_column:forall row column schedule waiting events released,
 serial_source_contract _ _ _ _(session_admission _ session)input->
 owned_source_prepare _ _ _ _ preparation input=Returned invocation->
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 run_trace schedule(prepared_initial invocation)=Returned(waiting,events)->collective_publications waiting=[]->
 collective_memory released=collective_memory waiting->
 memory_headers_equiv(source_entry_before column)(owned_caller_projection(input_caller input)(collective_memory released))/\
 memory_framing(admitted_nested_active_slots focus)(source_entry_before column)(owned_caller_projection(input_caller input)(collective_memory released)).
Proof.
 exact (@prepared_phase_unreleased_frames_source_column target session bound initialized lanes source (original_parallel_phase_candidate target session bound initialized lanes source candidate) input focus invocation).
Qed.
End ReleasedMemory.

End CapacityProductCap.
