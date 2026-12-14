From Kcert.Domains.halfdot Require Import ParallelPhaseCandidate ParallelPhaseActualCall.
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
Section ReleasedMemory.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable initialized:compiled_halfdot_initialization target session bound.
Variable lanes:Z.
Variable source:normalized_module.
Variable phase:checked_parallel_phase_candidate target session bound initialized lanes source.
Let candidate:=phase.
Let preparation:=phase_candidate_preparation _ _ _ _ _ _ candidate.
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
Theorem prepared_phase_unreleased_frames_source_column:forall row column schedule waiting events released,
 serial_source_contract _ _ _ _(session_admission _ session)input->
 owned_source_prepare _ _ _ _ preparation input=Returned invocation->
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 run_trace schedule(prepared_initial invocation)=Returned(waiting,events)->collective_publications waiting=[]->
 collective_memory released=collective_memory waiting->
 memory_headers_equiv(source_entry_before column)(owned_caller_projection(input_caller input)(collective_memory released))/\
 memory_framing(admitted_nested_active_slots focus)(source_entry_before column)(owned_caller_projection(input_caller input)(collective_memory released)).
Proof.
 intros row column schedule waiting events released Caller Prepared Row Column Run Empty Memory.
 destruct(prepared_parallel_phase_constructs_actual_call _ _ _ _ _ _ phase input focus invocation Caller Prepared)
 as[Finite Global Contract Attached Initialized Phase Grid Settings Projection Capabilities Roles].
 assert(CallerMemory:caller_global_memory(input_caller input)(collective_memory(prepared_initial invocation))).
 { eapply caller_global_memory_from_original_projection;[exact Global|].
   intros id;rewrite Projection,original_caller_projection_listed_identity;reflexivity. }
 destruct(actual_unreleased_owned_run_frames_all_caller_bytes _ _ _ _ _ _ _ _ Roles CallerMemory Run Empty)as[CandidateHeaders CandidateFrame].
 destruct(actual_original_column_has_initial_operand_base_frame _ _ _ _ _ _ _ _
 (initialized_nested_stores _ _ _ initialized)input focus row column Row Column)as[SourceHeaders SourceFrame].
 assert(Same:forall id,owned_caller_projection(input_caller input)(listed_memory(input_caller input))id=
 owned_caller_projection(input_caller input)(collective_memory(prepared_initial invocation))id).
 { intros id;rewrite Projection,original_caller_projection_listed_identity;reflexivity. }
 destruct(pointwise_memory_headers_frame(admitted_nested_active_slots focus)_ _ Same)as[InitialHeaders InitialFrame].
 rewrite Memory;split.
 - eapply memory_headers_equiv_trans;[exact SourceHeaders|].
   eapply memory_headers_equiv_trans;[exact InitialHeaders|exact CandidateHeaders].
 - eapply memory_framing_trans;[exact SourceFrame|].
   eapply memory_framing_trans;[exact InitialFrame|].
   eapply memory_framing_slots_mono with(small:=[]);[intros slot Absent;contradiction|exact CandidateFrame].
Qed.
End ReleasedMemory.
