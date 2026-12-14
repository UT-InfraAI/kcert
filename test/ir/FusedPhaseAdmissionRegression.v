(** Whole-launch phase admission uses actual traces and checked descriptor frames. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ThreadStep Interleaving Barrier Trace AccessEvents Progress CollectiveRank
 OperationalConfluence PhaseAdmission.
From Kcert.Analyses Require Import prefix.InferredPrefixCursor readonly.ReadonlyFixedViews.
From Kcert.Test.ir Require Import ReadonlyFusionRegression InferredReadWriteFramesRegression InferredPrefixCursorRegression
 PendingReleaseFrameRegression PrefixTrailQueueRegression.
From Kcert.Analyses Require Import fusion.FusedPhaseAdmission fusion.FusedExecutionRelation fusion.FusedActionTrace fusion.FusedTracedParticipantProgress collective.CollectiveGenerationFrame.
From Kcert.Test.ir Require Import FusedLaunchParticipantsRegression FusedExecutionRelationRegression RetainedDescriptorFramesRegression.
Import ListNotations.
Module F:=ReadonlyFusionRegression.
Module I:=InferredReadWriteFramesRegression.
Module C:=InferredPrefixCursorRegression.
Module R:=PendingReleaseFrameRegression.
Module Q:=PrefixTrailQueueRegression.
Module T:=FusedLaunchParticipantsRegression.
Module E:=FusedExecutionRelationRegression.
Module D:=RetainedDescriptorFramesRegression.
Definition complete_shared_phase_certificate(certificate:phase_source_certificate T.candidate_state):phase_source_certificate T.candidate_state.
Proof.
 eapply checked_fused_phase_admission with(parameters:=I.io_parameters)(schema:=I.io_schema)(values:=I.io_values)
 (entries:=I.io_entries)(owned:=[1]%nat)(root:=Q.single_publication_root)(origin:=C.cursor_origin)(settings:=R.release_settings)
 (initial_memory:=I.io_owned_memory)(cut:=T.source_state)(source_events:=[Q.single_publication_event])(initial:=T.candidate_state)
 (before:=T.candidate_state)(prefix:=[AdvanceThread 1])(full_root:=E.candidate_root)(pending_initial:=[Q.single_publication_event]).
 - exact certificate.
 - constructor.
 - exact E.original_prefix_run.
 - exact I.io_contract_valid.
 - exact C.cursor_parameters.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - exact I.io_owned_caller_allocations_present.
 - exact E.initial_cut_uniform.
 - exact E.initial_cut_heads.
 - reflexivity.
 - reflexivity.
 - exact E.complete_candidate_control_frames.
 - reflexivity.
 - reflexivity.
 - exact E.complete_initial_relation.
 - exact D.actual_mixed_initial_descriptor_frame.
 - exact(source_positive _ (phase_operational _ certificate)).
 - exact(source_valid _ (phase_operational _ certificate)).
Defined.
Example complete_candidate_phase_admission_supplies_every_ordered_trace:
 forall(certificate:phase_source_certificate T.candidate_state)schedule state events,
 run_trace schedule T.candidate_state=Returned(state,events)->phase_ordered_trace events.
Proof. intros certificate;exact(phase_source_order _ (complete_shared_phase_certificate certificate)). Qed.
Example complete_candidate_phase_admission_supplies_every_reachable_layout:
 forall(certificate:phase_source_certificate T.candidate_state)state,
 reachable_collective T.candidate_state state->state_layouts_valid state.
Proof. intros certificate;exact(phase_source_layouts _ (complete_shared_phase_certificate certificate)). Qed.
Example the_actual_mixed_block_schedule_has_derived_phase_order:
 forall(certificate:phase_source_certificate T.candidate_state),phase_ordered_trace E.mixed_events.
Proof.
 intro certificate;eapply(phase_source_order _ (complete_shared_phase_certificate certificate));
 exact(proj1 E.another_block_can_release_and_finish_before_the_pending_store).
Qed.
Example an_actual_foreign_release_has_a_guarded_source_trace:
 exists after,E.execution_relation after[Q.single_publication_event]T.candidate_released/\
 fused_action_trace_kind I.io_parameters I.io_values Q.single_publication_root[Q.single_publication_event]
 T.source_state after[Q.single_publication_event]T.candidate_release_events.
Proof.
 eapply fused_execution_traced_release with(parameters:=I.io_parameters)(values:=I.io_values)(owned:=[1]%nat)
 (root:=Q.single_publication_root)(origin:=C.cursor_origin)(settings:=R.release_settings)(initial_memory:=I.io_owned_memory)
 (cut:=T.source_state)(source_events:=[Q.single_publication_event])(before:=T.candidate_state)(prefix:=[AdvanceThread 1]).
 - exact E.original_prefix_run.
 - exact E.complete_initial_relation.
 - exact T.actual_other_block_release.
Qed.
Example every_actual_advance_has_source_or_prefix_event_provenance:
 forall(certificate:phase_source_certificate T.candidate_state)index state events,
 traced_action(AdvanceThread index)T.candidate_state=Returned(state,events)->exists after remaining,
 E.execution_relation after remaining state/\fused_action_trace_kind I.io_parameters I.io_values Q.single_publication_root[Q.single_publication_event]
 T.source_state after remaining events.
Proof.
 intros certificate index state events Advance.
 eapply fused_execution_traced_advance with(parameters:=I.io_parameters)(values:=I.io_values)(owned:=[1]%nat)
 (root:=Q.single_publication_root)(origin:=C.cursor_origin)(settings:=R.release_settings)(initial_memory:=I.io_owned_memory)
 (cut:=T.source_state)(source_events:=[Q.single_publication_event])(source_initial:=T.candidate_state)
 (before:=T.candidate_state)(prefix:=[AdvanceThread 1])(schema:=I.io_schema)(entries:=I.io_entries).
 - exact certificate.
 - constructor.
 - exact E.original_prefix_run.
 - exact I.io_contract_valid.
 - exact C.cursor_parameters.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - exact I.io_owned_caller_allocations_present.
 - exact E.initial_cut_uniform.
 - exact E.initial_cut_heads.
 - exact E.complete_initial_relation.
 - split;[apply MemoryTotality.memory_initialized_extension_refl|apply fixed_views_memory_agree_refl].
 - exact Advance.
Qed.
