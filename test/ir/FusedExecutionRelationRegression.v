(** One source history supports candidate stores, releases, and complete outcomes. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory ThreadStep Interleaving Barrier Trace Progress CollectiveRank
 OperationalConfluence PhaseAdmission BlockCommutation MemoryTotality.
From Kcert.Analyses Require Import memory.InferredWriteOrigins execution.InferredReadWriteFrames execution.StructuredControlFrame collective.CollectiveStructuredFrame scheduling.ThreadFragmentContext execution.PendingWriteFrame readonly.ReadonlyFixedViews prefix.InferredPrefixCursor collective.CollectivePostReplay.
From Kcert.Test.ir Require Import ReadonlyFusionRegression InferredReadWriteFramesRegression InferredPrefixCursorRegression
 PendingReleaseFrameRegression PrefixTrailQueueRegression CoarsenedPhaseProgramRegression.
From Kcert.Analyses Require Import fusion.FusedExecutionRelation fusion.FusedLaunchParticipants collective.CollectiveGenerationFrame.
From Kcert.Test.ir Require Import FusedLaunchParticipantsRegression.
Import ListNotations.
Module F:=ReadonlyFusionRegression.
Module I:=InferredReadWriteFramesRegression.
Module C:=InferredPrefixCursorRegression.
Module R:=PendingReleaseFrameRegression.
Module Q:=PrefixTrailQueueRegression.
Module P:=CoarsenedPhaseProgramRegression.
Module T:=FusedLaunchParticipantsRegression.
Definition execution_relation:=fused_execution_relation I.io_parameters I.io_values[1]%nat Q.single_publication_root
 C.cursor_origin R.release_settings I.io_owned_memory T.source_state[Q.single_publication_event].
Lemma complete_initial_relation:execution_relation T.source_state[Q.single_publication_event]T.candidate_state.
Proof.
 constructor.
 - exists[],[];reflexivity.
 - exact T.common_pool.
 - exact Q.single_publication_pending_frame.
 - intros event Member;exact Member.
 - split;reflexivity.
 - reflexivity.
 - reflexivity.
Qed.
Definition candidate_root:=fragment_replace_end(fragment_outer_suffix T.prefix_frame)Q.single_publication_root.
Lemma complete_candidate_control_frames:
 collective_structured_frame candidate_root(inferred_write_environment I.io_parameters I.io_values[1]%nat)T.candidate_state.
Proof.
 constructor.
 - split;cbn[structured_control_frame structured_continuation_frame];split;
   [apply StructuredPartNext;constructor|split;[exact C.cursor_initial_environment|exact I]|
    apply StructuredPartNext;apply StructuredPartNext;constructor|split;[exact C.cursor_initial_environment|exact I]].
 - constructor;[split;[split;[constructor|split;[exact C.cursor_initial_environment|exact I]]|exact I]|constructor].
Qed.
Lemma initial_cut_heads:Forall zero_generation_barrier(collective_threads T.source_state).
Proof. repeat constructor. Qed.
Lemma initial_cut_uniform:block_generations_uniform(collective_threads T.source_state).
Proof. eapply one_generation_pool_uniform with(generation:=0%N);repeat constructor. Qed.
Lemma original_prefix_run:run_trace[AdvanceThread 1]T.candidate_state=Returned(T.source_state,[MemoryEvent Q.single_publication_event]).
Proof. vm_compute;reflexivity. Qed.
Example an_actual_release_retains_the_complete_execution_relation:exists after,
 execution_relation after[Q.single_publication_event]T.candidate_released.
Proof. eapply fused_execution_release_closed;[exact complete_initial_relation|exact T.actual_other_block_release]. Qed.
Example all_candidate_schedules_keep_one_source_history:
 forall(certificate:phase_source_certificate T.candidate_state)candidate,
 reachable_collective T.candidate_state candidate->exists source pending,execution_relation source pending candidate.
Proof.
 intros certificate candidate Reach.
 eapply checked_fused_execution_all_reachable with(schema:=I.io_schema)(entries:=I.io_entries)(source_initial:=T.candidate_state)
 (before:=T.candidate_state)(prefix:=[AdvanceThread 1])(full_root:=candidate_root)(candidate_initial:=T.candidate_state).
 - exact certificate.
 - constructor.
 - exact original_prefix_run.
 - exact I.io_contract_valid.
 - exact C.cursor_parameters.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - exact I.io_owned_caller_allocations_present.
 - exact initial_cut_uniform.
 - exact initial_cut_heads.
 - reflexivity.
 - reflexivity.
 - exact complete_candidate_control_frames.
 - reflexivity.
 - reflexivity.
 - exists T.source_state,[Q.single_publication_event];exact complete_initial_relation.
 - exact Reach.
Qed.
Example every_runnable_candidate_is_safe_after_any_schedule:
 forall(certificate:phase_source_certificate T.candidate_state)candidate,
 reachable_collective T.candidate_state candidate->collective_local_safety candidate.
Proof.
 intros certificate candidate Reach.
 eapply checked_fused_execution_local_safety with(parameters:=I.io_parameters)(schema:=I.io_schema)(values:=I.io_values)
 (entries:=I.io_entries)(owned:=[1]%nat)(root:=Q.single_publication_root)(origin:=C.cursor_origin)(settings:=R.release_settings)
 (initial_memory:=I.io_owned_memory)(cut:=T.source_state)(source_events:=[Q.single_publication_event])(source_initial:=T.candidate_state)
 (before:=T.candidate_state)(prefix:=[AdvanceThread 1])(full_root:=candidate_root)(candidate_initial:=T.candidate_state).
 - exact certificate.
 - constructor.
 - exact original_prefix_run.
 - exact I.io_contract_valid.
 - exact C.cursor_parameters.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - exact I.io_owned_caller_allocations_present.
 - exact initial_cut_uniform.
 - exact initial_cut_heads.
 - reflexivity.
 - reflexivity.
 - exact complete_candidate_control_frames.
 - reflexivity.
 - reflexivity.
 - exists T.source_state,[Q.single_publication_event];exact complete_initial_relation.
 - exact Reach.
Qed.
Definition mixed_schedule:=[ReleaseBlock 0;AdvanceThread 0;AdvanceThread 1;AdvanceThread 1;ReleaseBlock 1;AdvanceThread 1].
Definition mixed_run:=run_trace mixed_schedule T.candidate_state.
Definition mixed_final:=match mixed_run with Returned(state,_)=>state|_=>T.candidate_state end.
Definition mixed_events:=match mixed_run with Returned(_,events)=>events|_=>[]end.
Example another_block_can_release_and_finish_before_the_pending_store:
 mixed_run=Returned(mixed_final,mixed_events)/\collective_finished mixed_final.
Proof.
 assert(Completed:match mixed_run with Returned _=>true|_=>false end=true)by(vm_compute;reflexivity).
 split.
 - unfold mixed_final,mixed_events;destruct mixed_run as[[state events]|reason| |reason|reason];try discriminate;reflexivity.
 - repeat constructor.
Qed.
Example source_admission_constructs_complete_candidate_progress:
 forall(certificate:phase_source_certificate T.candidate_state),progress_certificate T.candidate_state.
Proof.
 intro certificate.
 eapply checked_fused_execution_progress with(parameters:=I.io_parameters)(schema:=I.io_schema)(values:=I.io_values)
 (entries:=I.io_entries)(owned:=[1]%nat)(root:=Q.single_publication_root)(origin:=C.cursor_origin)(settings:=R.release_settings)
 (initial_memory:=I.io_owned_memory)(cut:=T.source_state)(source_events:=[Q.single_publication_event])(source_initial:=T.candidate_state)
 (before:=T.candidate_state)(prefix:=[AdvanceThread 1])(full_root:=candidate_root).
 - exact certificate.
 - constructor.
 - exact original_prefix_run.
 - exact I.io_contract_valid.
 - exact C.cursor_parameters.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - exact I.io_owned_caller_allocations_present.
 - exact initial_cut_uniform.
 - exact initial_cut_heads.
 - reflexivity.
 - reflexivity.
 - exact complete_candidate_control_frames.
 - reflexivity.
 - reflexivity.
 - exists T.source_state,[Q.single_publication_event];exact complete_initial_relation.
 - exact(source_positive _ (phase_operational _ certificate)).
 - exact(source_valid _ (phase_operational _ certificate)).
Qed.
Example every_maximal_candidate_run_agrees_with_each_complete_source_run:
 forall(certificate:phase_source_certificate T.candidate_state)schedule final events other,
 maximal_finite_execution T.candidate_state schedule final events->
 reachable_collective T.candidate_state other->collective_finished other->block_state_equiv final other.
Proof.
 intros certificate schedule final events other Maximal OtherReach OtherFinished.
 eapply checked_fused_execution_maximal_refinement with(parameters:=I.io_parameters)(schema:=I.io_schema)(values:=I.io_values)
 (entries:=I.io_entries)(owned:=[1]%nat)(root:=Q.single_publication_root)(origin:=C.cursor_origin)(settings:=R.release_settings)
 (initial_memory:=I.io_owned_memory)(cut:=T.source_state)(source_events:=[Q.single_publication_event])(source_initial:=T.candidate_state)
 (before:=T.candidate_state)(prefix:=[AdvanceThread 1])(full_root:=candidate_root)(candidate_initial:=T.candidate_state).
 - exact certificate.
 - constructor.
 - exact original_prefix_run.
 - exact I.io_contract_valid.
 - exact C.cursor_parameters.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - exact I.io_owned_caller_allocations_present.
 - exact initial_cut_uniform.
 - exact initial_cut_heads.
 - reflexivity.
 - reflexivity.
 - exact complete_candidate_control_frames.
 - reflexivity.
 - reflexivity.
 - exists T.source_state,[Q.single_publication_event];exact complete_initial_relation.
 - exact(source_positive _ (phase_operational _ certificate)).
 - exact(source_valid _ (phase_operational _ certificate)).
 - exact Maximal.
 - exact OtherReach.
 - exact OtherFinished.
Qed.
