(** Complete progress and pending origin facts use checked shared evidence. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace AccessEvents Ordering MemoryTotality OperationalCommutation.
From Kcert.Analyses Require Import prefix.InferredPrefixCursor execution.PendingWriteFrame scheduling.PendingOwnerQueue readonly.ReadonlyFixedViews collective.CollectivePostReplay scheduling.ThreadFragmentContext.
From Kcert.Test.ir Require Import ReadonlyFusionRegression InferredReadWriteFramesRegression InferredPrefixCursorRegression
 PendingReleaseFrameRegression PrefixTrailQueueRegression.
From Kcert.Analyses Require Import fusion.FusedLaunchParticipants fusion.FusedParticipantProgress fusion.FusedPendingOrigin fusion.FusedPendingSourceHistory.
From Kcert.Test.ir Require Import FusedLaunchParticipantsRegression.
From Kcert.Spec.machine Require Import PhaseAdmission Progress CollectiveRank.
From Kcert.Analyses Require Import fusion.FusedLaunchSafety collective.CollectiveGenerationFrame.
Import ListNotations.
Module F:=ReadonlyFusionRegression.
Module I:=InferredReadWriteFramesRegression.
Module C:=InferredPrefixCursorRegression.
Module R:=PendingReleaseFrameRegression.
Module Q:=PrefixTrailQueueRegression.
Module T:=FusedLaunchParticipantsRegression.
Example the_checked_prefix_has_complete_constructive_progress:exists remaining next after observation,
 step_collective_thread R.release_settings(collective_capabilities R.release_source)T.prefix_candidate I.io_owned_memory=Returned(next,after)/\
 collective_access R.release_settings T.prefix_candidate I.io_owned_memory=Returned observation/\
 T.relation remaining T.prefix_source next/\pending_write_frame Index64 F.fusion_config remaining after Q.single_publication_after/\
 incl remaining[Q.single_publication_event].
Proof.
 destruct(fused_participant_ready_or_prefix_step I.io_parameters I.io_schema I.io_values I.io_entries[1]%nat
  Q.single_publication_root C.cursor_origin R.release_settings I.io_owned_memory(collective_capabilities R.release_source)
  [Q.single_publication_event]T.prefix_source T.prefix_candidate I.io_owned_memory Q.single_publication_after
  I.io_contract_valid C.cursor_parameters ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)I.io_owned_caller_allocations_present
  T.actual_store_prefix_belongs_to_the_common_relation ltac:(vm_compute;reflexivity)
  ltac:(split;[apply memory_initialized_extension_refl|apply fixed_views_memory_agree_refl])Q.single_publication_pending_frame)
  as[[Same Empty]|[remaining[next[after[observation[Step[Access[Pair[Memory[Frame[Others Included]]]]]]]]]]].
 - intros a b A B Other;cbn in A,B;destruct A as[<-|[]];destruct B as[<-|[]];exfalso;apply Other;reflexivity.
 - discriminate.
 - exists remaining,next,after,observation;split;[exact Step|split;[exact Access|split;[exact Pair|split;assumption]]].
Qed.
Example pending_origins_are_derived_from_the_common_pool:
 pending_source_generation_origin(collective_threads T.source_state)[Q.single_publication_event].
Proof.
 eapply fused_pool_pending_generation_origins;[exact T.common_pool|].
 constructor;[vm_compute;tauto|constructor].
Qed.
Example an_unfinished_prefix_cannot_use_a_later_generation:
 ~fused_launch_participant I.io_parameters I.io_values[1]%nat Q.single_publication_root C.cursor_origin R.release_settings I.io_owned_memory
 [Q.single_publication_event]
 (nonwaiting_thread(R.release_context 0)1(fragment_control T.prefix_frame Q.single_publication_end))
 (nonwaiting_thread(R.release_context 0)1(fragment_control T.prefix_frame Q.single_publication_start)).
Proof. intro Pair;inversion Pair;subst;discriminate. Qed.
Example source_admission_and_the_shared_relation_give_candidate_local_safety:
 forall(certificate:phase_source_certificate T.candidate_state),collective_local_safety T.candidate_state.
Proof.
 intro certificate.
 eapply fused_related_candidate_local_safety with(parameters:=I.io_parameters)(schema:=I.io_schema)(values:=I.io_values)
 (entries:=I.io_entries)(owned:=[1]%nat)(root:=Q.single_publication_root)(origin:=C.cursor_origin)(initial_memory:=I.io_owned_memory)
 (initial:=T.candidate_state)(state:=T.candidate_state)(prefix:=[AdvanceThread 1])(cut:=T.source_state)
 (source_events:=[Q.single_publication_event])(suffix:=[])(current:=T.source_state)(later:=[])(pending:=[Q.single_publication_event]).
 - exact certificate.
 - exact I.io_contract_valid.
 - exact C.cursor_parameters.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - exact I.io_owned_caller_allocations_present.
 - constructor.
 - vm_compute;reflexivity.
 - reflexivity.
 - intros event Member;exact Member.
 - eapply one_generation_pool_uniform with(generation:=0%N);repeat constructor.
 - repeat constructor.
 - reflexivity.
 - reflexivity.
 - exact T.common_pool.
 - split;[apply memory_initialized_extension_refl|apply fixed_views_memory_agree_refl].
 - exact Q.single_publication_pending_frame.
Qed.
