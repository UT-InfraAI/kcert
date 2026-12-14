(** The common participant relation derives pending generation origins. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Progress PhaseAdmission OperationalCommutation.
From Kcert.Analyses Require Import scheduling.PendingOwnerQueue execution.PendingWriteFrame.
From Kcert.Analyses Require Import fusion.FusedLaunchParticipants fusion.FusedPendingSourceHistory fusion.FusedSourceHistoryFrame collective.CollectiveGenerationFrame.
Import ListNotations.

Theorem fused_pool_pending_generation_origins:forall parameters values owned root origin settings initial pending source candidate,
 fused_launch_pool parameters values owned root origin settings initial pending source candidate->
 Forall(fun event=>In(event_owner event)(collective_owners source))pending->pending_source_generation_origin source pending.
Proof.
 intros parameters values owned root origin settings initial pending source candidate Pool Owners.
 apply Forall_forall;intros event Member.
 pose proof(proj1(Forall_forall _ _)Owners event Member)as Owner.
 unfold collective_owners,pool_owners in Owner;apply in_map_iff in Owner as[physical[Owner Present]].
 apply in_map_iff in Present as[thread[Equal Present]];subst physical.
 destruct(fused_pool_source_member _ _ _ _ _ _ _ _ _ _ _ Pool Present)as[mapped[Mapped Pair]].
 destruct Pair as[thread Empty|context generation frame terminal control events Live Trail Queue Boundary Generation].
 - assert(Inside:In event(pending_owner_queue(participant_owner thread)pending)).
   { apply pending_owner_queue_member;split;[exact Member|symmetry;exact Owner]. }
   rewrite Empty in Inside;contradiction.
 - exists(CollectivePostReplay.nonwaiting_thread context generation(ThreadFragmentContext.fragment_control frame terminal)).
   split;[exact Present|split;[symmetry;exact Owner|exact Generation]].
Qed.

Theorem fused_ready_advance_from_history:forall parameters values owned root origin initial_memory
 initial(certificate:phase_source_certificate initial)state prefix cut first_events suffix current later candidate pending
 memory index thread next ahead_after observation,
 reachable_collective initial state->run_trace prefix state=Returned(cut,first_events)->
 run_trace suffix cut=Returned(current,later)->incl(map MemoryEvent pending)first_events->
 block_generations_uniform(collective_threads cut)->Forall zero_generation_barrier(collective_threads cut)->
 fused_launch_pool parameters values owned root origin(collective_settings current)initial_memory pending(collective_threads current)candidate->
 nth_error(collective_threads current)index=Some thread->nth_error candidate index=Some thread->
 pending_owner_queue(physical_access_context(thread_context(collective_thread thread)))pending=[]->
 pending_write_frame(launch_index_width(settings_limits(collective_settings current)))(settings_memory(collective_settings current))
  pending memory(collective_memory current)->
 step_collective_thread(collective_settings current)(collective_capabilities current)thread(collective_memory current)=Returned(next,ahead_after)->
 collective_access(collective_settings current)thread(collective_memory current)=Returned observation->
 exists after,step_collective_thread(collective_settings current)(collective_capabilities current)thread memory=Returned(next,after)/\
 collective_access(collective_settings current)thread memory=Returned observation/\
 pending_write_frame(launch_index_width(settings_limits(collective_settings current)))(settings_memory(collective_settings current))pending after ahead_after/\
 fused_launch_pool parameters values owned root origin(collective_settings current)initial_memory pending
  (replace_collective index next(collective_threads current))(replace_collective index next candidate).
Proof.
 intros parameters values owned root origin initial_memory initial certificate state prefix cut first_events suffix current later candidate pending
 memory index thread next ahead_after observation Reach Prefix Suffix Included CutUniform CutHeads Pool Selected Candidate Queue Frame Step Access.
 eapply admitted_fused_ready_advance;
 [exact certificate|exact Reach|exact Prefix|exact Suffix|exact Included|exact CutUniform|exact CutHeads| |exact Pool|exact Selected|exact Candidate|exact Queue|exact Frame|exact Step|exact Access].
 eapply fused_pool_pending_generation_origins;[exact Pool|].
 eapply source_history_pending_owner_coverage;[exact Prefix|exact Suffix|exact Included].
Qed.
