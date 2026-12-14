(** Two physical blocks keep their exact nested prefix events in the launch. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace Progress AccessEvents Ordering PhaseAdmission.
From Kcert.Analyses Require Import prefix.InferredPrefixTrail prefix.PendingPrefixInitialization execution.PendingWriteFrame scheduling.PendingOwnerQueue.
From Kcert.Test.ir Require Import ReadonlyFusionRegression PendingReleaseFrameRegression PendingPrefixInitializationRegression BarrierCutAdmissionRegression
 PendingWriteFrameRegression PrefixIndependenceAdmissionRegression.
From Kcert.Analyses Require Import collective.ObservedPrefixCollective collective.SourceAlignedPrefixPool.
Import ListNotations.
Module F:=ReadonlyFusionRegression.
Module R:=PendingReleaseFrameRegression.
Module I:=PendingPrefixInitializationRegression.
Module A:=BarrierCutAdmissionRegression.
Module W:=PendingWriteFrameRegression.
Module D:=PrefixIndependenceAdmissionRegression.
Definition pool_entries:=[I.initialization_entry false;I.initialization_entry true].
Definition observed_pool:barrier_state:={|collective_settings:=R.release_settings;collective_capabilities:=collective_capabilities A.cut_initial;
 collective_threads:=map(prefix_initial_thread(R.release_context 0)0)pool_entries;collective_memory:=A.cut_memory;collective_publications:=[]|}.
Lemma both_prefix_entries_are_physical:Forall(physical_prefix_entry R.release_settings)pool_entries.
Proof.
 constructor;[|constructor;[|constructor]].
 - exists(R.release_context 0);split;[reflexivity|exact(proj1 R.both_block_contexts_are_valid)].
 - exists(R.release_context 1);split;[reflexivity|exact(proj2 R.both_block_contexts_are_valid)].
Qed.
Example both_nested_paths_construct_an_actual_collective_trace:exists trails schedule,
 observed_prefix_initialization Index64 F.fusion_config pool_entries A.cut_memory I.initialization_final_memory trails/\
 run_trace schedule observed_pool=Returned
 (with_collective observed_pool(map(prefix_final_thread(R.release_context 0)0)pool_entries)I.initialization_final_memory[],map MemoryEvent(concat trails)).
Proof.
 destruct I.actual_prefixes_supply_the_initialization_paths as[trails Paths].
 destruct(observed_prefix_pool_collective(R.release_context 0)R.release_settings(collective_capabilities A.cut_initial)0
  pool_entries A.cut_memory I.initialization_final_memory trails Paths both_prefix_entries_are_physical observed_pool[]eq_refl eq_refl eq_refl eq_refl)
  as[schedule Run].
 exists trails,schedule;split;assumption.
Qed.
Example the_whole_pool_frame_and_independence_come_from_source_admission:
 forall(certificate:phase_source_certificate observed_pool),exists trails schedule,
 run_trace schedule observed_pool=Returned
 (with_collective observed_pool(map(prefix_final_thread(R.release_context 0)0)pool_entries)I.initialization_final_memory[],map MemoryEvent(concat trails))/\
 pending_write_frame Index64 F.fusion_config(initial_pending_publications trails)A.cut_memory I.initialization_final_memory/\
 Forall2(fun entry events=>pending_owner_queue(prefix_entry_owner entry)(initial_pending_publications trails)=write_trail events)pool_entries trails/\
 (forall pending,incl pending(initial_pending_publications trails)->forall first second,
  In first pending->In second pending->event_owner first<>event_owner second->~byte_conflict first second).
Proof.
 intro certificate;destruct I.actual_prefixes_supply_the_initialization_paths as[trails Paths].
 assert(Equal:prefix_store_trails_equal trails trails).
 { clear Paths;unfold prefix_store_trails_equal;induction trails;constructor;auto. }
 destruct(source_aligned_prefix_pool observed_pool certificate observed_pool(R.release_context 0)0
  pool_entries pool_entries I.initialization_final_memory trails trails(ReachInitial _)Paths
  both_prefix_entries_are_physical eq_refl Paths I.physical_prefix_owners_are_distinct Equal)as[schedule Result].
 exists trails,schedule;exact Result.
Qed.
Example candidate_write_projection_keeps_source_event_membership:forall trails event,
 In event(initial_pending_publications trails)->In event(concat trails).
Proof. intros;eapply pending_publications_in_source_events;exact H. Qed.
Example a_logical_owner_cannot_supply_a_physical_prefix_entry:
 ~physical_prefix_entry R.release_settings
 {|prefix_execution_context:=F.fusion_context;prefix_initial_control:=ThreadFinished;prefix_terminal_control:=ThreadFinished|}.
Proof. intros[context[Equal Bound]];discriminate. Qed.
Example released_block_order_cannot_justify_a_conflicting_other_block:
 forall events first second,phase_ordered_trace events->In(MemoryEvent first)events->In(MemoryEvent second)events->
 context_block(event_owner first)<>context_block(event_owner second)->~byte_conflict first second.
Proof. exact phase_ordered_cross_block_independent. Qed.
Example a_conflicting_store_pair_cannot_acquire_order_from_an_empty_suffix:
 ~phase_ordered_trace[MemoryEvent W.left_event;MemoryEvent D.overlapping_peer_event].
Proof. exact D.an_overlapping_peer_store_has_no_phase_order_without_a_release. Qed.
