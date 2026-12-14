(** Actual source histories retain the owner facts used by candidate progress. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory AccessEvents LaunchContext ThreadStep Interleaving Barrier Trace Progress OperationalCommutation.
From Kcert.Analyses Require Import collective.BlockPoolOrdering collective.IterationCollective admission.IndependentCollectiveAdmission.
Import ListNotations.

Theorem actual_reachable_owner_pool:forall initial state,
 reachable_collective initial state->collective_owners(collective_threads state)=collective_owners(collective_threads initial).
Proof.
 intros initial state Reach;induction Reach;[reflexivity|].
 rewrite(actual_traced_action_owner_pool _ _ _ _ H);exact IHReach.
Qed.
Theorem actual_run_owner_pool:forall schedule state final events,
 run_trace schedule state=Returned(final,events)->collective_owners(collective_threads final)=collective_owners(collective_threads state).
Proof.
 intros schedule state final events Run;eapply actual_reachable_owner_pool;eapply run_trace_reachable;[constructor|exact Run].
Qed.
Theorem actual_trace_event_owner_in_pool:forall schedule state final events event,
 run_trace schedule state=Returned(final,events)->In(MemoryEvent event)events->In(event_owner event)(collective_owners(collective_threads state)).
Proof.
 intros schedule state final events event Run Member.
 destruct(run_trace_memory_origin _ _ _ _ _ _(ReachInitial state)Run Member)as[before[index[thread[Reach[At Access]]]]].
 rewrite<-(actual_reachable_owner_pool _ _ Reach),(collective_actual_access_owner _ _ _ _ Access).
 unfold collective_owners,pool_owners;rewrite !map_map;apply in_map_iff;exists thread;split;[reflexivity|eapply nth_error_In;exact At].
Qed.
Theorem source_history_pending_owner_coverage:forall prefix state cut first_events suffix current later pending,
 run_trace prefix state=Returned(cut,first_events)->run_trace suffix cut=Returned(current,later)->
 incl(map MemoryEvent pending)first_events->
 Forall(fun event=>In(event_owner event)(collective_owners(collective_threads current)))pending.
Proof.
 intros prefix state cut first_events suffix current later pending Prefix Suffix Included.
 rewrite(actual_run_owner_pool _ _ _ _ Suffix),(actual_run_owner_pool _ _ _ _ Prefix).
 apply Forall_forall;intros event Member;eapply actual_trace_event_owner_in_pool;[exact Prefix|].
 apply Included;apply in_map;exact Member.
Qed.
