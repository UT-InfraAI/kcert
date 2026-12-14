(** * Ownership-derived independence and deterministic complete phase schedules *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Ordering Progress CollectiveRank
  MemoryEquivalence OperationalCommutation BlockCommutation OperationalFork OperationalConfluence OwnershipFrontier PhaseSchedule.
From Kcert.Spec.profiles.a100_v0 Require Import Barrier.
From Kcert.Test.ir Require Import BarrierRegression TraceRegression EventCommutationRegression CollectiveRankRegression OperationalCommutationRegression BlockCommutationRegression OperationalConfluenceRegression.
Import ListNotations.
Open Scope Z_scope.
Lemma unsupported_not_returned : forall (A:Type) reason (value:A),@Unsupported A reason<>Returned value.
Proof. intros A reason value H. discriminate. Qed.
Definition shared_policy : permission_policy := fun _ _=>SharedReadPermission.
Definition partition_policy : permission_policy := fun _ address=>if address<?4 then ExclusivePermission (TraceRegression.owner 0) else ExclusivePermission (TraceRegression.owner 1).
Lemma first_write_owned : event_owned partition_policy EventCommutationRegression.write0.
Proof. intros address Hrange. unfold permission_allows,partition_policy. cbn in Hrange. destruct (address<?4) eqn:E;[reflexivity|apply Z.ltb_ge in E;lia]. Qed.
Lemma second_write_owned : event_owned partition_policy EventCommutationRegression.write1.
Proof. intros address Hrange. unfold permission_allows,partition_policy. cbn in Hrange. destruct (address<?4) eqn:E;[apply Z.ltb_lt in E;lia|reflexivity]. Qed.
Example byte_ownership_implies_the_two_stores_do_not_conflict : ~byte_conflict EventCommutationRegression.write0 EventCommutationRegression.write1.
Proof. apply (owned_distinct_events_nonconflicting partition_policy _ _ first_write_owned second_write_owned). vm_compute. discriminate. Qed.
Example shared_read_permissions_allow_overlapping_reads : event_owned shared_policy EventCommutationRegression.read0 /\ event_owned shared_policy OperationalCommutationRegression.read0_owner1.
Proof. split;intros address Hrange;reflexivity. Qed.
Example a_shared_read_permission_cannot_admit_a_write : ~event_owned shared_policy EventCommutationRegression.write0.
Proof. intros H. specialize (H 0 ltac:(change (0<=0<4);lia)). vm_compute in H. discriminate. Qed.
Definition crossing_write := access_event (TraceRegression.owner 0) WriteAccess 8 (BarrierRegression.object (WorkgroupDomain 0)) 0 Store64 (Bits (Integer W64) 42) [42;0;0;0;0;0;0;0].
Example ownership_checks_every_byte_of_a_wide_access : ~event_owned partition_policy crossing_write.
Proof. intros H. specialize (H 4 ltac:(change (0<=4<8);lia)). vm_compute in H. discriminate. Qed.
Lemma ready_access_events : forall index next events,
  traced_action (AdvanceThread index) OperationalCommutationRegression.ready=Returned (next,events) ->
  (index=0%nat /\ events=[MemoryEvent EventCommutationRegression.write0]) \/ (index=1%nat /\ events=[MemoryEvent EventCommutationRegression.write1]).
Proof.
  intros [|[|index]] next events H.
  - left. split;[reflexivity|]. vm_compute in H. symmetry. eapply OperationalConfluenceRegression.returned_events_equal. exact H.
  - right. split;[reflexivity|]. vm_compute in H. symmetry. eapply OperationalConfluenceRegression.returned_events_equal. exact H.
  - assert (Hlength:List.length (collective_threads OperationalCommutationRegression.ready)=2%nat) by (vm_compute;reflexivity).
    assert (Eout:nth_error (collective_threads OperationalCommutationRegression.ready) (S (S index))=None).
    { apply nth_error_None. rewrite Hlength. lia. }
    unfold traced_action in H;cbn [collective_action] in H. unfold advance_collective in H. rewrite Eout in H. vm_compute in H. exfalso. exact (unsupported_not_returned _ _ _ H).
Qed.
Lemma ready_owned : frontier_owned OperationalCommutationRegression.ready partition_policy.
Proof.
  intros index next events H access Hin. destruct (ready_access_events _ _ _ H) as [[Ei Ee]|[Ei Ee]];rewrite Ee in Hin;destruct Hin as [E|[]];inversion E;subst access;
    [exact first_write_owned|exact second_write_owned].
Qed.
Lemma ready_valid : collective_valid OperationalCommutationRegression.ready.
Proof.
  eapply (run_barrier_schedule_valid OperationalCommutationRegression.queries OperationalCommutationRegression.initial OperationalCommutationRegression.ready).
  - eapply (initialize_barriers_valid BarrierRegression.settings a100_barrier_capabilities BarrierRegression.communicate BarrierRegression.participants BarrierRegression.memory OperationalCommutationRegression.initial). vm_compute. reflexivity.
  - pose proof (run_trace_erasure OperationalCommutationRegression.queries OperationalCommutationRegression.initial) as E.
    rewrite OperationalCommutationRegression.checked_queries in E. exact (eq_sym E).
Qed.
Example actual_ready_stores_have_an_ownership_derived_frontier : frontier_nonconflicting OperationalCommutationRegression.ready.
Proof. apply (owned_frontier_independent _ partition_policy ready_valid ready_owned). Qed.
Lemma barrier_frontier_owned : forall state,reachable_collective CollectiveRankRegression.before state -> frontier_owned state shared_policy.
Proof. intros state Hr index next events E access Hin.
  rewrite (OperationalConfluenceRegression.checkpoint_advances_silent _ _ _ _ (CollectiveRankRegression.reachable_checkpoint state Hr) E) in Hin. contradiction. Qed.
Definition ownership_certificate := ownership_source_certificate CollectiveRankRegression.before (fun _=>shared_policy)
  (source_positive _ OperationalConfluenceRegression.certificate) (source_valid _ OperationalConfluenceRegression.certificate)
  (source_local_safety _ OperationalConfluenceRegression.certificate) (source_uniform _ OperationalConfluenceRegression.certificate) barrier_frontier_owned.
Example ownership_proofs_supply_the_operational_source_certificate : forall schedule final events,
  maximal_finite_execution CollectiveRankRegression.before schedule final events -> collective_finished final.
Proof. exact (admitted_maximal_run_finished _ ownership_certificate). Qed.
Definition canonical_barrier := [AdvanceThread 0;AdvanceThread 1;ReleaseBlock 0;AdvanceThread 0;AdvanceThread 1].
Example the_phase_scheduler_constructs_the_barrier_reference : run_phase_schedule 6 CollectiveRankRegression.before=
  Returned (canonical_barrier,(CollectiveRankRegression.both_done,[PublicationEvent CollectiveRankRegression.publication])).
Proof. vm_compute. reflexivity. Qed.
Example five_successful_actions_are_enough_for_the_barrier_reference : run_phase_schedule 5 CollectiveRankRegression.before=
  Returned (canonical_barrier,(CollectiveRankRegression.both_done,[PublicationEvent CollectiveRankRegression.publication])).
Proof. vm_compute. reflexivity. Qed.
Example insufficient_phase_fuel_is_exhaustion : run_phase_schedule 4 CollectiveRankRegression.before=Exhausted.
Proof. vm_compute. reflexivity. Qed.
Example a_finished_state_needs_no_phase_fuel : run_phase_schedule 0 CollectiveRankRegression.both_done=Returned ([],(CollectiveRankRegression.both_done,[])).
Proof. vm_compute. reflexivity. Qed.
Example a_waiting_thread_does_not_prevent_its_peer_from_advancing : phase_choice CollectiveRankRegression.left_wait=Some (AdvanceThread 1).
Proof. vm_compute. reflexivity. Qed.
Example a_ready_first_block_releases_before_another_block_runs : phase_choice BlockCommutationRegression.waiting=Some (ReleaseBlock 0).
Proof. vm_compute. reflexivity. Qed.
Example canonical_phase_results_agree_with_every_maximal_schedule : exists schedule final events,
  run_phase_schedule (collective_variant CollectiveRankRegression.before) CollectiveRankRegression.before=Returned (schedule,(final,events)) /\
  run_trace schedule CollectiveRankRegression.before=Returned (final,events) /\ collective_finished final /\
  (List.length schedule<=collective_variant CollectiveRankRegression.before)%nat /\
  forall other_schedule other other_events,maximal_finite_execution CollectiveRankRegression.before other_schedule other other_events -> block_state_equiv final other.
Proof. exact (bounded_phase_reference _ ownership_certificate). Qed.
Definition two_blocks_schedule := [AdvanceThread 0;AdvanceThread 1;ReleaseBlock 0;AdvanceThread 0;AdvanceThread 1;
  AdvanceThread 2;AdvanceThread 3;ReleaseBlock 2;AdvanceThread 2;AdvanceThread 3].
Definition two_blocks_complete := match run_trace two_blocks_schedule BlockCommutationRegression.initial with Returned (state,_)=>state | _=>BlockCommutationRegression.initial end.
Example the_scheduler_completes_one_block_before_the_next_block : run_phase_schedule 12 BlockCommutationRegression.initial=
  Returned (two_blocks_schedule,(two_blocks_complete,[PublicationEvent (BlockCommutationRegression.pub 0);PublicationEvent (BlockCommutationRegression.pub 1)])).
Proof. vm_compute. reflexivity. Qed.
Example the_constructed_two_block_reference_finishes : collective_finished two_blocks_complete.
Proof. apply collective_finishedb_spec. vm_compute. reflexivity. Qed.
Example a_mismatched_occurrence_stays_blocked : run_phase_schedule 10 CollectiveRankRegression.divergent=Blocked "barrier participants not ready"%string.
Proof. vm_compute. reflexivity. Qed.
Example canonical_communication_preserves_the_real_shared_memory_outputs :
  bind_execution (run_phase_schedule 20 OperationalCommutationRegression.initial) (fun '(_,(final,_))=>
    bind_execution (eval_memref_load Index64 BarrierRegression.cfg (TraceRegression.owner 0) (collective_memory final) (BarrierRegression.view 9 GlobalDomain) [Bits Index 0]) (fun a=>
    bind_execution (eval_memref_load Index64 BarrierRegression.cfg (TraceRegression.owner 1) (collective_memory final) (BarrierRegression.view 9 GlobalDomain) [Bits Index 1]) (fun b=>Returned [a;b])))=
  Returned [Bits (Integer W32) 43;Bits (Integer W32) 42].
Proof. vm_compute. reflexivity. Qed.
