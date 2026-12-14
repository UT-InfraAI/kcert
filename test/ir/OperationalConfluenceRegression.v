(** * Actual forks, source premises, and equivalent results for all maximal schedules *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Ordering Progress CollectiveRank
  MemoryEquivalence OperationalMemory OperationalCommutation BlockCommutation BlockAdvance OperationalFork OperationalConfluence.
From Kcert.Spec.profiles.a100_v0 Require Import Barrier.
From Kcert.Test.ir Require Import BarrierRegression CollectiveRankRegression OperationalCommutationRegression BlockCommutationRegression.
Import ListNotations.
Open Scope Z_scope.
Lemma returned_events_equal : forall (A:Type) (a b:A) (first second:list machine_event),
  Returned (a,first)=Returned (b,second) -> first=second.
Proof. intros A a b first second H. inversion H. reflexivity. Qed.
Lemma checkpoint_advances_silent : forall state index next events,
  In state CollectiveRankRegression.checkpoints -> traced_action (AdvanceThread index) state=Returned (next,events) -> events=[].
Proof.
  intros state [|[|index]] next events Hin H.
  all: destruct Hin as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]];subst state.
  all: try (unfold traced_action,collective_action,advance_collective in H;cbn in H;rewrite nth_error_nil in H;discriminate).
  all: vm_compute in H;try discriminate;symmetry;eapply returned_events_equal;exact H.
Qed.
Lemma checkpoint_frontiers_independent : forall state,In state CollectiveRankRegression.checkpoints -> frontier_nonconflicting state.
Proof.
  intros state Hin first second left right first_events second_events Hneq Ef Es a b Ha Hb.
  rewrite (checkpoint_advances_silent _ _ _ _ Hin Ef) in Ha. contradiction.
Qed.
Definition certificate : operational_source_certificate CollectiveRankRegression.before :=
  {|source_positive:=initialize_barriers_positive _ _ _ _ _ _ CollectiveRankRegression.initial_state_checked;
    source_valid:=initialize_barriers_valid _ _ _ _ _ _ CollectiveRankRegression.initial_state_checked;
    source_local_safety:=fun state Hr=>CollectiveRankRegression.checkpoint_safety state (CollectiveRankRegression.reachable_checkpoint state Hr);
    source_uniform:=fun state Hr=>CollectiveRankRegression.checkpoint_uniform state (CollectiveRankRegression.reachable_checkpoint state Hr);
    source_independent_frontier:=fun state Hr=>checkpoint_frontiers_independent state (CollectiveRankRegression.reachable_checkpoint state Hr)|}.
Example every_maximal_schedule_of_the_barrier_program_finishes : forall schedule final events,
  maximal_finite_execution CollectiveRankRegression.before schedule final events -> collective_finished final.
Proof. exact (admitted_maximal_run_finished _ certificate). Qed.
Example every_pair_of_maximal_schedules_has_the_same_observation : forall left_schedule right_schedule left right left_events right_events,
  maximal_finite_execution CollectiveRankRegression.before left_schedule left left_events ->
  maximal_finite_execution CollectiveRankRegression.before right_schedule right right_events -> block_state_equiv left right.
Proof. exact (admitted_maximal_runs_equivalent _ certificate). Qed.
Lemma checked_complete : maximal_finite_execution CollectiveRankRegression.before
  [AdvanceThread 0;AdvanceThread 1;ReleaseBlock 0;AdvanceThread 0;AdvanceThread 1]
  CollectiveRankRegression.both_done [PublicationEvent CollectiveRankRegression.publication].
Proof. apply finished_execution_maximal;[vm_compute;reflexivity|apply collective_finishedb_spec;vm_compute;reflexivity]. Qed.
Example all_maximal_results_match_a_concrete_complete_reference : forall schedule final events,
  maximal_finite_execution CollectiveRankRegression.before schedule final events -> block_state_equiv CollectiveRankRegression.both_done final.
Proof. intros. eapply (admitted_maximal_runs_equivalent _ certificate);[exact checked_complete|exact H]. Qed.
Example a_bounded_complete_reference_exists_without_a_supplied_schedule : exists schedule final events,
  run_trace schedule CollectiveRankRegression.before=Returned (final,events) /\ collective_finished final /\
  (List.length schedule<=collective_variant CollectiveRankRegression.before)%nat /\
  forall other_schedule other other_events,maximal_finite_execution CollectiveRankRegression.before other_schedule other other_events -> block_state_equiv final other.
Proof. exact (admitted_complete_reference_exists _ certificate). Qed.
Example the_two_enabled_arrivals_join : collective_action_diamond CollectiveRankRegression.before.
Proof. apply frontier_actions_join. apply checkpoint_frontiers_independent. left. reflexivity. Qed.
Example two_release_choices_in_one_block_give_the_same_state_and_event : forall left right a b,
  traced_action (ReleaseBlock 0) CollectiveRankRegression.both_wait=Returned (left,a) ->
  traced_action (ReleaseBlock 1) CollectiveRankRegression.both_wait=Returned (right,b) -> left=right /\ a=b.
Proof. intros. eapply (traced_release_same_block 0 1 CollectiveRankRegression.both_wait);
  [reflexivity|reflexivity|reflexivity|exact H|exact H0]. Qed.
Definition second_store_alone := match traced_action (AdvanceThread 1) OperationalCommutationRegression.ready with
  Returned (state,_)=>state | _=>OperationalCommutationRegression.ready end.
Example independently_enabled_stores_join_with_their_exact_events : exists a b,
  traced_action (AdvanceThread 1) OperationalCommutationRegression.first_store=Returned (a,[MemoryEvent OperationalCommutationRegression.write1]) /\
  traced_action (AdvanceThread 0) second_store_alone=Returned (b,[MemoryEvent OperationalCommutationRegression.write0]) /\ collective_state_equiv a b.
Proof.
  eapply (traced_advance_memory_fork 0 1 OperationalCommutationRegression.ready OperationalCommutationRegression.first_store second_store_alone);
    [discriminate|exact OperationalCommutationRegression.checked_first_store|vm_compute;reflexivity|].
  intros x y [Ex|[]] [Ey|[]]. inversion Ex;inversion Ey;subst. exact OperationalCommutationRegression.stores_nonconflicting.
Qed.
Definition global_store_thread := start_collective {|thread_context:=BlockCommutationRegression.context 1 0;
  thread_state:=initial_thread_control (RegionDo (StoreInstruction 5 3 [0]%nat) (BarrierRegression.barrier 7 (RegionEnd ReturnExit []))) (BarrierRegression.env 44)|}.
Definition store_state := with_collective BlockCommutationRegression.waiting
  (replace_collective 2 global_store_thread (collective_threads BlockCommutationRegression.waiting)) BarrierRegression.memory [].
Definition released_store := match traced_action (ReleaseBlock 0) store_state with Returned (state,_)=>state | _=>store_state end.
Definition after_store := match traced_action (AdvanceThread 2) released_store with Returned (state,_)=>state | _=>released_store end.
Definition store_events := match traced_action (AdvanceThread 2) released_store with Returned (_,events)=>events | _=>[] end.
Lemma checked_release_store : traced_action (ReleaseBlock 0) store_state=Returned (released_store,[PublicationEvent (BlockCommutationRegression.pub 0)]).
Proof. vm_compute. reflexivity. Qed.
Lemma checked_store : traced_action (AdvanceThread 2) released_store=Returned (after_store,store_events).
Proof. vm_compute. reflexivity. Qed.
Example an_actual_global_store_moves_before_another_blocks_release : exists swapped final,
  traced_action (AdvanceThread 2) store_state=Returned (swapped,store_events) /\
  traced_action (ReleaseBlock 0) swapped=Returned (final,[PublicationEvent (BlockCommutationRegression.pub 0)]) /\ collective_state_equiv after_store final.
Proof. eapply (traced_release_advance_diamond 0 2 store_state released_store after_store);
  [reflexivity|reflexivity|vm_compute;discriminate|exact checked_release_store|exact checked_store]. Qed.
Example the_cross_block_store_keeps_its_value :
  eval_memref_load Index64 BarrierRegression.cfg {|context_block:=1;context_thread:=0|} (collective_memory after_store)
    (BarrierRegression.view 9 GlobalDomain) [Bits Index 0]=Returned (Bits (Integer W32) 44).
Proof. vm_compute. reflexivity. Qed.
Example a_successful_same_block_advance_cannot_compete_with_release : forall advanced advance_events released release_events,
  traced_action (ReleaseBlock 0) CollectiveRankRegression.both_wait=Returned (released,release_events) ->
  traced_action (AdvanceThread 1) CollectiveRankRegression.both_wait=Returned (advanced,advance_events) -> False.
Proof. intros. pose proof (traced_release_advance_distinct_blocks 0 1 CollectiveRankRegression.both_wait _ _ _ _
  (CollectiveRankRegression.waiting_thread 0) (CollectiveRankRegression.waiting_thread 1) eq_refl eq_refl H H0). apply H1. reflexivity. Qed.
Definition conflict_first := match traced_action (AdvanceThread 0) OperationalCommutationRegression.conflict_initial with
  Returned (state,_)=>state | _=>OperationalCommutationRegression.conflict_initial end.
Definition conflict_second := match traced_action (AdvanceThread 1) OperationalCommutationRegression.conflict_initial with
  Returned (state,_)=>state | _=>OperationalCommutationRegression.conflict_initial end.
Definition conflict_write1 := access_event {|context_block:=0;context_thread:=1|} WriteAccess 8
  (BarrierRegression.object (WorkgroupDomain 0)) 0 Store32 (Bits (Integer W32) 43) [43;0;0;0].
Example conflicting_stores_fail_frontier_independence : ~frontier_nonconflicting OperationalCommutationRegression.conflict_initial.
Proof.
  intros H. assert (Ea:traced_action (AdvanceThread 0) OperationalCommutationRegression.conflict_initial=
    Returned (conflict_first,[MemoryEvent OperationalCommutationRegression.write0])) by (vm_compute;reflexivity).
  assert (Eb:traced_action (AdvanceThread 1) OperationalCommutationRegression.conflict_initial=
    Returned (conflict_second,[MemoryEvent conflict_write1])) by (vm_compute;reflexivity).
  apply (H 0%nat 1%nat conflict_first conflict_second [MemoryEvent OperationalCommutationRegression.write0] [MemoryEvent conflict_write1]
    ltac:(discriminate) Ea Eb OperationalCommutationRegression.write0 conflict_write1 ltac:(left;reflexivity) ltac:(left;reflexivity)).
  apply byte_conflictb_spec. vm_compute. reflexivity.
Qed.
Definition global_load_thread := start_collective {|thread_context:=BlockCommutationRegression.context 1 0;
  thread_state:=initial_thread_control (RegionDo (LoadInstruction 10 5 [0]%nat) (BarrierRegression.barrier 7 (RegionEnd ReturnExit []))) (BarrierRegression.env 44)|}.
Definition load_state := with_collective store_state (replace_collective 2 global_load_thread (collective_threads store_state)) (collective_memory after_store) [].
Definition released_load := match traced_action (ReleaseBlock 0) load_state with Returned (state,_)=>state | _=>load_state end.
Definition after_load := match traced_action (AdvanceThread 2) released_load with Returned (state,_)=>state | _=>released_load end.
Definition load_events := match traced_action (AdvanceThread 2) released_load with Returned (_,events)=>events | _=>[] end.
Example an_actual_global_read_moves_before_another_blocks_release : exists swapped final,
  traced_action (AdvanceThread 2) load_state=Returned (swapped,load_events) /\
  traced_action (ReleaseBlock 0) swapped=Returned (final,[PublicationEvent (BlockCommutationRegression.pub 0)]) /\ collective_state_equiv after_load final.
Proof. eapply (traced_release_advance_diamond 0 2 load_state released_load after_load);
  [reflexivity|reflexivity|vm_compute;discriminate|vm_compute;reflexivity|vm_compute;reflexivity]. Qed.
Example replayed_cross_block_reads_keep_their_exact_ssa_value : forall final,
  collective_state_equiv after_load final -> match nth_error (collective_threads final) 2 with
  Some thread=>match thread_state (collective_thread thread) with ThreadRunning _ _ _ env _=>env 10%nat=Some (ScalarBinding (Bits (Integer W32) 44)) | _=>False end
  | _=>False end.
Proof. intros final [_ [_ [E _]]]. rewrite <- E. vm_compute. reflexivity. Qed.
Definition cross_suffix := [AdvanceThread 2;ReleaseBlock 2;AdvanceThread 0;AdvanceThread 1;AdvanceThread 2;AdvanceThread 3].
Definition cross_complete := match run_trace (ReleaseBlock 0::AdvanceThread 2::cross_suffix) store_state with Returned (state,_)=>state | _=>store_state end.
Definition cross_events := match run_trace (ReleaseBlock 0::AdvanceThread 2::cross_suffix) store_state with Returned (_,events)=>events | _=>[] end.
Example a_cross_block_swap_keeps_the_later_other_block_barrier : exists after release_events advance_events prefix_events suffix_events,
  cross_events=prefix_events++release_events++advance_events++suffix_events /\
  run_trace (AdvanceThread 2::ReleaseBlock 0::cross_suffix) store_state=Returned (after,prefix_events++advance_events++release_events++suffix_events) /\
  collective_state_equiv cross_complete after.
Proof.
  eapply (contextual_release_advance_swap [] cross_suffix 0 2 store_state cross_complete cross_events);
    [vm_compute;reflexivity|].
  intros state events E. cbn in E. destruct (OperationalCommutationRegression.returned_pair_equal _ _ _ _ _ _ E) as [Es Ee];subst state events.
  eexists _,_. split;[reflexivity|]. split;[reflexivity|]. vm_compute. discriminate.
Qed.
Example the_cross_block_suffix_finishes_all_four_threads : collective_finished cross_complete.
Proof. apply collective_finishedb_spec. vm_compute. reflexivity. Qed.
Example fair_paused_schedules_eventually_have_equivalent_finished_observations : forall left_states left_choices left_events right_states right_choices right_events,
  stuttering_execution CollectiveRankRegression.before left_states left_choices left_events -> transition_fair left_states left_choices ->
  stuttering_execution CollectiveRankRegression.before right_states right_choices right_events -> transition_fair right_states right_choices ->
  forall left_start right_start,exists left_end right_end,(left_start<=left_end)%nat /\ (right_start<=right_end)%nat /\
    collective_finished (left_states left_end) /\ collective_finished (right_states right_end) /\ block_state_equiv (left_states left_end) (right_states right_end).
Proof. exact (admitted_fair_stuttering_observations _ certificate). Qed.
Example unsafe_storage_cannot_have_this_source_certificate : forall certificate:operational_source_certificate CollectiveRankRegression.unsafe,False.
Proof. intros c. apply CollectiveRankRegression.unknown_storage_fails_the_local_safety_condition.
  exact (source_local_safety _ c _ (ReachInitial _)). Qed.
Example divergent_barriers_cannot_have_this_source_certificate : forall certificate:operational_source_certificate CollectiveRankRegression.divergent,False.
Proof. intros c. apply CollectiveRankRegression.different_dynamic_tokens_fail_the_uniform_condition.
  exact (source_uniform _ c _ (ReachInitial _)). Qed.
