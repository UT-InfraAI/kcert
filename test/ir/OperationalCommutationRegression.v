(** * Actual scheduler swaps preserve shared communication and reject byte conflicts *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Ordering
  MemoryEquivalence AddressBinding ReferenceVisibility Progress OperationalMemory OperationalReplay OperationalCommutation.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier.
From Kcert.Test.ir Require Import BarrierRegression TraceRegression EventCommutationRegression CollectiveRankRegression.
Import ListNotations BarrierRegression TraceRegression.
Open Scope Z_scope.
Open Scope string_scope.
Open Scope list_scope.
Lemma returned_pair_equal : forall (A B : Type) (a b : A) (x y : B),
  Returned (a,x)=Returned (b,y) -> a=b /\ x=y.
Proof. intros A B a b x y H. inversion H;subst;auto. Qed.
Definition initial := match initialize_barriers settings a100_barrier_capabilities communicate participants memory with
  | Returned state=>state | _=>CollectiveRankRegression.before end.
Definition queries := [AdvanceThread 0;AdvanceThread 1].
Definition ready := match run_trace queries initial with Returned (state,_)=>state | _=>initial end.
Definition first_store := match traced_action (AdvanceThread 0) ready with Returned (state,_)=>state | _=>ready end.
Definition both_stores := match traced_action (AdvanceThread 1) first_store with Returned (state,_)=>state | _=>first_store end.
Definition write0 := EventCommutationRegression.write0.
Definition write1 := EventCommutationRegression.write1.
Lemma checked_queries : run_trace queries initial=Returned (ready,[]).
Proof. vm_compute. reflexivity. Qed.
Lemma checked_first_store : traced_action (AdvanceThread 0) ready=Returned (first_store,[MemoryEvent write0]).
Proof. vm_compute. reflexivity. Qed.
Lemma checked_second_store : traced_action (AdvanceThread 1) first_store=Returned (both_stores,[MemoryEvent write1]).
Proof. vm_compute. reflexivity. Qed.
Lemma stores_nonconflicting : ~byte_conflict write0 write1.
Proof. intros H. apply byte_conflictb_spec in H. vm_compute in H. discriminate. Qed.
Example actual_store_actions_have_a_scheduler_diamond : exists swapped final,
  traced_action (AdvanceThread 1) ready=Returned (swapped,[MemoryEvent write1]) /\
  traced_action (AdvanceThread 0) swapped=Returned (final,[MemoryEvent write0]) /\ collective_state_equiv both_stores final.
Proof. eapply traced_advance_memory_diamond;[discriminate|exact checked_first_store|exact checked_second_store|].
  intros a b [Ea|[]] [Eb|[]]. inversion Ea;inversion Eb;subst. exact stores_nonconflicting. Qed.
Definition suffix := [AdvanceThread 0;AdvanceThread 1;ReleaseBlock 0]++pairs 4.
Definition original_schedule := queries++AdvanceThread 0::AdvanceThread 1::suffix.
Definition swapped_schedule := queries++AdvanceThread 1::AdvanceThread 0::suffix.
Definition completed := match run_trace original_schedule initial with Returned (state,_)=>state | _=>initial end.
Definition events := match run_trace original_schedule initial with Returned (_,events)=>events | _=>[] end.
Lemma checked_communication : run_trace original_schedule initial=Returned (completed,events).
Proof. vm_compute. reflexivity. Qed.
Lemma contextual_stores_nonconflicting : forall s middle next a b,
  run_trace queries initial=Returned (s,a) -> traced_action (AdvanceThread 0) s=Returned (middle,b) ->
  forall c,traced_action (AdvanceThread 1) middle=Returned (next,c) ->
  forall x y,In (MemoryEvent x) b -> In (MemoryEvent y) c -> ~byte_conflict x y.
Proof.
  intros s middle next a b Ep Ef c Es x y Hx Hy.
  rewrite checked_queries in Ep. destruct (returned_pair_equal _ _ _ _ _ _ Ep) as [Estate Eevents];subst s a.
  rewrite checked_first_store in Ef. destruct (returned_pair_equal _ _ _ _ _ _ Ef) as [Estate Eevents];subst middle b.
  rewrite checked_second_store in Es. destruct (returned_pair_equal _ _ _ _ _ _ Es) as [_ Eevents];subst c. destruct Hx as [Hx|[]],Hy as [Hy|[]]. inversion Hx;inversion Hy;subst. exact stores_nonconflicting.
Qed.
Example a_contextual_swap_keeps_the_later_barrier_and_loads_executable : exists after first_events second_events prefix_events suffix_events,
  events=prefix_events++first_events++second_events++suffix_events /\
  run_trace swapped_schedule initial=Returned (after,prefix_events++second_events++first_events++suffix_events) /\ collective_state_equiv completed after.
Proof. eapply (contextual_advance_swap queries suffix 0 1 initial completed events);
  [exact checked_communication|discriminate|exact contextual_stores_nonconflicting]. Qed.
Example the_original_communication_keeps_its_known_outputs :
  bind_execution (eval_memref_load Index64 cfg (owner 0) (collective_memory completed) (view 9 GlobalDomain) [Bits Index 0]) (fun a=>
    bind_execution (eval_memref_load Index64 cfg (owner 1) (collective_memory completed) (view 9 GlobalDomain) [Bits Index 1]) (fun b=>Returned [a;b]))=
      Returned [Bits (Integer W32) 43;Bits (Integer W32) 42].
Proof. vm_compute. reflexivity. Qed.
Example equivalent_swap_results_keep_each_typed_output : forall final,
  collective_state_equiv completed final ->
  eval_memref_load Index64 cfg (owner 0) (collective_memory final) (view 9 GlobalDomain) [Bits Index 0]=Returned (Bits (Integer W32) 43) /\
  eval_memref_load Index64 cfg (owner 1) (collective_memory final) (view 9 GlobalDomain) [Bits Index 1]=Returned (Bits (Integer W32) 42).
Proof. intros final [_ [_ [_ [He _]]]]. split;
  rewrite <- (eval_memref_load_equiv _ _ _ _ _ _ _ He);vm_compute;reflexivity. Qed.
Example swapped_complete_traces_keep_all_thread_returns : forall final,
  collective_state_equiv completed final -> collective_finished final.
Proof. intros final He. apply (proj1 (collective_finished_equiv completed final He)). apply collective_finishedb_spec. vm_compute. reflexivity. Qed.
Example swapped_complete_traces_keep_the_publication_record : forall final,
  collective_state_equiv completed final -> collective_publications final=collective_publications completed.
Proof. intros final [_ [_ [_ [_ Ep]]]]. symmetry. exact Ep. Qed.
Example swapping_two_barrier_arrivals_keeps_the_same_waiting_pool : exists swapped final,
  traced_action (AdvanceThread 1) CollectiveRankRegression.before=Returned (swapped,[]) /\
  traced_action (AdvanceThread 0) swapped=Returned (final,[]) /\ collective_state_equiv CollectiveRankRegression.both_wait final.
Proof. eapply (traced_advance_memory_diamond 0 1 CollectiveRankRegression.before CollectiveRankRegression.left_wait CollectiveRankRegression.both_wait [] []);
  [discriminate|vm_compute;reflexivity|vm_compute;reflexivity|intros a b H;contradiction]. Qed.
Example one_action_index_cannot_represent_two_independent_threads : ~((0%nat)<>0%nat).
Proof. intros H. apply H. reflexivity. Qed.
Definition initialized := EventCommutationRegression.after_both.
Definition store_thread := start_collective {|thread_context:=context 0;thread_state:=initial_thread_control
  (RegionDo (StoreInstruction 6 3 [0]%nat) (RegionEnd ReturnExit [])) (env 42)|}.
Definition read_thread := start_collective {|thread_context:=context 1;thread_state:=initial_thread_control
  (RegionDo (LoadInstruction 10 6 [2]%nat) (RegionEnd ReturnExit [])) (env 43)|}.
Definition read_write : barrier_state := {|collective_settings:=settings;collective_capabilities:=a100_barrier_capabilities;
  collective_threads:=[store_thread;read_thread];collective_memory:=initialized;collective_publications:=[]|}.
Definition rw_middle := match traced_action (AdvanceThread 0) read_write with Returned (state,_)=>state | _=>read_write end.
Definition rw_final := match traced_action (AdvanceThread 1) rw_middle with Returned (state,_)=>state | _=>rw_middle end.
Lemma checked_rw_first : traced_action (AdvanceThread 0) read_write=Returned (rw_middle,[MemoryEvent write0]).
Proof. vm_compute. reflexivity. Qed.
Lemma checked_rw_second : traced_action (AdvanceThread 1) rw_middle=Returned (rw_final,[MemoryEvent EventCommutationRegression.read1]).
Proof. vm_compute. reflexivity. Qed.
Example a_read_of_other_bytes_moves_before_a_store : exists swapped final,
  traced_action (AdvanceThread 1) read_write=Returned (swapped,[MemoryEvent EventCommutationRegression.read1]) /\
  traced_action (AdvanceThread 0) swapped=Returned (final,[MemoryEvent write0]) /\ collective_state_equiv rw_final final.
Proof. eapply traced_advance_memory_diamond;[discriminate|exact checked_rw_first|exact checked_rw_second|].
  intros a b [Ea|[]] [Eb|[]]. inversion Ea;inversion Eb;subst. intros H. apply byte_conflictb_spec in H. vm_compute in H. discriminate. Qed.
Example the_replayed_load_binds_the_recorded_value : forall final,
  collective_state_equiv rw_final final ->
  match nth_error (collective_threads final) 1 with Some thread=>
    match thread_state (collective_thread thread) with ThreadRunning _ _ _ environment _=>environment 10%nat=Some (ScalarBinding (Bits (Integer W32) 43)) | _=>False end
  | _=>False end.
Proof. intros final [_ [_ [Et _]]]. rewrite <- Et. vm_compute. reflexivity. Qed.
Example an_overlapping_write_and_read_cannot_satisfy_the_swap_premise : ~observations_nonconflicting (Some write0) (Some EventCommutationRegression.read0).
Proof. intros H. apply H. apply byte_conflictb_spec. vm_compute. reflexivity. Qed.
Definition conflict_body := RegionDo (StoreInstruction 6 3 [0]%nat) (RegionEnd ReturnExit []).
Definition conflict_initial := match initialize_barriers settings a100_barrier_capabilities conflict_body participants memory with Returned state=>state | _=>initial end.
Definition conflict_01 := match run_trace [AdvanceThread 0;AdvanceThread 1] conflict_initial with Returned (state,_)=>state | _=>conflict_initial end.
Definition conflict_10 := match run_trace [AdvanceThread 1;AdvanceThread 0] conflict_initial with Returned (state,_)=>state | _=>conflict_initial end.
Example conflicting_actual_stores_change_the_final_bytes_when_swapped : ~byte_memory_equiv (collective_memory conflict_01) (collective_memory conflict_10).
Proof. intros H. specialize (H 8%nat). cbn in H. destruct H as [_ Hcells]. specialize (Hcells 0). vm_compute in Hcells. discriminate. Qed.
Example replay_requires_the_original_read_bytes : ~read_observation_holds Index64 cfg memory (Some EventCommutationRegression.read1).
Proof. intros H. specialize (H eq_refl). destruct H as [_ [a [Ha [Hb Hv]]]]. vm_compute in Ha. inversion Ha;subst a. vm_compute in Hb. discriminate. Qed.
Example metadata_steps_need_no_read_observation_premise : read_observation_holds Index64 cfg memory None.
Proof. exact I. Qed.
Example observations_with_no_memory_event_cannot_conflict : observations_nonconflicting None (Some write0) /\ observations_nonconflicting (Some write1) None.
Proof. split;exact I. Qed.
Definition reader0 := start_collective {|thread_context:=context 0;thread_state:=initial_thread_control
  (RegionDo (LoadInstruction 10 6 [0]%nat) (RegionEnd ReturnExit [])) (env 42)|}.
Definition reader1 := start_collective {|thread_context:=context 1;thread_state:=initial_thread_control
  (RegionDo (LoadInstruction 10 6 [0]%nat) (RegionEnd ReturnExit [])) (env 43)|}.
Definition read_read := with_collective read_write [reader0;reader1] initialized [].
Definition read0_owner1 := access_event (owner 1) ReadAccess 8 (object (WorkgroupDomain 0)) 0 Store32 (Bits (Integer W32) 42) [42;0;0;0].
Definition rr_middle := match traced_action (AdvanceThread 0) read_read with Returned (state,_)=>state | _=>read_read end.
Definition rr_final := match traced_action (AdvanceThread 1) rr_middle with Returned (state,_)=>state | _=>rr_middle end.
Lemma checked_rr_first : traced_action (AdvanceThread 0) read_read=Returned (rr_middle,[MemoryEvent EventCommutationRegression.read0]).
Proof. vm_compute. reflexivity. Qed.
Lemma checked_rr_second : traced_action (AdvanceThread 1) rr_middle=Returned (rr_final,[MemoryEvent read0_owner1]).
Proof. vm_compute. reflexivity. Qed.
Example overlapping_actual_reads_can_swap : exists swapped final,
  traced_action (AdvanceThread 1) read_read=Returned (swapped,[MemoryEvent read0_owner1]) /\
  traced_action (AdvanceThread 0) swapped=Returned (final,[MemoryEvent EventCommutationRegression.read0]) /\ collective_state_equiv rr_final final.
Proof. eapply traced_advance_memory_diamond;[discriminate|exact checked_rr_first|exact checked_rr_second|].
  intros a b [Ea|[]] [Eb|[]]. inversion Ea;inversion Eb;subst. intros H. apply byte_conflictb_spec in H. vm_compute in H. discriminate. Qed.
Example both_replayed_read_controls_keep_the_same_scalar : forall final,
  collective_state_equiv rr_final final -> forall index,(index<2)%nat ->
  match nth_error (collective_threads final) index with Some thread=>
    match thread_state (collective_thread thread) with ThreadRunning _ _ _ environment _=>environment 10%nat=Some (ScalarBinding (Bits (Integer W32) 42)) | _=>False end
  | _=>False end.
Proof. intros final [_ [_ [Et _]]] [|[|index]] Hbound;rewrite <- Et;try (vm_compute;reflexivity);lia. Qed.
