(** * Independent block releases preserve each block's publications and suffixes *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace Progress CollectiveRank
  MemoryEquivalence OperationalMemory OperationalCommutation BlockCommutation.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier.
From Kcert.Test.ir Require Import BarrierRegression OperationalCommutationRegression.
Import ListNotations.
Open Scope Z_scope.
Definition shape := {|launch_grid:=BarrierRegression.xyz 2 1 1;launch_block:=BarrierRegression.xyz 2 1 1|}.
Definition context block tid := {|context_launch:=shape;context_block_coordinates:=BarrierRegression.xyz block 0 0;
  context_thread_coordinates:=BarrierRegression.xyz tid 0 0|}.
Definition settings := {|settings_limits:=a100_launch_limits;settings_shape:=shape;settings_memory:=BarrierRegression.cfg|}.
Definition participant block tid := {|participant_context:=context block tid;participant_environment:=BarrierRegression.env (42+2*block+tid)|}.
Definition participants := [participant 0 0;participant 0 1;participant 1 0;participant 1 1].
Definition initial := match initialize_barriers settings a100_barrier_capabilities BarrierRegression.program participants BarrierRegression.memory with
  Returned state=>state | _=>OperationalCommutationRegression.initial end.
Definition arrivals := [AdvanceThread 0;AdvanceThread 1;AdvanceThread 2;AdvanceThread 3].
Definition waiting := match run_trace arrivals initial with Returned (state,_)=>state | _=>initial end.
Definition pub block := {|publication_block:=block;publication_occurrence:=CollectiveRankRegression.token;
  publication_participants:=[{|context_block:=block;context_thread:=0|};{|context_block:=block;context_thread:=1|}]|}.
Definition left := match traced_action (ReleaseBlock 0) waiting with Returned (state,_)=>state | _=>waiting end.
Definition original := match traced_action (ReleaseBlock 2) left with Returned (state,_)=>state | _=>left end.
Definition right := match traced_action (ReleaseBlock 2) waiting with Returned (state,_)=>state | _=>waiting end.
Definition reversed := match traced_action (ReleaseBlock 0) right with Returned (state,_)=>state | _=>right end.
Definition returns := arrivals.
Definition completed := match run_trace returns original with Returned (state,_)=>state | _=>original end.
Lemma checked_arrivals : run_trace arrivals initial=Returned (waiting,[]).
Proof. vm_compute. reflexivity. Qed.
Lemma checked_first_release : traced_action (ReleaseBlock 0) waiting=Returned (left,[PublicationEvent (pub 0)]).
Proof. vm_compute. reflexivity. Qed.
Lemma checked_second_release : traced_action (ReleaseBlock 2) left=Returned (original,[PublicationEvent (pub 1)]).
Proof. vm_compute. reflexivity. Qed.
Example all_four_participants_have_an_admitted_launch : collective_valid initial.
Proof. eapply (initialize_barriers_valid settings a100_barrier_capabilities BarrierRegression.program participants BarrierRegression.memory initial). vm_compute. reflexivity. Qed.
Example all_four_threads_arrive_without_memory_events : run_trace arrivals initial=Returned (waiting,[]).
Proof. exact checked_arrivals. Qed.
Example independent_releases_have_an_actual_diamond : exists swapped final,
  traced_action (ReleaseBlock 2) waiting=Returned (swapped,[PublicationEvent (pub 1)]) /\
  traced_action (ReleaseBlock 0) swapped=Returned (final,[PublicationEvent (pub 0)]) /\ block_state_equiv original final.
Proof.
  eapply (traced_release_block_diamond 0 2 waiting left original [PublicationEvent (pub 0)] [PublicationEvent (pub 1)]
    (hd (CollectiveRankRegression.waiting_thread 0) (collective_threads waiting))
    (hd (CollectiveRankRegression.waiting_thread 0) (skipn 2 (collective_threads waiting))));
    [vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;discriminate|exact checked_first_release|exact checked_second_release].
Qed.
Example both_orders_resume_the_same_thread_controls : collective_threads original=collective_threads reversed.
Proof. vm_compute. reflexivity. Qed.
Example both_orders_keep_the_same_memory : collective_memory original=collective_memory reversed.
Proof. reflexivity. Qed.
Example global_publication_lists_record_different_orders :
  map publication_block (collective_publications original)=[1%N;0%N] /\ map publication_block (collective_publications reversed)=[0%N;1%N].
Proof. vm_compute. auto. Qed.
Example both_orders_have_equivalent_block_observations : block_state_equiv original reversed.
Proof.
  unfold block_state_equiv. split;[reflexivity|]. split;[reflexivity|]. split;[vm_compute;reflexivity|].
  split;[apply byte_memory_equiv_refl|]. change (forall block,block_publications block [pub 1;pub 0]=block_publications block [pub 0;pub 1]).
  apply (distinct_publications_commute 1%N 0%N);reflexivity || discriminate.
Qed.
Example exact_global_publication_equality_would_reject_this_legal_swap : ~collective_state_equiv original reversed.
Proof. intros [_ [_ [_ [_ E]]]]. vm_compute in E. discriminate. Qed.
Lemma distinct_release_blocks : forall state events,run_trace arrivals initial=Returned (state,events) -> exists a b,
  nth_error (collective_threads state) 0=Some a /\ nth_error (collective_threads state) 2=Some b /\ block_of_thread a<>block_of_thread b.
Proof.
  intros state events E. rewrite checked_arrivals in E.
  destruct (OperationalCommutationRegression.returned_pair_equal _ _ _ _ _ _ E) as [Es Ee];subst state events.
  eexists _,_. split;[reflexivity|]. split;[reflexivity|]. vm_compute. discriminate.
Qed.
Example a_contextual_release_swap_keeps_the_return_suffix : exists after a b prefix suffix,
  [PublicationEvent (pub 0);PublicationEvent (pub 1)]=prefix++a++b++suffix /\
  run_trace (arrivals++ReleaseBlock 2::ReleaseBlock 0::returns) initial=Returned (after,prefix++b++a++suffix) /\
  block_state_equiv completed after /\ forall block,
  block_events block [PublicationEvent (pub 0);PublicationEvent (pub 1)]=block_events block (prefix++b++a++suffix).
Proof. eapply (contextual_release_swap arrivals returns 0 2 initial completed);
  [vm_compute;reflexivity|exact distinct_release_blocks]. Qed.
Example suffix_transport_keeps_exact_events : exists final,
  run_trace returns reversed=Returned (final,[]) /\ block_state_equiv completed final.
Proof. eapply (run_trace_block_equiv returns original completed [] reversed);
  [vm_compute;reflexivity|exact both_orders_have_equivalent_block_observations]. Qed.
Example equivalent_complete_states_keep_all_returns : forall final,block_state_equiv completed final -> collective_finished final.
Proof. intros final H. apply (proj1 (block_finished_equiv completed final H)). apply collective_finishedb_spec. vm_compute. reflexivity. Qed.
Example equivalent_states_keep_the_structural_rank : collective_variant original=collective_variant reversed.
Proof. apply block_variant_equiv. exact both_orders_have_equivalent_block_observations. Qed.
Example each_block_keeps_its_trace_projection : forall block,
  block_events block [PublicationEvent (pub 0);PublicationEvent (pub 1)]=block_events block [PublicationEvent (pub 1);PublicationEvent (pub 0)].
Proof. apply (distinct_block_events_commute 0%N 1%N (PublicationEvent (pub 0)) (PublicationEvent (pub 1)) [] []);
  reflexivity || discriminate. Qed.
Example a_partial_other_block_does_not_prevent_ready_block_release :
  bind_execution (run_trace [AdvanceThread 0;AdvanceThread 2;AdvanceThread 3;ReleaseBlock 2] initial)
    (fun '(_,events)=>Returned events)=Returned [PublicationEvent (pub 1)].
Proof. vm_compute. reflexivity. Qed.
Example a_block_with_a_missing_arrival_cannot_release :
  run_trace [AdvanceThread 0;AdvanceThread 2;AdvanceThread 3;ReleaseBlock 0] initial=Blocked "barrier participants not ready"%string.
Proof. vm_compute. reflexivity. Qed.
Example different_indices_in_the_same_block_are_not_independent_releases :
  forall a b,nth_error (collective_threads waiting) 0=Some a -> nth_error (collective_threads waiting) 1=Some b ->
  block_of_thread a=block_of_thread b.
Proof. intros a b Ea Eb. cbn in Ea,Eb. inversion Ea;inversion Eb;subst a b. reflexivity. Qed.
Example a_released_block_cannot_publish_the_same_arrival_twice :
  traced_action (ReleaseBlock 1) left=Unsupported "release participant not waiting"%string.
Proof. vm_compute. reflexivity. Qed.
Definition twice := BarrierRegression.barrier 7 (BarrierRegression.barrier 8 (RegionEnd ReturnExit [])).
Definition two_rounds := arrivals++[ReleaseBlock 0;ReleaseBlock 2]++arrivals++[ReleaseBlock 2;ReleaseBlock 0]++returns.
Example each_block_keeps_two_distinct_dynamic_occurrences :
  bind_execution (initialize_barriers settings a100_barrier_capabilities twice participants BarrierRegression.memory)
    (fun state=>bind_execution (run_trace two_rounds state) (fun '(final,_)=>Returned
      (map (fun p=>(occurrence_site (publication_occurrence p),occurrence_generation (publication_occurrence p)))
        (block_publications 0 (collective_publications final)))))=Returned [(8%N,1%N);(7%N,0%N)].
Proof. vm_compute. reflexivity. Qed.
