(** * Independent block releases and per-block publication observations *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Ordering Progress CollectiveRank
  MemoryEquivalence OperationalMemory OperationalReplay OperationalCommutation.
Import ListNotations.
Lemma release_thread_block : forall block thread,block_of_thread (release_thread block thread)=block_of_thread thread.
Proof. intros. unfold block_of_thread. rewrite release_thread_context. reflexivity. Qed.
Lemma release_thread_commute : forall a b thread,
  a<>b -> release_thread a (release_thread b thread)=release_thread b (release_thread a thread).
Proof.
  intros a b thread Hneq. destruct (N.eq_dec (block_of_thread thread) a) as [Ea|Ea].
  - rewrite (release_thread_other_block b thread) by congruence.
    rewrite (release_thread_other_block b (release_thread a thread)) by (rewrite release_thread_block;congruence). reflexivity.
  - rewrite (release_thread_other_block a thread) by exact Ea.
    rewrite (release_thread_other_block a (release_thread b thread)) by (rewrite release_thread_block;exact Ea). reflexivity.
Qed.
Lemma release_pool_commute : forall a b threads,
  a<>b -> map (release_thread a) (map (release_thread b) threads)=map (release_thread b) (map (release_thread a) threads).
Proof. intros. rewrite !map_map. apply map_ext. intros. apply release_thread_commute. exact H. Qed.
Lemma release_pool_owners : forall block threads,
  collective_owners (map (release_thread block) threads)=collective_owners threads.
Proof.
  intros. unfold collective_owners,pool_owners. rewrite !map_map. apply map_ext. intros. rewrite release_thread_context. reflexivity.
Qed.
Lemma block_participants_release_other : forall a b threads,
  a<>b -> block_participants a (map (release_thread b) threads)=block_participants a threads.
Proof.
  intros a b threads Hneq. induction threads as [|thread rest IH];[reflexivity|].
  unfold block_participants in *;cbn -[release_thread block_of_thread]. rewrite release_thread_block.
  destruct (N.eqb (block_of_thread thread) a) eqn:E.
  - rewrite (release_thread_other_block b thread) by (apply N.eqb_eq in E;congruence). rewrite IH. reflexivity.
  - exact IH.
Qed.
Lemma release_pool_nth_other : forall threads a index thread,
  nth_error threads index=Some thread -> block_of_thread thread<>a -> nth_error (map (release_thread a) threads) index=Some thread.
Proof. intros. rewrite nth_error_map,H. cbn. rewrite release_thread_other_block by exact H0. reflexivity. Qed.
Definition block_publications block publications := filter (fun publication=>N.eqb (publication_block publication) block) publications.
Lemma distinct_publications_commute : forall a b first second rest,
  publication_block first=a -> publication_block second=b -> a<>b -> forall block,
  block_publications block (first::second::rest)=block_publications block (second::first::rest).
Proof.
  intros a b first second rest Efirst Esecond Hneq block. unfold block_publications;cbn. rewrite Efirst,Esecond.
  destruct (N.eqb a block) eqn:Ea;destruct (N.eqb b block) eqn:Eb;try reflexivity.
  apply N.eqb_eq in Ea,Eb. congruence.
Qed.
Definition release_publication thread wait threads :=
  {|publication_block:=block_of_thread thread;publication_occurrence:=wait_occurrence wait;
    publication_participants:=collective_owners (block_participants (block_of_thread thread) threads)|}.
Definition released_state state block publication := with_collective state
  (map (release_thread block) (collective_threads state)) (collective_memory state)
  (publication::collective_publications state).
Lemma release_block_origin : forall index state next,
  release_block index state=Returned next -> exists thread wait,
  nth_error (collective_threads state) index=Some thread /\ collective_wait thread=Some wait /\
  (barrier_capabilities_check (collective_capabilities state) &&
    block_completeb (settings_shape (collective_settings state)) (block_of_thread thread) (collective_owners (collective_threads state)))=true /\
  forallb (waiting_matches (wait_occurrence wait)) (block_participants (block_of_thread thread) (collective_threads state))=true /\
  next=released_state state (block_of_thread thread) (release_publication thread wait (collective_threads state)).
Proof.
  intros index state next H. unfold release_block in H.
  destruct (nth_error _ _) as [thread|] eqn:E;[|discriminate].
  destruct (collective_wait thread) as [wait|] eqn:Ew;[|discriminate].
  destruct (_ && _) eqn:Eg;[|discriminate]. destruct (forallb _ _) eqn:Er;[|discriminate].
  inversion H;subst next. exists thread,wait. repeat split;assumption || reflexivity.
Qed.
Lemma release_block_after_other : forall index state other memory publications thread wait,
  nth_error (collective_threads state) index=Some thread -> collective_wait thread=Some wait -> block_of_thread thread<>other ->
  (barrier_capabilities_check (collective_capabilities state) &&
    block_completeb (settings_shape (collective_settings state)) (block_of_thread thread) (collective_owners (collective_threads state)))=true ->
  forallb (waiting_matches (wait_occurrence wait)) (block_participants (block_of_thread thread) (collective_threads state))=true ->
  release_block index (with_collective state (map (release_thread other) (collective_threads state)) memory publications)=
    Returned (with_collective state (map (release_thread (block_of_thread thread)) (map (release_thread other) (collective_threads state)))
      memory (release_publication thread wait (collective_threads state)::publications)).
Proof.
  intros index state other memory publications thread wait E Ew Hneq Eg Er. unfold release_block;cbn -[barrier_capabilities_check block_completeb collective_owners block_participants release_thread block_of_thread].
  rewrite (release_pool_nth_other _ _ _ _ E Hneq),Ew. rewrite release_pool_owners,Eg.
  rewrite block_participants_release_other by exact Hneq. rewrite Er. reflexivity.
Qed.
Definition block_state_equiv state other : Prop := collective_settings state=collective_settings other /\
  collective_capabilities state=collective_capabilities other /\ collective_threads state=collective_threads other /\
  byte_memory_equiv (collective_memory state) (collective_memory other) /\
  forall block,block_publications block (collective_publications state)=block_publications block (collective_publications other).
Theorem block_state_equiv_refl : forall state,block_state_equiv state state.
Proof. intros. repeat split;try reflexivity. apply byte_memory_equiv_refl. Qed.
Theorem block_state_equiv_sym : forall state other,block_state_equiv state other -> block_state_equiv other state.
Proof. intros state other [Es [Ec [Et [Em Ep]]]]. repeat split;try congruence.
  - apply byte_memory_equiv_sym. exact Em.
Qed.
Theorem block_state_equiv_trans : forall state other final,
  block_state_equiv state other -> block_state_equiv other final -> block_state_equiv state final.
Proof. intros state other final [Es [Ec [Et [Em Ep]]]] [Fs [Fc [Ft [Fm Fp]]]]. repeat split;try congruence.
  - eapply byte_memory_equiv_trans;eassumption.
Qed.
Lemma block_publications_cons : forall first rest other,
  (forall block,block_publications block rest=block_publications block other) ->
  forall block,block_publications block (first::rest)=block_publications block (first::other).
Proof. intros first rest other H block. unfold block_publications in H|-*;cbn. destruct (N.eqb _ _);rewrite (H block);reflexivity. Qed.
Theorem traced_action_block_equiv : forall action state other next events,
  block_state_equiv state other -> traced_action action state=Returned (next,events) ->
  exists final,traced_action action other=Returned (final,events) /\ block_state_equiv next final.
Proof.
  intros [index|index] [settings capabilities threads memory publications] [other_settings other_capabilities other_threads other_memory other_publications]
    next events [Es [Ec [Et [Em Ep]]]] H;cbn in Es,Ec,Et,Em,Ep;subst other_settings other_capabilities other_threads.
  - unfold traced_action in H|-*. cbn [collective_action] in H|-*. unfold advance_collective in H|-*.
    cbn -[step_collective_thread] in H|-*. destruct (nth_error threads index) as [thread|] eqn:E;[|discriminate].
    destruct (step_collective_thread settings capabilities thread memory) as [[after written]|r| |r|r] eqn:Eold;cbn -[action_events] in H;try discriminate.
    destruct (step_collective_thread_equiv _ _ _ _ _ _ _ Em Eold) as [final [Enew Hfinal]]. rewrite Enew;cbn -[action_events].
    cbn [action_events] in H|-*. cbn -[thread_access] in H|-*. try rewrite E in H|-*.
    rewrite <- (thread_access_equiv _ _ _ _ _ _ Em).
    destruct (thread_access _ _ _ _ memory) as [observation|r| |r|r];cbn in H|-*;try discriminate.
    inversion H;subst next events. eexists. split;[reflexivity|]. unfold block_state_equiv;cbn. repeat split;reflexivity || assumption.
  - unfold traced_action in H|-*. cbn [collective_action] in H|-*. unfold release_block in H|-*;cbn in H|-*.
    destruct (nth_error threads index) as [thread|];[|discriminate]. destruct (collective_wait thread) as [wait|];[|discriminate].
    destruct (_ && _);[|discriminate]. destruct (forallb _ _);[|discriminate].
    cbn [action_events] in H|-*. inversion H;subst next events. eexists. split;[reflexivity|]. unfold block_state_equiv;cbn -[block_publications].
    split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact Em|]. apply block_publications_cons. exact Ep.
Qed.
Theorem run_trace_block_equiv : forall schedule state next events other,
  run_trace schedule state=Returned (next,events) -> block_state_equiv state other ->
  exists final,run_trace schedule other=Returned (final,events) /\ block_state_equiv next final.
Proof.
  intros schedule. induction schedule as [|action rest IH];intros state next events other H He;cbn in H|-*.
  - inversion H;subst. exists other. auto.
  - destruct (traced_action action state) as [[middle first]|r| |r|r] eqn:E;cbn in H;try discriminate.
    destruct (traced_action_block_equiv _ _ _ _ _ He E) as [other_middle [Eother Hother]]. rewrite Eother;cbn.
    destruct (run_trace rest middle) as [[final later]|r| |r|r] eqn:Er;cbn in H;try discriminate.
    inversion H;subst next events. destruct (IH _ _ _ _ Er Hother) as [other_final [Efinal Hfinal]]. rewrite Efinal.
    exists other_final. auto.
Qed.
Lemma traced_release_origin : forall index state next events,
  traced_action (ReleaseBlock index) state=Returned (next,events) -> exists thread wait,
  nth_error (collective_threads state) index=Some thread /\ collective_wait thread=Some wait /\
  (barrier_capabilities_check (collective_capabilities state) &&
    block_completeb (settings_shape (collective_settings state)) (block_of_thread thread) (collective_owners (collective_threads state)))=true /\
  forallb (waiting_matches (wait_occurrence wait)) (block_participants (block_of_thread thread) (collective_threads state))=true /\
  next=released_state state (block_of_thread thread) (release_publication thread wait (collective_threads state)) /\
  events=[PublicationEvent (release_publication thread wait (collective_threads state))].
Proof.
  intros index state next events H. unfold traced_action in H;cbn [collective_action] in H.
  destruct (release_block index state) as [after|r| |r|r] eqn:E;cbn -[action_events] in H;try discriminate.
  destruct (release_block_origin _ _ _ E) as [thread [wait [Et [Ew [Eg [Er En]]]]]]. subst after.
  cbn [action_events] in H. inversion H;subst next events. exists thread,wait. repeat split;assumption || reflexivity.
Qed.
Lemma traced_release_construct : forall index state block publication,
  release_block index state=Returned (released_state state block publication) ->
  traced_action (ReleaseBlock index) state=Returned (released_state state block publication,[PublicationEvent publication]).
Proof. intros. unfold traced_action;cbn [collective_action]. rewrite H. reflexivity. Qed.
Theorem traced_release_block_diamond : forall first second state middle next first_events second_events first_thread second_thread,
  nth_error (collective_threads state) first=Some first_thread -> nth_error (collective_threads state) second=Some second_thread ->
  block_of_thread first_thread<>block_of_thread second_thread ->
  traced_action (ReleaseBlock first) state=Returned (middle,first_events) ->
  traced_action (ReleaseBlock second) middle=Returned (next,second_events) ->
  exists swapped final,traced_action (ReleaseBlock second) state=Returned (swapped,second_events) /\
    traced_action (ReleaseBlock first) swapped=Returned (final,first_events) /\ block_state_equiv next final.
Proof.
  intros first second state middle next first_events second_events first_thread second_thread Et1 Et2 Hneq Ef Es.
  destruct (traced_release_origin _ _ _ _ Ef) as [t [w1 [Et [Ew1 [Eg1 [Er1 [En1 Ee1]]]]]]].
  rewrite Et1 in Et. inversion Et;subst t. clear Et. subst middle first_events.
  destruct (traced_release_origin _ _ _ _ Es) as [t [w2 [Et [Ew2 [Eg2 [Er2 [En2 Ee2]]]]]]].
  cbn -[release_thread block_of_thread block_participants collective_owners block_completeb barrier_capabilities_check] in Et,Eg2,Er2,En2,Ee2.
  rewrite (release_pool_nth_other _ _ _ _ Et2 (not_eq_sym Hneq)) in Et. inversion Et;subst t.
  rewrite release_pool_owners in Eg2. unfold release_publication in En2,Ee2. rewrite block_participants_release_other in Er2,En2,Ee2 by (exact (not_eq_sym Hneq)).
  subst next second_events.
  set (p1:=release_publication first_thread w1 (collective_threads state)).
  set (p2:=release_publication second_thread w2 (collective_threads state)).
  set (swapped:=released_state state (block_of_thread second_thread) p2).
  set (final:=released_state swapped (block_of_thread first_thread) p1).
  exists swapped,final. split.
  - apply traced_release_construct. unfold swapped,p2,released_state,release_publication,release_block.
    rewrite Et2,Ew2,Eg2,Er2. reflexivity.
  - split.
    + apply traced_release_construct. unfold final,swapped,released_state.
      exact (release_block_after_other first state (block_of_thread second_thread) (collective_memory state)
        (p2::collective_publications state) first_thread w1 Et1 Ew1 Hneq Eg1 Er1).
    + unfold block_state_equiv,final,swapped,released_state;cbn -[release_thread block_of_thread release_publication block_publications].
      split;[reflexivity|]. split;[reflexivity|]. split.
      * apply release_pool_commute. exact (not_eq_sym Hneq).
      * split;[apply byte_memory_equiv_refl|]. intros block.
        apply (distinct_publications_commute (block_of_thread second_thread) (block_of_thread first_thread));
          reflexivity || exact (not_eq_sym Hneq).
Qed.
Definition event_block event := match event with MemoryEvent access=>context_block (event_owner access)
  | PublicationEvent publication=>publication_block publication end.
Definition block_events block events := filter (fun event=>N.eqb (event_block event) block) events.
Lemma distinct_block_events_commute : forall a b first second prefix suffix,
  event_block first=a -> event_block second=b -> a<>b -> forall block,
  block_events block (prefix++first::second::suffix)=block_events block (prefix++second::first::suffix).
Proof.
  intros a b first second prefix suffix Ef Es Hneq block. unfold block_events. rewrite !filter_app. cbn. rewrite Ef,Es.
  destruct (N.eqb a block) eqn:Ea;destruct (N.eqb b block) eqn:Eb;try reflexivity.
  apply N.eqb_eq in Ea,Eb. congruence.
Qed.
Lemma traced_release_selected_other : forall first second state next events left right,
  traced_action (ReleaseBlock first) state=Returned (next,events) ->
  nth_error (collective_threads state) first=Some left -> nth_error (collective_threads state) second=Some right ->
  block_of_thread left<>block_of_thread right -> nth_error (collective_threads next) second=Some right.
Proof.
  intros first second state next events left right H El Er Hneq.
  destruct (traced_release_origin _ _ _ _ H) as [thread [wait [Et [Ew [Eg [Em [En Ee]]]]]]].
  rewrite El in Et. inversion Et;subst thread. subst next.
  cbn -[release_thread block_of_thread]. apply release_pool_nth_other;[exact Er|exact (not_eq_sym Hneq)].
Qed.
Lemma traced_release_event_block : forall index state next events thread,
  traced_action (ReleaseBlock index) state=Returned (next,events) -> nth_error (collective_threads state) index=Some thread ->
  exists publication,events=[PublicationEvent publication] /\ publication_block publication=block_of_thread thread.
Proof.
  intros index state next events thread H Et.
  destruct (traced_release_origin _ _ _ _ H) as [selected [wait [E [Ew [Eg [Er [En Ee]]]]]]].
  rewrite Et in E. inversion E;subst selected. eexists. split;[exact Ee|reflexivity].
Qed.
Theorem contextual_release_swap : forall prefix suffix first second initial final events,
  run_trace (prefix++ReleaseBlock first::ReleaseBlock second::suffix) initial=Returned (final,events) ->
  (forall state recorded,run_trace prefix initial=Returned (state,recorded) -> exists left right,
    nth_error (collective_threads state) first=Some left /\ nth_error (collective_threads state) second=Some right /\
    block_of_thread left<>block_of_thread right) ->
  exists after first_events second_events prefix_events suffix_events,
    events=prefix_events++first_events++second_events++suffix_events /\
    run_trace (prefix++ReleaseBlock second::ReleaseBlock first::suffix) initial=
      Returned (after,prefix_events++second_events++first_events++suffix_events) /\ block_state_equiv final after /\
    forall block,block_events block events=block_events block (prefix_events++second_events++first_events++suffix_events).
Proof.
  intros prefix suffix first second initial final events Hrun Hblocks. rewrite run_trace_append in Hrun.
  destruct (run_trace prefix initial) as [[state prefix_events]|r| |r|r] eqn:Ep;cbn in Hrun;try discriminate.
  destruct (Hblocks state prefix_events eq_refl) as [left [right [El [Er Hneq]]]].
  cbn in Hrun. destruct (traced_action (ReleaseBlock first) state) as [[middle first_events]|r| |r|r] eqn:Ef;cbn in Hrun;try discriminate.
  destruct (traced_action (ReleaseBlock second) middle) as [[next second_events]|r| |r|r] eqn:Es;cbn in Hrun;try discriminate.
  destruct (run_trace suffix next) as [[done suffix_events]|r| |r|r] eqn:Et;cbn in Hrun;try discriminate. inversion Hrun;subst done events.
  destruct (traced_release_block_diamond _ _ _ _ _ _ _ _ _ El Er Hneq Ef Es) as [swapped [commuted [Esecond [Efirst He]]]].
  destruct (run_trace_block_equiv suffix next final suffix_events commuted Et He) as [after [Eafter Hafter]].
  exists after,first_events,second_events,prefix_events,suffix_events. split;[rewrite !app_assoc;reflexivity|]. split.
  - rewrite run_trace_append,Ep;cbn. rewrite Esecond;cbn. rewrite Efirst;cbn. rewrite Eafter;cbn. rewrite !app_assoc. reflexivity.
  - split;[exact Hafter|]. intros block.
    destruct (traced_release_event_block _ _ _ _ _ Ef El) as [p [Epe Epb]].
    pose proof (traced_release_selected_other _ _ _ _ _ _ _ Ef El Er Hneq) as Eright.
    destruct (traced_release_event_block _ _ _ _ _ Es Eright) as [q [Eqe Eqb]].
    rewrite Epe,Eqe. change (block_events block (prefix_events++PublicationEvent p::PublicationEvent q::suffix_events)=
      block_events block (prefix_events++PublicationEvent q::PublicationEvent p::suffix_events)).
    apply (distinct_block_events_commute (block_of_thread left) (block_of_thread right));assumption.
Qed.
Theorem block_finished_equiv : forall state other,block_state_equiv state other -> (collective_finished state<->collective_finished other).
Proof. intros state other [Es [Ec [Et _]]]. unfold collective_finished. rewrite Et. reflexivity. Qed.
Theorem block_enabled_equiv : forall state other,block_state_equiv state other -> (enabled_action state<->enabled_action other).
Proof.
  intros state other He. split;intros [action [next [events H]]].
  - destruct (traced_action_block_equiv _ _ _ _ _ He H) as [final [Efinal Hfinal]]. exists action,final,events. exact Efinal.
  - destruct (traced_action_block_equiv _ _ _ _ _ (block_state_equiv_sym state other He) H) as [final [Efinal Hfinal]]. exists action,final,events. exact Efinal.
Qed.
Theorem block_maximal_execution_equiv : forall initial other schedule next events,
  block_state_equiv initial other -> maximal_finite_execution initial schedule next events ->
  exists final,maximal_finite_execution other schedule final events /\ block_state_equiv next final.
Proof.
  intros initial other schedule next events He [Hrun Hmax]. destruct (run_trace_block_equiv _ _ _ _ _ Hrun He) as [final [Efinal Hfinal]].
  exists final. split;[split;[exact Efinal|]|exact Hfinal]. intros Henabled. apply Hmax. apply (proj2 (block_enabled_equiv next final Hfinal)). exact Henabled.
Qed.
Theorem block_reachable_equiv : forall initial state other,
  reachable_collective initial state -> block_state_equiv initial other ->
  exists final,reachable_collective other final /\ block_state_equiv state final.
Proof.
  intros initial state other Hr. induction Hr;intros He.
  - exists other. split;[constructor|exact He].
  - destruct (IHHr He) as [middle [Hreachable Hmiddle]].
    destruct (traced_action_block_equiv _ _ _ _ _ Hmiddle H) as [final [Efinal Hfinal]].
    exists final. split;[eapply ReachAction;eassumption|exact Hfinal].
Qed.
Theorem block_valid_equiv : forall state other,block_state_equiv state other -> (collective_valid state<->collective_valid other).
Proof.
  intros state other [Es [Ec [Et [Em Ep]]]]. unfold collective_valid,interleaved_valid,project_collective;cbn -[pool_bound pool_owners].
  rewrite Es,Ec,Et. reflexivity.
Qed.
Theorem block_local_safety_transport : forall state other,
  block_state_equiv state other -> collective_local_safety state -> collective_local_safety other.
Proof.
  intros state other [Es [Ec [Et [Em Ep]]]] Hsafe index thread E Hw Hf. rewrite <- Et in E.
  destruct (Hsafe index thread E Hw Hf) as [after [written Estep]].
  destruct (step_collective_thread_equiv _ _ _ _ _ _ _ Em Estep) as [final [Efinal Hfinal]].
  exists after,final. rewrite <- Es,<- Ec. exact Efinal.
Qed.
Theorem block_uniform_equiv : forall state other,block_state_equiv state other -> (collective_uniform state<->collective_uniform other).
Proof. intros state other [Es [Ec [Et _]]]. unfold collective_uniform. rewrite Et. reflexivity. Qed.
Theorem block_variant_equiv : forall state other,block_state_equiv state other -> collective_variant state=collective_variant other.
Proof. intros state other [Es [Ec [Et _]]]. unfold collective_variant,collective_weight. rewrite Es,Et. reflexivity. Qed.
Theorem block_positive_equiv : forall state other,block_state_equiv state other -> (collective_positive state<->collective_positive other).
Proof. intros state other [Es [Ec [Et _]]]. unfold collective_positive. rewrite Et. reflexivity. Qed.
