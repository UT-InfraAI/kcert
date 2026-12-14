(** * Competing enabled actions join under source frontier independence *)
From Stdlib Require Import Lists.List Arith.Arith Arith.Wf_nat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Ordering Progress CollectiveRank
  MemoryEquivalence OperationalMemory OperationalReplay OperationalCommutation BlockCommutation BlockAdvance.
Import ListNotations.
Theorem traced_advance_memory_fork : forall first second state left right first_events second_events,
  first<>second -> traced_action (AdvanceThread first) state=Returned (left,first_events) ->
  traced_action (AdvanceThread second) state=Returned (right,second_events) ->
  (forall a b,In (MemoryEvent a) first_events -> In (MemoryEvent b) second_events -> ~byte_conflict a b) ->
  exists after_left after_right,traced_action (AdvanceThread second) left=Returned (after_left,second_events) /\
    traced_action (AdvanceThread first) right=Returned (after_right,first_events) /\ collective_state_equiv after_left after_right.
Proof.
  intros first second state left right first_events second_events Hneq Ef Es Hconf.
  destruct (traced_advance_origin _ _ _ _ Ef) as [thread_first [after_first [first_memory [first_obs [Efirst [Sfirst [Ofirst [Emiddle Efirst_events]]]]]]]].
  destruct (traced_advance_origin _ _ _ _ Es) as [thread_second [after_second [second_memory [second_obs [Esecond [Ssecond [Osecond [Enext Esecond_events]]]]]]]].
  assert (Hoptional:observations_nonconflicting first_obs second_obs).
  { destruct first_obs as [a|],second_obs as [b|];try exact I. apply Hconf;[rewrite Efirst_events;left;reflexivity|rewrite Esecond_events;left;reflexivity]. }
  assert (Hheaders:=collective_step_headers _ _ _ _ _ _ _ Sfirst Ofirst).
  assert (Hread:=collective_read_observation _ _ _ _ _ _ _ Ssecond Osecond).
  assert (Hvalid:=collective_access_valid _ _ _ _ Osecond).
  assert (Hafter:=read_observation_step_forward _ _ _ _ _ _ _ _ Sfirst Ofirst Hvalid Hread Hoptional).
  destruct (step_collective_thread_replay _ _ _ _ _ _ _ _ Hheaders Ssecond Osecond Hafter) as [memory [Ereplay Oreplay]].
  assert (Esecond_after:exists final,traced_action (AdvanceThread second) left=Returned (final,second_events)).
  { rewrite Emiddle,Esecond_events. eexists. eapply traced_advance_construct.
    - cbn. rewrite replace_collective_frame by congruence. exact Esecond.
    - exact Ereplay.
    - exact Oreplay. }
  destruct Esecond_after as [after_left Eafter_left].
  destruct (traced_advance_memory_diamond _ _ _ _ _ _ _ Hneq Ef Eafter_left Hconf) as [swapped [after_right [Eright [Eafter_right He]]]].
  assert (swapped=right) by congruence. subst swapped. exists after_left,after_right. auto.
Qed.
Lemma step_collective_nonwaiting : forall settings capabilities thread memory after written,
  step_collective_thread settings capabilities thread memory=Returned (after,written) -> collective_wait thread=None.
Proof.
  intros settings capabilities thread memory after written H. unfold step_collective_thread in H.
  destruct (check_bound_launch_context _ _ _) as [[]|r| |r|r];cbn in H;try discriminate.
  destruct (collective_wait thread) as [wait|];[discriminate|reflexivity].
Qed.
Lemma traced_release_advance_distinct_blocks : forall release advance state released advanced release_events advance_events selected active,
  nth_error (collective_threads state) release=Some selected -> nth_error (collective_threads state) advance=Some active ->
  traced_action (ReleaseBlock release) state=Returned (released,release_events) ->
  traced_action (AdvanceThread advance) state=Returned (advanced,advance_events) -> block_of_thread selected<>block_of_thread active.
Proof.
  intros release advance state released advanced release_events advance_events selected active Es Ea Er Eadvance Eblocks.
  destruct (traced_release_origin _ _ _ _ Er) as [thread [wait [Et [Ew [Eg [Eready [En Ee]]]]]]].
  rewrite Es in Et. inversion Et;subst thread. clear Et.
  destruct (traced_advance_origin _ _ _ _ Eadvance) as [thread [after [memory [observation [Et [Estep _]]]]]].
  rewrite Ea in Et. inversion Et;subst thread.
  assert (Hin:In active (block_participants (block_of_thread selected) (collective_threads state))).
  { unfold block_participants. apply filter_In. split;[eapply nth_error_In;exact Ea|]. apply N.eqb_eq. symmetry. exact Eblocks. }
  apply forallb_forall with (x:=active) in Eready;[|exact Hin].
  destruct (waiting_matches_sound _ _ Eready) as [pending [Ep _]].
  pose proof (step_collective_nonwaiting _ _ _ _ _ _ Estep). congruence.
Qed.
Theorem traced_release_same_block : forall first second state left right first_events second_events a b,
  nth_error (collective_threads state) first=Some a -> nth_error (collective_threads state) second=Some b ->
  block_of_thread a=block_of_thread b ->
  traced_action (ReleaseBlock first) state=Returned (left,first_events) ->
  traced_action (ReleaseBlock second) state=Returned (right,second_events) -> left=right /\ first_events=second_events.
Proof.
  intros first second state left right first_events second_events a b Ea Eb Hblocks Ef Es.
  destruct (traced_release_origin _ _ _ _ Ef) as [thread [wait_a [Et [Ew_a [Eg_a [Er_a [En_a Ee_a]]]]]]].
  rewrite Ea in Et. inversion Et;subst thread. clear Et.
  destruct (traced_release_origin _ _ _ _ Es) as [thread [wait_b [Et [Ew_b [Eg_b [Er_b [En_b Ee_b]]]]]]].
  rewrite Eb in Et. inversion Et;subst thread.
  assert (Hin:In b (block_participants (block_of_thread a) (collective_threads state))).
  { unfold block_participants. apply filter_In. split;[eapply nth_error_In;exact Eb|]. apply N.eqb_eq. symmetry. exact Hblocks. }
  apply forallb_forall with (x:=b) in Er_a;[|exact Hin].
  destruct (waiting_matches_sound _ _ Er_a) as [pending [Ep [Etoken _]]].
  assert (pending=wait_b) by congruence. subst pending.
  rewrite En_a,En_b,Ee_a,Ee_b. unfold release_publication. rewrite Hblocks,Etoken. auto.
Qed.
Theorem traced_release_block_fork : forall first second state left right first_events second_events a b,
  nth_error (collective_threads state) first=Some a -> nth_error (collective_threads state) second=Some b ->
  block_of_thread a<>block_of_thread b ->
  traced_action (ReleaseBlock first) state=Returned (left,first_events) ->
  traced_action (ReleaseBlock second) state=Returned (right,second_events) ->
  exists after_left after_right,traced_action (ReleaseBlock second) left=Returned (after_left,second_events) /\
    traced_action (ReleaseBlock first) right=Returned (after_right,first_events) /\ block_state_equiv after_left after_right.
Proof.
  intros first second state left right first_events second_events a b Ea Eb Hblocks Ef Es.
  destruct (traced_release_origin _ _ _ _ Ef) as [thread [wait [Et [Ew [Eg [Er [En Ee]]]]]]].
  rewrite Ea in Et. inversion Et;subst thread. clear Et.
  destruct (traced_release_origin _ _ _ _ Es) as [thread [other_wait [Et [Ew2 [Eg2 [Er2 [En2 Ee2]]]]]]].
  rewrite Eb in Et. inversion Et;subst thread.
  assert (Esecond_after:exists final,traced_action (ReleaseBlock second) left=Returned (final,second_events)).
  { rewrite En,Ee2. eexists. eapply traced_release_construct.
    exact (release_block_after_other second state (block_of_thread a) (collective_memory state)
      (release_publication a wait (collective_threads state)::collective_publications state) b other_wait Eb Ew2 (not_eq_sym Hblocks) Eg2 Er2). }
  destruct Esecond_after as [after_left Eafter_left].
  destruct (traced_release_block_diamond _ _ _ _ _ _ _ _ _ Ea Eb Hblocks Ef Eafter_left) as [swapped [after_right [Eright [Eafter_right He]]]].
  assert (swapped=right) by congruence. subst swapped. exists after_left,after_right. auto.
Qed.
Lemma collective_state_equiv_block : forall state other,collective_state_equiv state other -> block_state_equiv state other.
Proof.
  intros state other [Es [Ec [Et [Em Ep]]]]. unfold block_state_equiv.
  split;[exact Es|]. split;[exact Ec|]. split;[exact Et|]. split;[exact Em|]. intros block. rewrite Ep. reflexivity.
Qed.
Definition frontier_nonconflicting state : Prop := forall first second left right first_events second_events,
  first<>second -> traced_action (AdvanceThread first) state=Returned (left,first_events) ->
  traced_action (AdvanceThread second) state=Returned (right,second_events) ->
  forall a b,In (MemoryEvent a) first_events -> In (MemoryEvent b) second_events -> ~byte_conflict a b.
Definition collective_action_diamond state : Prop := forall first second left right first_events second_events,
  traced_action first state=Returned (left,first_events) -> traced_action second state=Returned (right,second_events) ->
  exists left_schedule right_schedule after_left after_right left_events right_events,
  run_trace left_schedule left=Returned (after_left,left_events) /\
  run_trace right_schedule right=Returned (after_right,right_events) /\ block_state_equiv after_left after_right.
Theorem frontier_actions_join : forall state,frontier_nonconflicting state -> collective_action_diamond state.
Proof.
  intros state Hfront [first|first] [second|second] left right first_events second_events Ef Es.
  - destruct (Nat.eq_dec first second) as [E|Hneq].
    + subst second. assert (left=right) by congruence. subst right.
      exists [],[],left,left,[],[]. split;[reflexivity|]. split;[reflexivity|apply block_state_equiv_refl].
    + destruct (traced_advance_memory_fork _ _ _ _ _ _ _ Hneq Ef Es (Hfront _ _ _ _ _ _ Hneq Ef Es)) as [a [b [Ea [Eb He]]]].
      exists [AdvanceThread second],[AdvanceThread first],a,b,second_events,first_events.
      split;[cbn;rewrite Ea;cbn;rewrite app_nil_r;reflexivity|]. split;[cbn;rewrite Eb;cbn;rewrite app_nil_r;reflexivity|apply collective_state_equiv_block;exact He].
  - destruct (traced_advance_origin _ _ _ _ Ef) as [active [after [memory [observation [Ea _]]]]].
    destruct (traced_release_origin _ _ _ _ Es) as [selected [wait [Er _]]].
    pose proof (traced_release_advance_distinct_blocks _ _ _ _ _ _ _ _ _ Er Ea Es Ef) as Hblocks.
    destruct (traced_release_advance_fork _ _ _ _ _ _ _ _ _ Er Ea Hblocks Es Ef) as [a [b [Ea_new [Er_new He]]]].
    exists [ReleaseBlock second],[AdvanceThread first],b,a,second_events,first_events.
    split;[cbn;rewrite Er_new;cbn;rewrite app_nil_r;reflexivity|]. split;[cbn;rewrite Ea_new;cbn;rewrite app_nil_r;reflexivity|].
    apply block_state_equiv_sym. apply collective_state_equiv_block. exact He.
  - destruct (traced_release_origin _ _ _ _ Ef) as [selected [wait [Er _]]].
    destruct (traced_advance_origin _ _ _ _ Es) as [active [after [memory [observation [Ea _]]]]].
    pose proof (traced_release_advance_distinct_blocks _ _ _ _ _ _ _ _ _ Er Ea Ef Es) as Hblocks.
    destruct (traced_release_advance_fork _ _ _ _ _ _ _ _ _ Er Ea Hblocks Ef Es) as [a [b [Ea_new [Er_new He]]]].
    exists [AdvanceThread second],[ReleaseBlock first],a,b,second_events,first_events.
    split;[cbn;rewrite Ea_new;cbn;rewrite app_nil_r;reflexivity|]. split;[cbn;rewrite Er_new;cbn;rewrite app_nil_r;reflexivity|apply collective_state_equiv_block;exact He].
  - destruct (traced_release_origin _ _ _ _ Ef) as [selected [wait [Ea _]]].
    destruct (traced_release_origin _ _ _ _ Es) as [other [other_wait [Eb _]]].
    destruct (N.eq_dec (block_of_thread selected) (block_of_thread other)) as [Eblocks|Hblocks].
    + destruct (traced_release_same_block _ _ _ _ _ _ _ _ _ Ea Eb Eblocks Ef Es) as [E _]. subst right.
      exists [],[],left,left,[],[]. split;[reflexivity|]. split;[reflexivity|apply block_state_equiv_refl].
    + destruct (traced_release_block_fork _ _ _ _ _ _ _ _ _ Ea Eb Hblocks Ef Es) as [a [b [Ea_new [Eb_new He]]]].
      exists [ReleaseBlock second],[ReleaseBlock first],a,b,second_events,first_events.
      split;[cbn;rewrite Ea_new;cbn;rewrite app_nil_r;reflexivity|]. split;[cbn;rewrite Eb_new;cbn;rewrite app_nil_r;reflexivity|exact He].
Qed.
