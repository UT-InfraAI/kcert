(** * A block release commutes with an advance in another block *)
From Stdlib Require Import Lists.List Arith.Arith Arith.Wf_nat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Ordering Progress CollectiveRank
  MemoryEquivalence OperationalMemory OperationalReplay OperationalCommutation BlockCommutation.
Import ListNotations.
Lemma replace_collective_map : forall (f:barrier_thread->barrier_thread) threads index thread,
  map f (replace_collective index thread threads)=replace_collective index (f thread) (map f threads).
Proof. intros f threads. induction threads as [|first rest IH];intros [|index] thread;cbn;try reflexivity. rewrite IH. reflexivity. Qed.
Lemma block_participants_replace_other : forall threads index thread after block,
  nth_error threads index=Some thread -> block_of_thread thread<>block -> block_of_thread after=block_of_thread thread ->
  block_participants block (replace_collective index after threads)=block_participants block threads.
Proof.
  intros threads. induction threads as [|first rest IH];intros [|index] thread after block E Hneq Eafter;cbn in E;try discriminate.
  - inversion E;subst thread. unfold block_participants;cbn -[block_of_thread]. rewrite Eafter.
    assert (Eb:N.eqb (block_of_thread first) block=false) by (apply N.eqb_neq;exact Hneq). rewrite Eb. reflexivity.
  - unfold block_participants in *;cbn -[block_of_thread]. rewrite (IH index thread after block E Hneq Eafter). reflexivity.
Qed.
Lemma replace_collective_other_owners : forall threads index thread after,
  nth_error threads index=Some thread -> thread_context (collective_thread after)=thread_context (collective_thread thread) ->
  collective_owners (replace_collective index after threads)=collective_owners threads.
Proof. intros. apply collective_owner_contexts. eapply replace_collective_contexts;eassumption. Qed.
Lemma step_collective_block : forall settings capabilities thread memory after written,
  step_collective_thread settings capabilities thread memory=Returned (after,written) -> block_of_thread after=block_of_thread thread.
Proof. intros. unfold block_of_thread. rewrite (step_collective_context _ _ _ _ _ _ H). reflexivity. Qed.
Lemma distinct_blocks_distinct_indices : forall threads first second a b,
  nth_error threads first=Some a -> nth_error threads second=Some b -> block_of_thread a<>block_of_thread b -> first<>second.
Proof. intros threads first second a b Ea Eb Hneq E. subst second. assert (a=b) by congruence. subst b. contradiction. Qed.
Lemma release_block_after_other_advance : forall state release advance selected active wait after memory,
  nth_error (collective_threads state) release=Some selected -> nth_error (collective_threads state) advance=Some active ->
  collective_wait selected=Some wait -> block_of_thread selected<>block_of_thread active ->
  (barrier_capabilities_check (collective_capabilities state) &&
    block_completeb (settings_shape (collective_settings state)) (block_of_thread selected) (collective_owners (collective_threads state)))=true ->
  forallb (waiting_matches (wait_occurrence wait)) (block_participants (block_of_thread selected) (collective_threads state))=true ->
  step_collective_thread (collective_settings state) (collective_capabilities state) active (collective_memory state)=Returned (after,memory) ->
  release_block release (with_collective state (replace_collective advance after (collective_threads state)) memory (collective_publications state))=
    Returned (with_collective state (map (release_thread (block_of_thread selected)) (replace_collective advance after (collective_threads state)))
      memory (release_publication selected wait (collective_threads state)::collective_publications state)).
Proof.
  intros state release advance selected active wait after memory Es Ea Ew Hblocks Eg Er Estep.
  pose proof (distinct_blocks_distinct_indices _ _ _ _ _ Es Ea Hblocks) as Hidx.
  pose proof (step_collective_block _ _ _ _ _ _ Estep) as Eblock.
  pose proof (step_collective_context _ _ _ _ _ _ Estep) as Econtext.
  unfold release_block;cbn -[block_of_thread block_participants collective_owners block_completeb barrier_capabilities_check replace_collective].
  rewrite replace_collective_frame by exact Hidx. rewrite Es,Ew.
  rewrite (replace_collective_other_owners _ _ _ _ Ea Econtext),Eg.
  rewrite (block_participants_replace_other _ _ _ _ _ Ea (not_eq_sym Hblocks) Eblock),Er. reflexivity.
Qed.
Theorem traced_release_advance_diamond : forall release advance state middle next release_events advance_events selected active,
  nth_error (collective_threads state) release=Some selected -> nth_error (collective_threads state) advance=Some active ->
  block_of_thread selected<>block_of_thread active ->
  traced_action (ReleaseBlock release) state=Returned (middle,release_events) ->
  traced_action (AdvanceThread advance) middle=Returned (next,advance_events) ->
  exists swapped final,traced_action (AdvanceThread advance) state=Returned (swapped,advance_events) /\
    traced_action (ReleaseBlock release) swapped=Returned (final,release_events) /\ collective_state_equiv next final.
Proof.
  intros release advance state middle next release_events advance_events selected active Es Ea Hblocks Erelease Eadvance.
  destruct (traced_release_origin _ _ _ _ Erelease) as [thread [wait [Et [Ew [Eg [Er [Em Ee]]]]]]].
  rewrite Es in Et. inversion Et;subst thread. clear Et. subst middle release_events.
  destruct (traced_advance_origin _ _ _ _ Eadvance) as [thread [after [memory [observation [Et [Estep [Eaccess [En Eevents]]]]]]]].
  cbn -[step_collective_thread collective_access release_thread block_of_thread] in Et,Estep,Eaccess.
  rewrite (release_pool_nth_other _ _ _ _ Ea (not_eq_sym Hblocks)) in Et. inversion Et;subst thread.
  set (publication:=release_publication selected wait (collective_threads state)).
  set (swapped:=with_collective state (replace_collective advance after (collective_threads state)) memory (collective_publications state)).
  set (final:=released_state swapped (block_of_thread selected) publication).
  exists swapped,final. split.
  - rewrite Eevents. apply traced_advance_construct with (thread:=active);assumption.
  - split.
    + apply traced_release_construct. unfold final,swapped,released_state.
      exact (release_block_after_other_advance state release advance selected active wait after memory Es Ea Ew Hblocks Eg Er Estep).
    + rewrite En. unfold final,swapped,released_state,collective_state_equiv;cbn -[release_thread block_of_thread replace_collective].
      split;[reflexivity|]. split;[reflexivity|]. split.
      * rewrite replace_collective_map. rewrite release_thread_other_block by (rewrite (step_collective_block _ _ _ _ _ _ Estep);exact (not_eq_sym Hblocks)). reflexivity.
      * split;[apply byte_memory_equiv_refl|reflexivity].
Qed.
Lemma traced_advance_after_other_release : forall release advance state released release_events next advance_events selected active,
  nth_error (collective_threads state) release=Some selected -> nth_error (collective_threads state) advance=Some active ->
  block_of_thread selected<>block_of_thread active ->
  traced_action (ReleaseBlock release) state=Returned (released,release_events) ->
  traced_action (AdvanceThread advance) state=Returned (next,advance_events) ->
  exists final,traced_action (AdvanceThread advance) released=Returned (final,advance_events).
Proof.
  intros release advance state released release_events next advance_events selected active Es Ea Hblocks Er Ea_step.
  destruct (traced_release_origin _ _ _ _ Er) as [thread [wait [Et [Ew [Eg [Em [En Ee]]]]]]].
  rewrite Es in Et. inversion Et;subst thread. clear Et. subst released.
  destruct (traced_advance_origin _ _ _ _ Ea_step) as [thread [after [memory [observation [Et [Estep [Eaccess [Enext Eevents]]]]]]]].
  rewrite Ea in Et. inversion Et;subst thread. rewrite Eevents.
  eexists. eapply traced_advance_construct;[cbn -[release_thread block_of_thread];eapply release_pool_nth_other;eassumption || exact (not_eq_sym Hblocks)|exact Estep|exact Eaccess].
Qed.
Theorem traced_release_advance_fork : forall release advance state released advanced release_events advance_events selected active,
  nth_error (collective_threads state) release=Some selected -> nth_error (collective_threads state) advance=Some active ->
  block_of_thread selected<>block_of_thread active ->
  traced_action (ReleaseBlock release) state=Returned (released,release_events) ->
  traced_action (AdvanceThread advance) state=Returned (advanced,advance_events) ->
  exists left right,traced_action (AdvanceThread advance) released=Returned (left,advance_events) /\
    traced_action (ReleaseBlock release) advanced=Returned (right,release_events) /\ collective_state_equiv left right.
Proof.
  intros release advance state released advanced release_events advance_events selected active Es Ea Hblocks Er Et.
  destruct (traced_advance_after_other_release _ _ _ _ _ _ _ _ _ Es Ea Hblocks Er Et) as [left El].
  destruct (traced_release_advance_diamond _ _ _ _ _ _ _ _ _ Es Ea Hblocks Er El) as [swapped [right [Ea_new [Er_new He]]]].
  assert (swapped=advanced) by congruence. subst swapped. exists left,right. auto.
Qed.
Theorem contextual_release_advance_swap : forall prefix suffix release advance initial final events,
  run_trace (prefix++ReleaseBlock release::AdvanceThread advance::suffix) initial=Returned (final,events) ->
  (forall state recorded,run_trace prefix initial=Returned (state,recorded) -> exists selected active,
    nth_error (collective_threads state) release=Some selected /\ nth_error (collective_threads state) advance=Some active /\
    block_of_thread selected<>block_of_thread active) ->
  exists after release_events advance_events prefix_events suffix_events,
    events=prefix_events++release_events++advance_events++suffix_events /\
    run_trace (prefix++AdvanceThread advance::ReleaseBlock release::suffix) initial=
      Returned (after,prefix_events++advance_events++release_events++suffix_events) /\ collective_state_equiv final after.
Proof.
  intros prefix suffix release advance initial final events Hrun Hblocks. rewrite run_trace_append in Hrun.
  destruct (run_trace prefix initial) as [[state prefix_events]|r| |r|r] eqn:Ep;cbn in Hrun;try discriminate.
  destruct (Hblocks state prefix_events eq_refl) as [selected [active [Es [Ea Hneq]]]].
  cbn in Hrun. destruct (traced_action (ReleaseBlock release) state) as [[middle release_events]|r| |r|r] eqn:Er;cbn in Hrun;try discriminate.
  destruct (traced_action (AdvanceThread advance) middle) as [[next advance_events]|r| |r|r] eqn:Ea_step;cbn in Hrun;try discriminate.
  destruct (run_trace suffix next) as [[done suffix_events]|r| |r|r] eqn:Et;cbn in Hrun;try discriminate. inversion Hrun;subst done events.
  destruct (traced_release_advance_diamond _ _ _ _ _ _ _ _ _ Es Ea Hneq Er Ea_step) as [swapped [commuted [Eadvance [Erelease He]]]].
  destruct (run_trace_equiv suffix next commuted final suffix_events He Et) as [after [Eafter Hafter]].
  exists after,release_events,advance_events,prefix_events,suffix_events. split;[rewrite !app_assoc;reflexivity|]. split.
  - rewrite run_trace_append,Ep;cbn. rewrite Eadvance;cbn. rewrite Erelease;cbn. rewrite Eafter;cbn. rewrite !app_assoc. reflexivity.
  - exact Hafter.
Qed.
