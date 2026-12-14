(** * Actual independent collective steps and scheduler diamonds *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Ordering
  StableReads MemoryEquivalence AddressBinding ReferenceVisibility EventCommutation OperationalMemory OperationalReplay.
Import ListNotations.
Definition collective_access settings thread memory := thread_access (launch_index_width (settings_limits settings)) (settings_memory settings)
  (PhysicalContext (settings_limits settings) (thread_context (collective_thread thread))) (thread_state (collective_thread thread)) memory.
Definition observations_nonconflicting first second := match first,second with
  | Some a,Some b=>~byte_conflict a b | _,_=>True end.
Definition observation_valid iw cfg memory observation := match observation with Some event=>event_valid iw cfg memory event | None=>True end.
Definition apply_observation memory observation := match observation with
  | None=>memory | Some event=>match event_mode event with ReadAccess=>memory | WriteAccess=>apply_event_write memory event end end.
Lemma observations_nonconflicting_symmetric : forall a b,
  observations_nonconflicting a b -> observations_nonconflicting b a.
Proof. intros [a|] [b|] H;cbn in *;auto. intros Hbad. apply H. apply byte_conflict_symmetric. exact Hbad. Qed.
Lemma collective_access_valid : forall settings thread memory observation,
  collective_access settings thread memory=Returned observation ->
  observation_valid (launch_index_width (settings_limits settings)) (settings_memory settings) memory observation.
Proof. intros settings thread memory [event|] H;[eapply (proj1 (thread_access_valid _ _ _ _ _ _ H))|exact I]. Qed.
Lemma collective_read_observation : forall settings capabilities thread memory next after observation,
  step_collective_thread settings capabilities thread memory=Returned (next,after) -> collective_access settings thread memory=Returned observation ->
  read_observation_holds (launch_index_width (settings_limits settings)) (settings_memory settings) memory observation.
Proof. intros settings capabilities thread memory next after [event|] H Hobs;[intros Hmode;eapply collective_observation_read;eassumption|exact I]. Qed.
Lemma collective_step_memory_effect : forall settings capabilities thread memory next after observation,
  step_collective_thread settings capabilities thread memory=Returned (next,after) -> collective_access settings thread memory=Returned observation ->
  after=apply_observation memory observation.
Proof.
  intros settings capabilities thread memory next after [event|] H Hobs.
  - destruct (collective_access_effect _ _ _ _ _ _ _ H Hobs) as [[E Hr]|Hw].
    + destruct Hr as [Hmode _]. unfold apply_observation. rewrite Hmode. exact E.
    + unfold apply_observation. rewrite (proj1 Hw). symmetry. apply (write_event_effect_exact _ _ _ _ Hw).
  - eapply collective_silent_memory;eassumption.
Qed.
Lemma read_observation_step_backward : forall settings capabilities thread memory next after changed observation,
  step_collective_thread settings capabilities thread memory=Returned (next,after) -> collective_access settings thread memory=Returned changed ->
  observation_valid (launch_index_width (settings_limits settings)) (settings_memory settings) after observation ->
  read_observation_holds (launch_index_width (settings_limits settings)) (settings_memory settings) after observation ->
  observations_nonconflicting changed observation ->
  read_observation_holds (launch_index_width (settings_limits settings)) (settings_memory settings) memory observation.
Proof.
  intros settings capabilities thread memory next after changed [read|] H Hchanged Hv Hr Hconf;[intros Hmode|exact I].
  specialize (Hr Hmode). destruct changed as [write|].
  - destruct (collective_access_effect _ _ _ _ _ _ _ H Hchanged) as [[E _]|Hw];[subst after;exact Hr|].
    assert (Hwrite_valid := collective_access_valid settings thread memory (Some write) Hchanged).
    assert (Hread_valid : event_valid (launch_index_width (settings_limits settings)) (settings_memory settings) memory read).
    { eapply event_valid_headers_equal;[apply memory_headers_equal_sym;eapply collective_step_headers;eassumption|exact Hv]. }
    exact (nonconflicting_write_reflects_read _ _ memory after write read Hwrite_valid Hread_valid Hw Hr Hconf).
  - pose proof (collective_silent_memory _ _ _ _ _ _ H Hchanged) as E. subst after. exact Hr.
Qed.
Lemma read_observation_step_forward : forall settings capabilities thread memory next after changed observation,
  step_collective_thread settings capabilities thread memory=Returned (next,after) -> collective_access settings thread memory=Returned changed ->
  observation_valid (launch_index_width (settings_limits settings)) (settings_memory settings) memory observation ->
  read_observation_holds (launch_index_width (settings_limits settings)) (settings_memory settings) memory observation ->
  observations_nonconflicting changed observation ->
  read_observation_holds (launch_index_width (settings_limits settings)) (settings_memory settings) after observation.
Proof.
  intros settings capabilities thread memory next after changed [read|] H Hchanged Hv Hr Hconf;[intros Hmode|exact I].
  specialize (Hr Hmode). destruct changed as [write|].
  - destruct (collective_access_effect _ _ _ _ _ _ _ H Hchanged) as [[E _]|Hw];[subst after;exact Hr|].
    assert (Hwrite_valid := collective_access_valid settings thread memory (Some write) Hchanged).
    eapply (proj2 (nonconflicting_write_preserves_read _ _ _ _ _ _ Hwrite_valid Hv Hw Hr Hconf)).
  - pose proof (collective_silent_memory _ _ _ _ _ _ H Hchanged) as E. subst after. exact Hr.
Qed.
Lemma apply_observations_commute : forall iw cfg memory first second,
  observation_valid iw cfg memory first -> observation_valid iw cfg memory second -> observations_nonconflicting first second ->
  byte_memory_equiv (apply_observation (apply_observation memory first) second) (apply_observation (apply_observation memory second) first).
Proof.
  intros iw cfg memory [first|] [second|] Hv Hs Hconf;cbn -[apply_event_write] in *;try apply byte_memory_equiv_refl.
  destruct (event_mode first) eqn:Ef;destruct (event_mode second) eqn:Es;try apply byte_memory_equiv_refl.
  eapply nonconflicting_writes_commute;eassumption.
Qed.
Theorem collective_thread_memory_diamond : forall settings capabilities first second memory middle next after_first after_second first_obs second_obs,
  step_collective_thread settings capabilities first memory=Returned (after_first,middle) ->
  step_collective_thread settings capabilities second middle=Returned (after_second,next) ->
  collective_access settings first memory=Returned first_obs -> collective_access settings second middle=Returned second_obs ->
  observations_nonconflicting first_obs second_obs -> exists swapped final,
  step_collective_thread settings capabilities second memory=Returned (after_second,swapped) /\ collective_access settings second memory=Returned second_obs /\
  step_collective_thread settings capabilities first swapped=Returned (after_first,final) /\ collective_access settings first swapped=Returned first_obs /\
  byte_memory_equiv next final.
Proof.
  intros settings capabilities first second memory middle next after_first after_second first_obs second_obs Hfirst Hsecond Efirst Esecond Hconf.
  assert (Hheaders := collective_step_headers _ _ _ _ _ _ _ Hfirst Efirst).
  assert (Hread_second := collective_read_observation _ _ _ _ _ _ _ Hsecond Esecond).
  assert (Hvalid_second := collective_access_valid settings second middle second_obs Esecond).
  assert (Hbefore := read_observation_step_backward _ _ _ _ _ _ _ _ Hfirst Efirst Hvalid_second Hread_second Hconf).
  destruct (step_collective_thread_replay _ _ _ _ _ _ _ _ (memory_headers_equal_sym _ _ Hheaders) Hsecond Esecond Hbefore) as [swapped [Esecond_new Esecond_obs]].
  assert (Hheaders_new := collective_step_headers _ _ _ _ _ _ _ Esecond_new Esecond_obs).
  assert (Hread_first := collective_read_observation _ _ _ _ _ _ _ Hfirst Efirst).
  assert (Hvalid_first := collective_access_valid settings first memory first_obs Efirst).
  assert (Hafter := read_observation_step_forward _ _ _ _ _ _ _ _ Esecond_new Esecond_obs Hvalid_first Hread_first
    (observations_nonconflicting_symmetric _ _ Hconf)).
  destruct (step_collective_thread_replay _ _ _ _ _ _ _ _ Hheaders_new Hfirst Efirst Hafter) as [final [Efirst_new Efirst_obs]].
  exists swapped,final. split;[exact Esecond_new|]. split;[exact Esecond_obs|]. split;[exact Efirst_new|]. split;[exact Efirst_obs|].
  pose proof (collective_step_memory_effect _ _ _ _ _ _ _ Hfirst Efirst) as Emiddle.
  pose proof (collective_step_memory_effect _ _ _ _ _ _ _ Hsecond Esecond) as Enext.
  pose proof (collective_step_memory_effect _ _ _ _ _ _ _ Esecond_new Esecond_obs) as Eswapped.
  pose proof (collective_step_memory_effect _ _ _ _ _ _ _ Efirst_new Efirst_obs) as Efinal.
  rewrite Efinal,Enext,Emiddle,Eswapped.
  eapply apply_observations_commute;[exact Hvalid_first|eapply collective_access_valid;exact Esecond_obs|exact Hconf].
Qed.
Definition observation_events observation := match observation with None=>[] | Some event=>[MemoryEvent event] end.
Lemma replace_collective_commute : forall threads first second a b,
  first<>second -> replace_collective second b (replace_collective first a threads)=replace_collective first a (replace_collective second b threads).
Proof.
  intros threads. induction threads as [|thread rest IH];intros [|first] [|second] a b H;cbn;try reflexivity;try contradiction.
  f_equal. apply IH. congruence.
Qed.
Lemma traced_advance_origin : forall index s next events,
  traced_action (AdvanceThread index) s=Returned (next,events) -> exists thread after memory observation,
  nth_error (collective_threads s) index=Some thread /\
  step_collective_thread (collective_settings s) (collective_capabilities s) thread (collective_memory s)=Returned (after,memory) /\
  collective_access (collective_settings s) thread (collective_memory s)=Returned observation /\
  next=with_collective s (replace_collective index after (collective_threads s)) memory (collective_publications s) /\ events=observation_events observation.
Proof.
  intros index s next events H. unfold traced_action,collective_action,advance_collective in H.
  destruct (nth_error _ _) as [thread|] eqn:E;[|discriminate].
  destruct (step_collective_thread _ _ _ _) as [[after memory]|r| |r|r] eqn:Estep;cbn -[action_events] in H;try discriminate.
  cbn [action_events] in H. rewrite E in H. cbn -[thread_access] in H.
  destruct (thread_access _ _ _ _ _) as [observation|r| |r|r] eqn:Eaccess;cbn in H;try discriminate.
  inversion H;subst next events. exists thread,after,memory,observation. repeat split;assumption || reflexivity.
Qed.
Lemma traced_advance_construct : forall index s thread after memory observation,
  nth_error (collective_threads s) index=Some thread ->
  step_collective_thread (collective_settings s) (collective_capabilities s) thread (collective_memory s)=Returned (after,memory) ->
  collective_access (collective_settings s) thread (collective_memory s)=Returned observation ->
  traced_action (AdvanceThread index) s=Returned
    (with_collective s (replace_collective index after (collective_threads s)) memory (collective_publications s),observation_events observation).
Proof.
  intros. unfold collective_access in H1. unfold traced_action,collective_action,advance_collective. rewrite H,H0. cbn -[action_events].
  cbn [action_events]. rewrite H. cbn -[thread_access]. rewrite H1. reflexivity.
Qed.
Theorem traced_advance_memory_diamond : forall first second s middle next first_events second_events,
  first<>second -> traced_action (AdvanceThread first) s=Returned (middle,first_events) ->
  traced_action (AdvanceThread second) middle=Returned (next,second_events) ->
  (forall a b,In (MemoryEvent a) first_events -> In (MemoryEvent b) second_events -> ~byte_conflict a b) ->
  exists swapped final,traced_action (AdvanceThread second) s=Returned (swapped,second_events) /\
    traced_action (AdvanceThread first) swapped=Returned (final,first_events) /\ collective_state_equiv next final.
Proof.
  intros first second s middle next first_events second_events Hneq Hfirst Hsecond Hconf.
  destruct (traced_advance_origin _ _ _ _ Hfirst) as [thread_first [after_first [first_memory [first_obs [Efirst [Sfirst [Ofirst [Emiddle Efirst_events]]]]]]]].
  subst middle. destruct (traced_advance_origin _ _ _ _ Hsecond) as [thread_second [after_second [second_memory [second_obs [Esecond [Ssecond [Osecond [Enext Esecond_events]]]]]]]].
  cbn -[step_collective_thread collective_access replace_collective] in Esecond,Ssecond,Osecond,Enext. rewrite replace_collective_frame in Esecond by congruence.
  assert (Hoptional : observations_nonconflicting first_obs second_obs).
  { destruct first_obs as [a|],second_obs as [b|];try exact I. apply Hconf;[rewrite Efirst_events;left;reflexivity|rewrite Esecond_events;left;reflexivity]. }
  destruct (collective_thread_memory_diamond _ _ _ _ _ _ _ _ _ _ _ Sfirst Ssecond Ofirst Osecond Hoptional)
    as [swapped_memory [final_memory [Ssecond_new [Osecond_new [Sfirst_new [Ofirst_new Hmem]]]]]].
  set (swapped := with_collective s (replace_collective second after_second (collective_threads s)) swapped_memory (collective_publications s)).
  set (final := with_collective swapped (replace_collective first after_first (collective_threads swapped)) final_memory (collective_publications swapped)).
  exists swapped,final. split.
  - rewrite Esecond_events. eapply traced_advance_construct;[exact Esecond|exact Ssecond_new|exact Osecond_new].
  - split.
    + rewrite Efirst_events. eapply traced_advance_construct.
      * unfold swapped;cbn. rewrite replace_collective_frame by exact Hneq. exact Efirst.
      * exact Sfirst_new.
      * exact Ofirst_new.
    + rewrite Enext. unfold final,swapped,collective_state_equiv;cbn. repeat split;try reflexivity;[apply replace_collective_commute;exact Hneq|exact Hmem].
Qed.
Theorem contextual_advance_swap : forall prefix suffix first second initial final events,
  run_trace (prefix++AdvanceThread first::AdvanceThread second::suffix) initial=Returned (final,events) -> first<>second ->
  (forall s middle next a b,run_trace prefix initial=Returned (s,a) ->
    traced_action (AdvanceThread first) s=Returned (middle,b) ->
    forall c,traced_action (AdvanceThread second) middle=Returned (next,c) ->
      forall x y,In (MemoryEvent x) b -> In (MemoryEvent y) c -> ~byte_conflict x y) ->
  exists after first_events second_events prefix_events suffix_events,
    events=prefix_events++first_events++second_events++suffix_events /\
    run_trace (prefix++AdvanceThread second::AdvanceThread first::suffix) initial=
      Returned (after,prefix_events++second_events++first_events++suffix_events) /\ collective_state_equiv final after.
Proof.
  intros prefix suffix first second initial final events Hrun Hneq Hconf.
  rewrite run_trace_append in Hrun.
  destruct (run_trace prefix initial) as [[s prefix_events]|r| |r|r] eqn:Ep;cbn in Hrun;try discriminate.
  cbn in Hrun. destruct (traced_action (AdvanceThread first) s) as [[middle first_events]|r| |r|r] eqn:Ef;cbn in Hrun;try discriminate.
  destruct (traced_action (AdvanceThread second) middle) as [[next second_events]|r| |r|r] eqn:Es;cbn in Hrun;try discriminate.
  destruct (run_trace suffix next) as [[done suffix_events]|r| |r|r] eqn:Et;cbn in Hrun;try discriminate. inversion Hrun;subst done events.
  destruct (traced_advance_memory_diamond _ _ _ _ _ _ _ Hneq Ef Es (Hconf s middle next prefix_events first_events eq_refl Ef second_events Es))
    as [swapped [commuted [Esecond [Efirst He]]]].
  destruct (run_trace_equiv suffix next commuted final suffix_events He Et) as [after [Eafter Hafter]].
  exists after,first_events,second_events,prefix_events,suffix_events. split;[rewrite !app_assoc;reflexivity|]. split.
  - rewrite run_trace_append,Ep. cbn. rewrite Esecond. cbn. rewrite Efirst. cbn. rewrite Eafter. cbn. rewrite !app_assoc. reflexivity.
  - exact Hafter.
Qed.
