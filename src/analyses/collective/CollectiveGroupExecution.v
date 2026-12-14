(** * Embed a participant group's advancing trace in the full pool.
    The group uses the same launch settings, capabilities, and shared memory.
    Other participant controls keep their exact values. Releases are excluded
    because a release can inspect other members of its synchronization group. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace FixedViews SingleThread
  OperationalCommutation BlockCommutation Progress.
From Kcert.Analyses Require Import collective.CollectiveThreadExecution collective.CollectivePoolExecution collective.CollectiveControlInvariant.
Import ListNotations.

Definition advancing_action action := match action with AdvanceThread _=>True | ReleaseBlock _=>False end.
Definition shift_group_action offset action := match action with
  | AdvanceThread index=>AdvanceThread (offset+index)
  | ReleaseBlock index=>ReleaseBlock index end.
Definition embed_collective_group state prefix suffix group :=
  with_collective state (prefix++collective_threads group++suffix) (collective_memory group) (collective_publications group).
Lemma nth_error_group_offset : forall (A:Type) (prefix group suffix:list A) index item,
  nth_error group index=Some item -> nth_error (prefix++group++suffix) (length prefix+index)=Some item.
Proof.
  intros A prefix group suffix index item E;rewrite nth_error_app2 by lia.
  replace (length prefix+index-length prefix) with index by lia.
  rewrite nth_error_app1;[exact E|apply nth_error_Some;rewrite E;discriminate].
Qed.
Lemma replace_collective_group_offset : forall prefix group suffix index old next,
  nth_error group index=Some old ->
  replace_collective (length prefix+index) next (prefix++group++suffix)=prefix++replace_collective index next group++suffix.
Proof.
  induction prefix as [|head rest IH];intros group suffix index old next E;cbn.
  - revert index E;induction group as [|thread group IHgroup];intros [|index] E;cbn in E;try discriminate;cbn;
      [reflexivity|rewrite (IHgroup index E);reflexivity].
  - rewrite (IH group suffix index old next E);reflexivity.
Qed.
Theorem traced_advance_group_embed : forall group index next events,
  traced_action (AdvanceThread index) group=Returned (next,events) -> forall state prefix suffix,
  collective_settings group=collective_settings state -> collective_capabilities group=collective_capabilities state ->
  collective_memory group=collective_memory state -> collective_publications group=collective_publications state ->
  collective_threads state=prefix++collective_threads group++suffix ->
  traced_action (AdvanceThread (length prefix+index)) state=Returned (embed_collective_group state prefix suffix next,events).
Proof.
  intros group index next events E state prefix suffix Es Ec Em Ep Et.
  destruct (traced_advance_origin _ _ _ _ E) as [thread [after [memory [observation [Ethread [Estep [Eaccess [En Ee]]]]]]]].
  subst next events.
  assert (Eglobal:nth_error (collective_threads state) (length prefix+index)=Some thread).
  { rewrite Et;eapply nth_error_group_offset;exact Ethread. }
  pose proof (traced_advance_construct (length prefix+index) state thread after memory observation Eglobal
    ltac:(rewrite <-Es,<-Ec,<-Em;exact Estep) ltac:(rewrite <-Es,<-Em;exact Eaccess)) as Eadvance.
  unfold embed_collective_group;cbn [with_collective collective_threads collective_memory collective_publications].
  rewrite Et,(replace_collective_group_offset prefix (collective_threads group) suffix index thread after Ethread) in Eadvance.
  rewrite Ep;exact Eadvance.
Qed.
Lemma traced_advance_capabilities : forall index state next events,
  traced_action (AdvanceThread index) state=Returned (next,events) -> collective_capabilities next=collective_capabilities state.
Proof.
  intros index state next events E.
  destruct (traced_advance_origin _ _ _ _ E) as [thread [after [memory [observation [Et [Estep [Eaccess [En Ee]]]]]]]].
  rewrite En;reflexivity.
Qed.
Theorem advance_trace_group_embed : forall schedule group final events,
  Forall advancing_action schedule -> run_trace schedule group=Returned (final,events) -> forall state prefix suffix,
  collective_settings group=collective_settings state -> collective_capabilities group=collective_capabilities state ->
  collective_memory group=collective_memory state -> collective_publications group=collective_publications state ->
  collective_threads state=prefix++collective_threads group++suffix ->
  run_trace (map (shift_group_action (length prefix)) schedule) state=Returned (embed_collective_group state prefix suffix final,events).
Proof.
  induction schedule as [|action schedule IH];intros group final events Hactions E state prefix suffix Es Ec Em Ep Et.
  - inversion E;subst final events;cbn [map run_trace];unfold embed_collective_group.
    rewrite <-Et,Em,Ep,with_collective_same;reflexivity.
  - inversion Hactions as [|head tail Haction Htail];subst head tail;destruct action as [index|index];[|contradiction].
    cbn [run_trace] in E;destruct (traced_action (AdvanceThread index) group) as [[middle first]|r| |r|r] eqn:Ehead;
      cbn [bind_execution] in E;try discriminate.
    destruct (run_trace schedule middle) as [[actual later]|r| |r|r] eqn:Erest;cbn [bind_execution] in E;try discriminate.
    inversion E;subst actual events.
    pose proof (traced_advance_group_embed _ _ _ _ Ehead state prefix suffix Es Ec Em Ep Et) as Eglobal.
    cbn [map shift_group_action run_trace];rewrite Eglobal;cbn [bind_execution].
    rewrite (IH middle final later Htail Erest (embed_collective_group state prefix suffix middle) prefix suffix).
    + unfold embed_collective_group;rewrite with_collective_overwrite;reflexivity.
    + cbn [embed_collective_group with_collective collective_settings];rewrite (traced_action_settings _ _ _ _ Ehead);exact Es.
    + cbn [embed_collective_group with_collective collective_capabilities];rewrite (traced_advance_capabilities _ _ _ _ Ehead);exact Ec.
    + reflexivity.
    + reflexivity.
    + reflexivity.
Qed.

(** Fixed-view participants cannot wait at a barrier. Their successful traces
    therefore contain only advances, which the group embedding theorem accepts. *)
Theorem fixed_view_trace_advances : forall P schedule initial final events,
  collective_control_invariant P (fun _ _ _=>True) initial -> run_trace schedule initial=Returned (final,events) ->
  Forall advancing_action schedule.
Proof.
  intros P schedule;induction schedule as [|action schedule IH];intros initial final events Hviews E;[constructor|].
  cbn [run_trace] in E;destruct (traced_action action initial) as [[middle first]|r| |r|r] eqn:Ehead;
    cbn [bind_execution] in E;try discriminate.
  destruct (run_trace schedule middle) as [[actual later]|r| |r|r] eqn:Erest;cbn [bind_execution] in E;try discriminate.
  constructor.
  - destruct action as [index|index];[exact I|].
    destruct (traced_release_origin _ _ _ _ Ehead) as [thread [wait [Et [Ewait Hrest]]]].
    assert (Hthread:participant_control_invariant P (fun _ _ _=>True) (collective_settings initial) thread).
    { apply (proj1 (Forall_forall _ _) Hviews);eapply nth_error_In;exact Et. }
    destruct Hthread as [context [control [-> Hthread]]];discriminate.
  - eapply IH;[|exact Erest].
    eapply collective_control_invariant_step;[|exact Hviews|exact Ehead].
    intros;exact I.
Qed.

(** Advancing traces retain launch configuration and participant contexts. *)
Theorem advance_trace_configuration : forall schedule initial final events,
  Forall advancing_action schedule -> run_trace schedule initial=Returned (final,events) ->
  collective_settings final=collective_settings initial /\ collective_capabilities final=collective_capabilities initial /\
  collective_publications final=collective_publications initial /\
  map (fun thread=>thread_context (collective_thread thread)) (collective_threads final)=
    map (fun thread=>thread_context (collective_thread thread)) (collective_threads initial).
Proof.
  induction schedule as [|action schedule IH];intros initial final events Hactions E.
  - inversion E;subst;auto.
  - inversion Hactions as [|head tail Hhead Htail];subst head tail;destruct action as [index|index];[|contradiction].
    cbn [run_trace] in E;destruct (traced_action (AdvanceThread index) initial) as [[middle first]|r| |r|r] eqn:Ehead;
      cbn [bind_execution] in E;try discriminate.
    destruct (run_trace schedule middle) as [[actual later]|r| |r|r] eqn:Erest;cbn [bind_execution] in E;try discriminate.
    inversion E;subst actual events.
    pose proof (traced_action_erasure (AdvanceThread index) initial) as Eerase;rewrite Ehead in Eerase.
    assert (Eadvance:advance_collective index initial=Returned middle) by exact (eq_sym Eerase).
    destruct (advance_collective_local _ _ _ Eadvance) as [Es [Ec [Et [Ep Hothers]]]].
    destruct (IH middle final later Htail Erest) as [Hs [Hc [Hp Ht]]];rewrite Hs,Hc,Hp,Ht,Es,Ec,Ep,Et;auto.
Qed.
