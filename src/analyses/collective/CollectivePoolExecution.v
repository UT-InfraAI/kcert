(** * Exact memory-preserving execution of a finite participant pool.
    Prefix setup and final returns retain other controls and publications. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace FixedViews SingleThread.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import collective.CollectiveThreadExecution.
Import ListNotations.

Lemma replace_collective_at_prefix : forall prefix old following next,
  replace_collective (length prefix) next (prefix++old::following)=prefix++next::following.
Proof. induction prefix as [|head rest IH];intros;cbn;[reflexivity|rewrite IH;reflexivity]. Qed.
Lemma nth_error_at_prefix : forall (A:Type) (prefix:list A) old following,
  nth_error (prefix++old::following) (length prefix)=Some old.
Proof. intros;rewrite nth_error_app2 by lia;rewrite Nat.sub_diag;reflexivity. Qed.
Lemma with_collective_overwrite : forall state first memory publications second final public_final,
  with_collective (with_collective state first memory publications) second final public_final=
    with_collective state second final public_final.
Proof. intros [];reflexivity. Qed.

Lemma nodup_nth_error_unique : forall (A:Type) (values:list A) first second value,
  NoDup values -> nth_error values first=Some value -> nth_error values second=Some value -> first=second.
Proof.
  intros A values first second value Hdup;revert first second value;induction Hdup as [|head rest Hnot Hdup IH];
    intros [|first] [|second] value Ea Eb;cbn in Ea,Eb;try discriminate;try reflexivity.
  - inversion Ea;subst;exfalso;apply Hnot;eapply nth_error_In;exact Eb.
  - inversion Eb;subst;exfalso;apply Hnot;eapply nth_error_In;exact Ea.
  - f_equal;eapply IH;eassumption.
Qed.
Lemma replace_collective_map_same : forall (A:Type) (f:barrier_thread->A) threads index old next,
  nth_error threads index=Some old -> f old=f next -> map f (replace_collective index next threads)=map f threads.
Proof.
  intros A f threads;induction threads as [|head rest IH];intros [|index] old next E Ef;cbn in E;try discriminate.
  - inversion E;subst;cbn;rewrite Ef;reflexivity.
  - cbn;rewrite (IH index old next E Ef);reflexivity.
Qed.
Lemma nth_error_replace_cases : forall threads index next position thread,
  nth_error (replace_collective index next threads) position=Some thread ->
  (position=index /\ thread=next) \/ (position<>index /\ nth_error threads position=Some thread).
Proof.
  induction threads as [|head rest IH];intros [|index] next [|position] thread E;cbn in E;try discriminate.
  - inversion E;subst;left;auto.
  - right;split;[lia|exact E].
  - right;split;[lia|exact E].
  - destruct (IH index next position thread E) as [[Hp Ht]|[Hp Ht]];[left|right];split;auto;lia.
Qed.
Lemma Forall_nth_error : forall (A:Type) (P:A->Prop) values,
  (forall index value,nth_error values index=Some value -> P value) -> Forall P values.
Proof.
  intros A P values;induction values as [|head rest IH];intros H;constructor.
  - apply (H 0 head);reflexivity.
  - apply IH;intros index value E;apply (H (S index) value);exact E.
Qed.
Lemma replace_collective_Forall_except : forall threads index next (P:barrier_thread->Prop),
  P next -> (forall position thread,position<>index -> nth_error threads position=Some thread -> P thread) ->
  Forall P (replace_collective index next threads).
Proof.
  intros threads index next P Hnext Hothers;apply Forall_nth_error;intros position thread E.
  destruct (nth_error_replace_cases _ _ _ _ _ E) as [[Hp ->]|[Hp Ht]];[exact Hnext|eapply Hothers;eassumption].
Qed.

Lemma finite_participant_choices : forall (A:Type) (owner:barrier_thread->A) (R:barrier_thread->barrier_thread->Prop)
    (P:barrier_thread->Prop) first,
  (forall old,In old first -> exists next,R old next /\ P next /\ owner old=owner next) ->
  exists second,Forall2 R first second /\ Forall P second /\ map owner first=map owner second.
Proof.
  intros A owner R P first;induction first as [|old rest IH];intros H.
  - exists [];split;[constructor|];split;[constructor|reflexivity].
  - destruct (H old (or_introl eq_refl)) as [next [Hr [Hp He]]].
    destruct (IH ltac:(intros thread Hin;apply H;right;exact Hin)) as [following [Hfollowing [Hproperties Howners]]].
    exists (next::following);split;[constructor;assumption|];split;[constructor;assumption|cbn;rewrite He,Howners;reflexivity].
Qed.

Definition memory_preserving_participant settings memory (P:memref_descriptor->Prop) old next :=
  exists context control final,old=single_thread context control /\ next=single_thread context final /\
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\
    control_views P control /\ thread_execution (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) context) control memory final memory.
Theorem collective_pool_memory_preserving : forall settings memory P first second,
  Forall2 (memory_preserving_participant settings memory P) first second -> forall state prefix suffix,
  collective_settings state=settings -> collective_memory state=memory ->
  collective_threads state=prefix++first++suffix ->
  exists schedule events,run_trace schedule state=Returned
    (with_collective state (prefix++second++suffix) memory (collective_publications state),events).
Proof.
  intros settings memory P first second H;induction H as [|old next first second Hhead Htail IH];
    intros state prefix suffix Es Em Et.
  - exists [],[];cbn [run_trace];rewrite <-Et,<-Em,with_collective_same;reflexivity.
  - destruct Hhead as [context [control [final [-> [-> [Hcontext [Hviews Hrun]]]]]]].
    assert (Ehead:nth_error (collective_threads state) (length prefix)=Some (single_thread context control)).
    { rewrite Et;apply nth_error_at_prefix. }
    destruct (thread_execution_collective_embed settings (collective_capabilities state) context control memory final memory
      Hrun P Hcontext Hviews state (length prefix) Es (eq_refl _) Em Ehead) as [head_schedule [head_events Ehead_run]].
    cbn [app] in Et;rewrite Et,replace_collective_at_prefix in Ehead_run.
    set (middle:=with_collective state (prefix++single_thread context final::first++suffix) memory (collective_publications state)).
    assert (Emiddle:run_trace head_schedule state=Returned (middle,head_events)) by exact Ehead_run.
    destruct (IH middle (prefix++[single_thread context final]) suffix) as [tail_schedule [tail_events Etail_run]].
    + cbn [middle with_collective collective_settings];exact Es.
    + reflexivity.
    + cbn [middle with_collective collective_threads];rewrite <-app_assoc;reflexivity.
    + exists (head_schedule++tail_schedule),(head_events++tail_events).
      rewrite run_trace_append,Emiddle;cbn [bind_execution];rewrite Etail_run;cbn [bind_execution].
      unfold middle;cbn [with_collective collective_publications];rewrite <-app_assoc;reflexivity.
Qed.
