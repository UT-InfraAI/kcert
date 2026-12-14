(** * Lift a barrier-free thread execution into an arbitrary collective pool.
    Other participant controls and publications retain their exact values. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace
  FixedViews SingleThread OperationalCommutation.
From Kcert.Spec.target Require Import Launch.
Import ListNotations.

Lemma replace_collective_same : forall threads index thread,
  nth_error threads index=Some thread -> replace_collective index thread threads=threads.
Proof. induction threads as [|head rest IH];intros [|index] thread E;cbn in E;try discriminate.
  - inversion E;reflexivity.
  - cbn;rewrite (IH index thread E);reflexivity. Qed.
Lemma replace_collective_lookup : forall threads index old next,
  nth_error threads index=Some old -> nth_error (replace_collective index next threads) index=Some next.
Proof. induction threads as [|head rest IH];intros [|index] old next E;cbn in E;try discriminate;cbn;[reflexivity|eapply IH;exact E]. Qed.
Lemma replace_collective_overwrite : forall threads index first second,
  replace_collective index second (replace_collective index first threads)=replace_collective index second threads.
Proof. induction threads as [|head rest IH];intros [|index] first second;cbn;try reflexivity;rewrite IH;reflexivity. Qed.
Lemma with_collective_same : forall state,
  with_collective state (collective_threads state) (collective_memory state) (collective_publications state)=state.
Proof. intros [];reflexivity. Qed.

Theorem thread_execution_collective_embed : forall settings capabilities context control memory final final_memory,
  thread_execution (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context) control memory final final_memory ->
  forall P,check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
  control_views P control -> forall state index,
  collective_settings state=settings -> collective_capabilities state=capabilities -> collective_memory state=memory ->
  nth_error (collective_threads state) index=Some (single_thread context control) ->
  exists schedule events,run_trace schedule state=Returned
    (with_collective state (replace_collective index (single_thread context final) (collective_threads state))
      final_memory (collective_publications state),events).
Proof.
  intros settings capabilities context control memory final final_memory Hrun;induction Hrun;
    intros P Hcontext Hviews state index Es Ec Em Et.
  - exists [],[];cbn [run_trace];rewrite (replace_collective_same _ _ _ Et),<-Em,with_collective_same;reflexivity.
  - assert (Hmiddle:control_views P middle) by (eapply step_thread_views;[exact Hviews|exact H]).
    destruct (step_thread_access_exists _ _ _ _ _ _ _ H) as [observation Eobservation].
    assert (Estep:step_collective_thread settings capabilities (single_thread context control) memory=
      Returned (single_thread context middle,next_memory)).
    { rewrite (fixed_views_collective_step P settings capabilities context control memory Hcontext Hviews),H;reflexivity. }
    assert (Eadvance:traced_action (AdvanceThread index) state=Returned
      (with_collective state (replace_collective index (single_thread context middle) (collective_threads state))
        next_memory (collective_publications state),observation_events observation)).
    { apply traced_advance_construct with (thread:=single_thread context control);[exact Et| |].
      - rewrite Es,Ec,Em;exact Estep.
      - unfold collective_access;rewrite Es,Em;exact Eobservation. }
    destruct (IHHrun P Hcontext Hmiddle
      (with_collective state (replace_collective index (single_thread context middle) (collective_threads state))
        next_memory (collective_publications state)) index)
      as [schedule [events Erest]];try assumption;try reflexivity.
    + eapply replace_collective_lookup;exact Et.
    + exists (AdvanceThread index::schedule),(observation_events observation++events).
      cbn [run_trace];rewrite Eadvance;cbn [bind_execution];rewrite Erest;cbn [bind_execution].
      cbn [with_collective collective_threads collective_publications];rewrite replace_collective_overwrite;reflexivity.
Qed.
