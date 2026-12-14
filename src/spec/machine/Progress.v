(** * Maximal modeled executions and progress certificates
    Certificates contain a proved decreasing variant and an enabled action
    for every reachable unfinished state. Finite schedule success is not a certificate. *)
From Stdlib Require Import Lists.List Arith.Wf_nat Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import ThreadStep LaunchContext Interleaving Barrier Trace LaunchCoverage.
Import ListNotations.
Definition collective_finished s : Prop := Forall (fun thread =>
  thread_state (collective_thread thread)=ThreadFinished /\ collective_wait thread=None) (collective_threads s).
Definition collective_finishedb s := forallb (fun thread => thread_finishedb (collective_thread thread) &&
  match collective_wait thread with None => true | _ => false end) (collective_threads s).
Lemma collective_finishedb_spec : forall s, collective_finishedb s=true <-> collective_finished s.
Proof.
  intros. unfold collective_finishedb,collective_finished. rewrite forallb_forall,Forall_forall.
  split;intros H thread Hin;specialize (H thread Hin).
  - apply Bool.andb_true_iff in H as [Hf Hw]. unfold thread_finishedb in Hf.
    destruct (thread_state (collective_thread thread));[discriminate|]. destruct (collective_wait thread);[discriminate|]. auto.
  - destruct H as [Hf Hw]. unfold thread_finishedb. rewrite Hf,Hw. reflexivity.
Qed.
Definition enabled_action s : Prop := exists action next events, traced_action action s=Returned (next,events).
Inductive reachable_collective (initial : barrier_state) : barrier_state -> Prop :=
  | ReachInitial : reachable_collective initial initial
  | ReachAction : forall s next action events,
      reachable_collective initial s -> traced_action action s=Returned (next,events) -> reachable_collective initial next.
Theorem run_trace_reachable : forall initial schedule s next events,
  reachable_collective initial s -> run_trace schedule s=Returned (next,events) -> reachable_collective initial next.
Proof.
  intros initial schedule. induction schedule as [|action rest IH];intros s next events Hr H;cbn in H.
  - inversion H;subst;exact Hr.
  - destruct (traced_action _ _) as [[middle first]|r| |r|r] eqn:E;cbn in H;try discriminate.
    destruct (run_trace rest middle) as [[final later]|r| |r|r] eqn:Et;cbn in H;try discriminate.
    inversion H;subst. eapply IH;[eapply ReachAction;eassumption|exact Et].
Qed.
Record progress_certificate (initial : barrier_state) := {
  progress_variant : barrier_state -> nat;
  progress_enabled : forall s, reachable_collective initial s -> ~collective_finished s -> enabled_action s;
  progress_decreases : forall s action next events,
    reachable_collective initial s -> traced_action action s=Returned (next,events) ->
    (progress_variant next<progress_variant s)%nat;
}.
Theorem run_trace_variant_bound : forall initial (certificate : progress_certificate initial) schedule s next events,
  reachable_collective initial s -> run_trace schedule s=Returned (next,events) ->
  (length schedule+progress_variant initial certificate next<=progress_variant initial certificate s)%nat.
Proof.
  intros initial certificate schedule. induction schedule as [|action rest IH];intros s next events Hr H;cbn in H.
  - inversion H;subst;cbn;lia.
  - destruct (traced_action _ _) as [[middle first]|r| |r|r] eqn:E;cbn in H;try discriminate.
    destruct (run_trace rest middle) as [[final later]|r| |r|r] eqn:Et;cbn in H;try discriminate.
    inversion H;subst. pose proof (progress_decreases initial certificate s action middle first Hr E) as Hdrop.
    pose proof (IH middle next later (ReachAction initial s middle action first Hr E) Et) as Hbound. cbn;lia.
Qed.
Theorem collective_finished_no_action : forall s, collective_finished s -> ~enabled_action s.
Proof.
  intros s Hf [action [next [events Hstep]]].
  pose proof (traced_action_erasure action s) as Ee. rewrite Hstep in Ee.
  assert (Haction : collective_action action s=Returned next) by exact (eq_sym Ee).
  unfold collective_finished in Hf. rewrite Forall_forall in Hf.
  destruct action as [index|index];cbn in Haction.
  - unfold advance_collective in Haction. destruct (nth_error _ _) as [thread|] eqn:E;[|discriminate].
    assert (Hin : In thread (collective_threads s)) by (eapply nth_error_In;exact E).
    specialize (Hf thread Hin). destruct Hf as [Ht Hw].
    unfold step_collective_thread in Haction.
    destruct (check_bound_launch_context _ _ _) as [[]|r| |r|r];cbn in Haction;try discriminate.
    rewrite Ht,Hw in Haction. unfold step_thread in Haction.
    destruct (check_execution_context _ _) as [[]|r| |r|r];cbn in Haction;discriminate.
  - destruct (release_block_guards _ _ _ Haction) as [thread [wait [Ht [Hw _]]]].
    assert (Hin : In thread (collective_threads s)) by (eapply nth_error_In;exact Ht).
    specialize (Hf thread Hin). destruct Hf as [_ Hnone]. congruence.
Qed.
Definition maximal_finite_execution initial schedule next events : Prop :=
  run_trace schedule initial=Returned (next,events) /\ ~enabled_action next.
Theorem maximal_execution_finished : forall initial (certificate : progress_certificate initial) schedule next events,
  maximal_finite_execution initial schedule next events -> collective_finished next.
Proof.
  intros initial certificate schedule next events [Hrun Hmax].
  destruct (collective_finishedb next) eqn:E;[apply collective_finishedb_spec;exact E|].
  exfalso. apply Hmax. apply (progress_enabled initial certificate).
  - eapply run_trace_reachable;[constructor|exact Hrun].
  - intros Hf. apply collective_finishedb_spec in Hf. congruence.
Qed.
Theorem finished_execution_maximal : forall initial schedule next events,
  run_trace schedule initial=Returned (next,events) -> collective_finished next -> maximal_finite_execution initial schedule next events.
Proof. intros. split;[exact H|apply collective_finished_no_action;exact H0]. Qed.
Theorem progress_complete_run_exists : forall initial (certificate : progress_certificate initial) s,
  reachable_collective initial s -> exists schedule next events,
    run_trace schedule s=Returned (next,events) /\ collective_finished next /\
    (length schedule<=progress_variant initial certificate s)%nat.
Proof.
  intros initial certificate.
  assert (Hbounded : forall bound s, (progress_variant initial certificate s<=bound)%nat -> reachable_collective initial s ->
    exists schedule next events, run_trace schedule s=Returned (next,events) /\ collective_finished next /\
      (length schedule<=progress_variant initial certificate s)%nat).
  { induction bound as [|bound IH];intros s Hbound Hr.
    - destruct (collective_finishedb s) eqn:Ef.
      + exists [],s,[]. split;[reflexivity|]. split;[apply collective_finishedb_spec;exact Ef|cbn;lia].
      + assert (Hunfinished : ~collective_finished s) by (intros H;apply collective_finishedb_spec in H;congruence).
        destruct (progress_enabled initial certificate s Hr Hunfinished) as [action [next [events Hstep]]].
        pose proof (progress_decreases initial certificate s action next events Hr Hstep). lia.
    - destruct (collective_finishedb s) eqn:Ef.
      + exists [],s,[]. split;[reflexivity|]. split;[apply collective_finishedb_spec;exact Ef|cbn;lia].
      + assert (Hunfinished : ~collective_finished s) by (intros H;apply collective_finishedb_spec in H;congruence).
        destruct (progress_enabled initial certificate s Hr Hunfinished) as [action [after [first Hstep]]].
        pose proof (progress_decreases initial certificate s action after first Hr Hstep) as Hdrop.
        destruct (IH after ltac:(lia) (ReachAction initial s after action first Hr Hstep)) as [rest [next [later [Hrun [Hf Hlength]]]]].
        exists (action::rest),next,(first++later). split;[cbn;rewrite Hstep;cbn;rewrite Hrun;reflexivity|]. split;[exact Hf|cbn;lia]. }
  intros s Hr. apply (Hbounded (progress_variant initial certificate s) s);[lia|exact Hr].
Qed.
Theorem maximal_execution_preserves_full_grid : forall initial (certificate : progress_certificate initial) schedule next events,
  launch_pool_complete initial -> maximal_finite_execution initial schedule next events ->
  launch_pool_complete next /\ collective_finished next.
Proof.
  intros. split;[eapply run_trace_preserves_full_launch;[exact H|exact (proj1 H0)]|exact (maximal_execution_finished initial certificate schedule next events H0)].
Qed.
Definition infinite_execution initial (states : nat->barrier_state) (actions : nat->barrier_action)
  (events : nat->list machine_event) : Prop := states 0%nat=initial /\
  forall n, traced_action (actions n) (states n)=Returned (states (S n),events n).
Theorem infinite_execution_reachable : forall initial states actions events,
  infinite_execution initial states actions events -> forall n, reachable_collective initial (states n).
Proof.
  intros initial states actions events [Hinitial Hsteps] n. induction n;[rewrite Hinitial;constructor|].
  eapply ReachAction;[exact IHn|apply Hsteps].
Qed.
Theorem progress_no_infinite_execution : forall initial (certificate : progress_certificate initial) states actions events,
  ~infinite_execution initial states actions events.
Proof.
  intros initial certificate states actions events Hrun.
  assert (Hbound : forall n, (progress_variant initial certificate (states n)+n<=progress_variant initial certificate initial)%nat).
  { intros n. induction n as [|n IH];[rewrite (proj1 Hrun);lia|].
    pose proof (progress_decreases initial certificate (states n) (actions n) (states (S n)) (events n)
      (infinite_execution_reachable _ _ _ _ Hrun n) ((proj2 Hrun) n)) as Hd. lia. }
  specialize (Hbound (S (progress_variant initial certificate initial))). lia.
Qed.
Theorem reachable_preserves_full_launch : forall initial s,
  launch_pool_complete initial -> reachable_collective initial s -> launch_pool_complete s.
Proof.
  intros initial s Hlaunch Hr. induction Hr;[exact Hlaunch|].
  eapply collective_action_preserves_full_launch;[exact IHHr|].
  pose proof (traced_action_erasure action s) as Ee. rewrite H in Ee. exact (eq_sym Ee).
Qed.
Definition stuttering_execution initial (states : nat->barrier_state) (choices : nat->option barrier_action)
  (events : nat->list machine_event) : Prop := states 0%nat=initial /\ forall n,
  match choices n with
  | Some action => traced_action action (states n)=Returned (states (S n),events n)
  | None => states (S n)=states n /\ events n=[] end.
Definition transition_fair (states : nat->barrier_state) (choices : nat->option barrier_action) : Prop := forall n,
  ~collective_finished (states n) -> exists k, (n<=k)%nat /\ choices k<>None.
Theorem stuttering_execution_reachable : forall initial states choices events,
  stuttering_execution initial states choices events -> forall n, reachable_collective initial (states n).
Proof.
  intros initial states choices events [Hinitial Hsteps] n. induction n;[rewrite Hinitial;constructor|].
  specialize (Hsteps n). destruct (choices n) as [action|].
  - eapply ReachAction;[exact IHn|exact Hsteps].
  - rewrite (proj1 Hsteps). exact IHn.
Qed.
Theorem stuttering_variant_nonincreasing : forall initial (certificate : progress_certificate initial) states choices events,
  stuttering_execution initial states choices events -> forall n,
  (progress_variant initial certificate (states (S n))<=progress_variant initial certificate (states n))%nat.
Proof.
  intros initial certificate states choices events Hrun n. pose proof ((proj2 Hrun) n) as Hstep.
  destruct (choices n) as [action|] eqn:E.
  - pose proof (progress_decreases initial certificate (states n) action (states (S n)) (events n)
      (stuttering_execution_reachable _ _ _ _ Hrun n) Hstep). lia.
  - rewrite (proj1 Hstep). lia.
Qed.
Theorem stuttering_variant_monotone : forall initial (certificate : progress_certificate initial) states choices events,
  stuttering_execution initial states choices events -> forall n k, (n<=k)%nat ->
  (progress_variant initial certificate (states k)<=progress_variant initial certificate (states n))%nat.
Proof.
  intros initial certificate states choices events Hrun n k Hle. induction Hle;[lia|].
  pose proof (stuttering_variant_nonincreasing _ certificate _ _ _ Hrun m). lia.
Qed.
Theorem fair_stuttering_execution_finishes : forall initial (certificate : progress_certificate initial) states choices events,
  stuttering_execution initial states choices events -> transition_fair states choices ->
  forall n, exists k, (n<=k)%nat /\ collective_finished (states k).
Proof.
  intros initial certificate states choices events Hrun Hfair.
  assert (Hrank : forall bound n, progress_variant initial certificate (states n)=bound ->
    exists k, (n<=k)%nat /\ collective_finished (states k)).
  { induction bound as [bound IH] using lt_wf_ind. intros n Erank.
    destruct (collective_finishedb (states n)) eqn:Ef.
    - exists n. split;[lia|apply collective_finishedb_spec;exact Ef].
    - assert (Hunfinished : ~collective_finished (states n)) by (intros H;apply collective_finishedb_spec in H;congruence).
      destruct (Hfair n Hunfinished) as [k [Hnk Hchosen]].
      pose proof ((proj2 Hrun) k) as Hstep. destruct (choices k) as [action|] eqn:Ec;[|contradiction].
      pose proof (progress_decreases initial certificate (states k) action (states (S k)) (events k)
        (stuttering_execution_reachable _ _ _ _ Hrun k) Hstep) as Hdrop.
      pose proof (stuttering_variant_monotone _ certificate _ _ _ Hrun n k Hnk) as Hmonotone.
      destruct (IH (progress_variant initial certificate (states (S k))) ltac:(lia) (S k) eq_refl) as [last [Hlast Hfinished]].
      exists last. split;[lia|exact Hfinished]. }
  intros n. apply (Hrank (progress_variant initial certificate (states n)) n). reflexivity.
Qed.
Theorem fair_stuttering_execution_complete_grid : forall initial (certificate : progress_certificate initial) states choices events,
  launch_pool_complete initial -> stuttering_execution initial states choices events -> transition_fair states choices ->
  exists k, launch_pool_complete (states k) /\ collective_finished (states k).
Proof.
  intros. destruct (fair_stuttering_execution_finishes _ certificate _ _ _ H0 H1 0%nat) as [k [_ Hf]].
  exists k. split;[eapply reachable_preserves_full_launch;[exact H|eapply stuttering_execution_reachable;exact H0]|exact Hf].
Qed.
