(** * Schedules of a 2-CTA cluster launch over the epoch monitor (KCert #1702 Part 2, Q2 option a)

    A 2-CTA cluster is one [epoch_state] with doubled ids (D1; analyses/staged/ClusterShift.v). Its schedules are the
    one-CTA ones ([bridge_ready], PtxEpochSched.v) with one more condition, on the landing of a TMA:
    [CReadyTma] asks [0 < mb_pending_tx], so a landing is listed only once its bytes are expected. The one-CTA machine
    is unchanged (user review 001, Q2: no debt counter in [ActMbarTmaComplete]).

    Why the listing is faithful (the commutation argument, recorded for H2 [ptx_tma_multicast_tx]). On the device, the
    peer leg of CTA X's multicast can land on CTA Y's full mbarrier before Y's producer runs its [expect_tx] (the
    ring's first generation does this: both producers pass their empty waits at once). The early bytes are held by
    the phase's pending arrival: the phase cannot complete before the [expect_tx] (TmaMulticast.v, [mc_completes]).
    Between the issue and that [expect_tx] the target slots are [OwnerTma] (no generic, [cp.async], [wgmma] or bulk
    access of them is accepted) and the mbarrier's phase does not advance, so no action between the two observes
    whether the bytes have landed. Moving the landing to just after the [expect_tx] therefore gives a schedule with the
    same accesses and the same observations. That the device behaves this way is part of the PROPOSED premise H2
    (PtxClusterPremises.v); this file only defines the schedules.

    Two properties of a launch:
    - [cluster_safe]: no cluster schedule reaches a [StepErr] move (as [bridge_safe]);
    - [cluster_ends_quiet]: every maximal cluster schedule (no ready move steps) has every list done and no TMA in
      flight ([tma_quiet]). Because [CReadyTma] can hold a landing back, a launch whose [expect_tx] totals do not
      match its legs could leave a token that never lands; this property is the token balance that rules it out.
      An exhaustive search gives evidence for both on the prototype ring (analyses/staged/ClusterRingExamples.v,
      [ring_cluster_evidence]: no StepErr, no dead state, every terminal state quiet). It is computed evidence, not
      a theorem.

    Definitions and proofs only; no hardware hypothesis, no axiom. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched.
Import ListNotations.

Inductive cluster_ready (st : epoch_state) (p : role_progs) : epoch_action -> role_progs -> Prop :=
| CReadyRole : forall r a rest, p r = a :: rest -> act_role a = Some r -> cluster_ready st p a (set_prog p r rest)
| CReadyBar : forall b ps n, ps <> [] -> (forall r, In r ps -> exists rest, p r = ActBarSync b ps n :: rest) ->
    cluster_ready st p (ActBarSync b ps n) (pass_barrier p ps)
| CReadyCluster : forall ps n, ps <> [] -> (forall r, In r ps -> exists rest, p r = ActClusterSync ps n :: rest) ->
    cluster_ready st p (ActClusterSync ps n) (pass_barrier p ps)
(* a TMA lands only once its bytes are expected: an early multicast leg is listed after the peer's [expect_tx] *)
| CReadyTma : forall m mb, es_mbars st m = Some mb -> mb_completed_tmas mb < mb_issued_tmas mb -> 0 < mb_pending_tx mb ->
    cluster_ready st p (ActMbarTmaComplete m) p.

Inductive cluster_sched : epoch_state -> role_progs -> list epoch_action -> epoch_state -> role_progs -> Prop :=
| CSchedNil : forall st p, cluster_sched st p [] st p
| CSchedCons : forall st p a st1 p1 acts st2 p2,
    cluster_ready st p a p1 -> epoch_step st a = Some st1 -> cluster_sched st1 p1 acts st2 p2 ->
    cluster_sched st p (a :: acts) st2 p2.

Definition cluster_safe (st0 : epoch_state) (p0 : role_progs) : Prop :=
  forall acts st p a p', cluster_sched st0 p0 acts st p -> cluster_ready st p a p' -> epoch_step_outcome st a <> StepErr.

(** No ready move steps. *)
Definition cluster_maximal (st : epoch_state) (p : role_progs) : Prop :=
  forall a p', cluster_ready st p a p' -> epoch_step st a = None.
Definition cluster_ends_quiet (st0 : epoch_state) (p0 : role_progs) : Prop :=
  forall acts st p, cluster_sched st0 p0 acts st p -> cluster_maximal st p -> (forall r, p r = []) /\ tma_quiet st = true.

(** [cluster_ready] is [bridge_ready] restricted: every cluster schedule is a bridge schedule. *)
Lemma cluster_ready_bridge : forall st p a p', cluster_ready st p a p' -> bridge_ready st p a p'.
Proof. intros st p a p' H. destruct H; [eapply ReadyRole|eapply ReadyBar|eapply ReadyCluster|eapply ReadyTma]; eauto. Qed.
Lemma cluster_sched_bridge : forall st p acts st' p', cluster_sched st p acts st' p' -> bridge_sched st p acts st' p'.
Proof. induction 1; econstructor; eauto using cluster_ready_bridge. Qed.
Lemma bridge_safe_cluster_safe : forall st p, bridge_safe st p -> cluster_safe st p.
Proof. intros st p H acts st1 p1 a p' S R. eapply H; eauto using cluster_sched_bridge, cluster_ready_bridge. Qed.
