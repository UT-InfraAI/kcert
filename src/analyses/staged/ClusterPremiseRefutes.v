(** * #1702 Part 2: devices that refute the cluster bridge premises H4 and H5 (KCert #1702, user review 008 item 3)

    H4 ([ptx_epoch_bridge_cluster]) and H5 ([ptx_remote_release_cta]) are stated in spec/target/PtxClusterPremises.v.
    Both are satisfied by one flat memory ([plain_cluster_device]). This file shows that neither is vacuous: a device
    whose execution of an accepted, settled 2-CTA launch reads a word other than the assigned one satisfies neither.

    The launch ([mc_ls], one role of 128 threads per CTA): CTA 1 issues a TMA multicast whose peer leg writes CTA 0's
    slot 0 and signals CTA 0's full mbarrier; CTA 0 expects the bytes, waits on its mbarrier and reads the slot with
    [ld.shared]. The bad execution ([mc_run false]) returns a word that is not the delivered one (the cluster analogue
    of [early_tma_read_refutes], PtxEpochBridge.v). It violates the clause [(SrcTma, RdGeneric)], which H4 asserts at
    [.release.cluster] and H5 at [.release.cta].

    The launch's hypotheses are discharged by proofs:
    - [cluster_wf] by the boolean check [cluster_wfb];
    - [cluster_settled] for both lists by computation;
    - [cluster_safe] by [cexplore_safe]: an exhaustive search of every cluster schedule, proved sound here. Its
      completeness lemma [cmoves_complete] says every [cluster_ready] move is listed by [cmoves true]
      (ClusterRingProto.v), given the invariant [ids_ok] that every live mbarrier is in [es_mbar_ids];
    - the schedule of the trace by the [cluster_ready] constructors.

    Definitions and proofs only; no hardware hypothesis, no axiom. *)
From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge PtxClusterSched PtxClusterWf
  PtxClusterPhases PtxClusterPremises.
From Kcert.Analyses.staged Require Import MbarPhaseSound ClusterRingProto.
Import ListNotations.

(** ** Every live mbarrier is listed *)
Definition ids_ok (st : epoch_state) : Prop := forall m mb, es_mbars st m = Some mb -> In m (es_mbar_ids st).

Lemma ids_init : forall n s th, ids_ok (init_epoch_state n s th).
Proof. intros n s th m mb H. discriminate H. Qed.

Lemma ids_live : forall st st' m mb, mview st' m = mview st m -> es_mbars st' m = Some mb -> exists mb0, es_mbars st m = Some mb0.
Proof.
  intros st st' m mb E H. unfold mview in E. rewrite H in E. destruct (es_mbars st m) as [mb0|]; [eauto|discriminate E].
Qed.

Lemma ids_step : forall st a st', ids_ok st -> epoch_step st a = Some st' -> ids_ok st'.
Proof.
  intros st a st' I S. pose proof (epoch_step_view _ _ _ S) as V.
  assert (Keep : forall m0, (forall m', m' <> m0 -> mview st' m' = mview st m') ->
            es_mbar_ids st' = nat_list_add m0 (es_mbar_ids st) -> ids_ok st').
  { intros m0 K E m mb H. rewrite E. destruct (Nat.eq_dec m m0) as [->|N]; [apply nat_list_add_in_self|].
    apply nat_list_add_in_old. destruct (ids_live _ _ _ _ (K m N) H) as [mb0 H0]. exact (I _ _ H0). }
  assert (Same : (forall m', mview st' m' = mview st m') -> es_mbar_ids st' = es_mbar_ids st -> ids_ok st').
  { intros K E m mb H. rewrite E. destruct (ids_live _ _ _ _ (K m) H) as [mb0 H0]. exact (I _ _ H0). }
  destruct a; cbn [step_view] in V;
    first [ destruct V as [[K E] _]; exact (Keep _ K E)
          | destruct V as [_ [K E]]; exact (Same K E)
          | destruct V as [K E]; exact (Same K E) ].
Qed.

(** ** [cmoves true] lists every cluster-ready move *)
Lemma nth_some_lt : forall (ls : list (list epoch_action)) r a rest, nth r ls [] = a :: rest -> r < length ls.
Proof.
  intros ls r a rest E. destruct (Nat.lt_ge_cases r (length ls)) as [L|L]; [exact L|].
  rewrite nth_overflow in E by exact L. discriminate E.
Qed.

Lemma cmoves_complete : forall st ls a p', ids_ok st -> cluster_ready st (progs_of_lists ls) a p' ->
  exists ls', In (a, ls') (cmoves true st ls) /\ forall r, p' r = progs_of_lists ls' r.
Proof.
  intros st ls a p' I R. unfold cmoves.
  destruct R as [r a rest Hr Ha | b ps n Ne Hps | ps n Ne Hps | m mb M Lt Pt].
  - exists (drop_heads [r] ls). split.
    + apply in_or_app. left. apply in_flat_map. exists r. split; [apply in_seq; pose proof (nth_some_lt _ _ _ _ Hr); lia|].
      unfold progs_of_lists in Hr. rewrite Hr.
      destruct a; cbn [act_role] in Ha; try discriminate Ha; injection Ha as ->; cbn -[drop_heads]; rewrite Nat.eqb_refl; left; reflexivity.
    + intros q. unfold set_prog, progs_of_lists. rewrite nth_drop. unfold nat_in_list. cbn [existsb].
      rewrite Bool.orb_false_r. destruct (q =? r) eqn:Q; [apply Nat.eqb_eq in Q; subst q; unfold progs_of_lists in Hr; rewrite Hr|]; reflexivity.
  - destruct ps as [|r0 ps']; [congruence|]. destruct (Hps r0 (or_introl eq_refl)) as [rest Hr].
    exists (drop_heads (r0 :: ps') ls). split.
    + apply in_or_app. left. apply in_flat_map. exists r0. split; [apply in_seq; pose proof (nth_some_lt _ _ _ _ Hr); lia|].
      unfold progs_of_lists in Hr. rewrite Hr.
      assert (C : forallb (fun q => at_bar b n (r0 :: ps') (nth q ls [])) (r0 :: ps') = true).
      { apply forallb_forall. intros q Q. destruct (Hps q Q) as [x Ex]. unfold progs_of_lists in Ex. rewrite Ex.
        unfold at_bar. rewrite !Nat.eqb_refl. destruct (list_eq_dec Nat.eq_dec _ _) as [_|N]; [reflexivity|congruence]. }
      cbn [negb is_nil hd]. rewrite Nat.eqb_refl, C. left. reflexivity.
    + intros q. unfold pass_barrier, progs_of_lists. rewrite nth_drop. reflexivity.
  - destruct ps as [|r0 ps']; [congruence|]. destruct (Hps r0 (or_introl eq_refl)) as [rest Hr].
    exists (drop_heads (r0 :: ps') ls). split.
    + apply in_or_app. left. apply in_flat_map. exists r0. split; [apply in_seq; pose proof (nth_some_lt _ _ _ _ Hr); lia|].
      unfold progs_of_lists in Hr. rewrite Hr.
      assert (C : forallb (fun q => at_cs n (r0 :: ps') (nth q ls [])) (r0 :: ps') = true).
      { apply forallb_forall. intros q Q. destruct (Hps q Q) as [x Ex]. unfold progs_of_lists in Ex. rewrite Ex.
        unfold at_cs. rewrite !Nat.eqb_refl. destruct (list_eq_dec Nat.eq_dec _ _) as [_|N]; [reflexivity|congruence]. }
      cbn [negb is_nil hd]. rewrite Nat.eqb_refl, C. left. reflexivity.
    + intros q. unfold pass_barrier, progs_of_lists. rewrite nth_drop. reflexivity.
  - exists ls. split; [|reflexivity]. apply in_or_app. right. apply in_flat_map. exists m. split; [exact (I _ _ M)|].
    rewrite M. apply Nat.ltb_lt in Lt, Pt. rewrite Lt, Pt. left. reflexivity.
Qed.

(** ** An exhaustive search of the cluster schedules *)
(** Every listed move steps without [StepErr], and the search goes on from every state it steps to. *)
Fixpoint cexplore (fuel : nat) (st : epoch_state) (ls : list (list epoch_action)) : bool :=
  match fuel with
  | 0 => false
  | S f => forallb (fun x => negb (is_err (epoch_step_outcome st (fst x))) &&
             match epoch_step st (fst x) with Some st' => cexplore f st' (snd x) | None => true end) (cmoves true st ls)
  end.

Lemma cexplore_reach : forall st p acts st1 p1, cluster_sched st p acts st1 p1 ->
  forall fuel ls, (forall r, p r = progs_of_lists ls r) -> ids_ok st -> cexplore fuel st ls = true ->
  exists fuel' ls1, (forall r, p1 r = progs_of_lists ls1 r) /\ ids_ok st1 /\ cexplore fuel' st1 ls1 = true.
Proof.
  induction 1 as [st p|st p a st1 p1 acts st2 p2 R S K IH]; intros fuel ls E I C; [exists fuel, ls; auto|].
  destruct (cready_ext _ _ _ _ _ R E) as (q1 & R1 & E1). destruct (cmoves_complete _ _ _ _ I R1) as (ls' & In' & E2).
  destruct fuel as [|f]; [discriminate C|]. cbn [cexplore] in C. rewrite forallb_forall in C.
  specialize (C _ In'). cbn [fst snd] in C. rewrite S in C. apply andb_prop in C as [_ C].
  apply (IH f ls'); [intros r; rewrite E1; apply E2|exact (ids_step _ _ _ I S)|exact C].
Qed.

Theorem cexplore_safe : forall fuel st ls, ids_ok st -> cexplore fuel st ls = true -> cluster_safe st (progs_of_lists ls).
Proof.
  intros fuel st ls I C acts st1 p1 a p' K R.
  destruct (cexplore_reach _ _ _ _ _ K fuel ls (fun _ => eq_refl) I C) as (f & ls1 & E & I1 & C1).
  destruct (cready_ext _ _ _ _ _ R E) as (q & Rq & _). destruct (cmoves_complete _ _ _ _ I1 Rq) as (ls' & In' & _).
  destruct f as [|f]; [discriminate C1|]. cbn [cexplore] in C1. rewrite forallb_forall in C1.
  specialize (C1 _ In'). cbn [fst] in C1. apply andb_prop in C1 as [N _]. intros Er. rewrite Er in N. discriminate N.
Qed.

(** ** The launch: a multicast leg into CTA 0, read there with [ld.shared] *)
Definition mc_L : clayout := mk_clayout 1 1 1 1 256.
Definition mc_th : role_id -> nat := fun _ => 128.
Definition mc_cs : epoch_action := PtxClusterWf.csync mc_L.
(** CTA 0 (role 0, slot 0, mbarrier 0): expects one token, waits, reads. *)
Definition mc_cons : list epoch_action :=
  [ActMbarInit 0 0 1; ActFenceMbarInit 0; mc_cs; ActMbarExpectTx 0 0 1 true; ActBarSync 0 [0] 128;
   ActMbarTryWait 0 0 false false; ActGenericRead 0 0; mc_cs].
(** CTA 1 (role 1, slot 1, mbarrier 1): its own leg, then the peer leg on CTA 0's slot 0 and mbarrier 0. *)
Definition mc_prod : list epoch_action :=
  [ActMbarInit 1 1 1; ActFenceMbarInit 1; mc_cs; ActMbarExpectTx 1 1 1 true; ActMbarTmaIssue 1 1 [1];
   ActMbarTmaIssue 1 0 [0]; ActBarSync 1 [1] 128; ActMbarTryWait 1 1 false false; mc_cs].
Definition mc_ls : list (list epoch_action) := [mc_cons; mc_prod].
Definition mc_st : epoch_state := cluster_init mc_L mc_th.

(** The execution: both legs land, CTA 0 waits and reads the word [v] (the delivered word is [true]). *)
Definition mc_run (v : bool) : list (hw_event bool) :=
  [ev_do (ActMbarInit 0 0 1); ev_do (ActFenceMbarInit 0); ev_do (ActMbarInit 1 1 1); ev_do (ActFenceMbarInit 1);
   ev_do mc_cs; ev_do (ActMbarExpectTx 0 0 1 true); ev_do (ActMbarExpectTx 1 1 1 true);
   ev_put (ActMbarTmaIssue 1 1 [1]); ev_put (ActMbarTmaIssue 1 0 [0]);
   ev_do (ActMbarTmaComplete 1); ev_do (ActMbarTmaComplete 0);
   ev_do (ActBarSync 0 [0] 128); ev_do (ActBarSync 1 [1] 128);
   ev_do (ActMbarTryWait 0 0 false false); ev_do (ActMbarTryWait 1 1 false false);
   ev_got (ActGenericRead 0 0) v; ev_do mc_cs].

Lemma mc_len : length mc_ls = 2 * cl_n mc_L.
Proof. reflexivity. Qed.
Lemma mc_wf : cluster_wf mc_L mc_ls.
Proof. apply cluster_wf_reflect. vm_compute. reflexivity. Qed.
Lemma mc_settled : forall r, r < 2 * cl_n mc_L -> cluster_settled (cl_progs mc_ls r).
Proof. intros [|[|r]] H; [vm_compute; discriminate|vm_compute; discriminate|cbn in H; lia]. Qed.
Lemma mc_safe : cluster_safe mc_st (cl_progs mc_ls).
Proof. apply (cexplore_safe 32 mc_st mc_ls (ids_init _ _ _)). vm_compute. reflexivity. Qed.
Lemma mc_sched : forall v, exists st' p', cluster_sched mc_st (cl_progs mc_ls) (map ev_act (mc_run v)) st' p'.
Proof.
  intros v. do 2 eexists. cbn [map ev_act mc_run ev_do ev_put ev_got].
  repeat (eapply CSchedCons;
    [ first [ eapply (CReadyRole _ _ 0); reflexivity
            | eapply (CReadyRole _ _ 1); reflexivity
            | apply CReadyBar; [discriminate|]; intros r [<-|[]]; eexists; reflexivity
            | apply CReadyCluster; [discriminate|]; intros r [<-|[<-|[]]]; eexists; reflexivity
            | eapply CReadyTma; [reflexivity|apply Nat.ltb_lt; reflexivity|apply Nat.ltb_lt; reflexivity] ]
    | vm_compute; reflexivity | ]).
  apply CSchedNil.
Qed.

(** The clause [(SrcTma, RdGeneric)] fails on the bad execution. *)
Lemma mc_bad : ~ trace_observes (SrcTma, RdGeneric) mc_st assigned0 (mc_run false).
Proof.
  intros H. lazy in H. decompose [and] H.
  match goal with
  | K : _ = _ -> forall s o v img w, _ |- _ =>
      specialize (K eq_refl 0 0 false _ true (or_introl eq_refl) (or_introl eq_refl) eq_refl eq_refl); discriminate K
  end.
Qed.

Lemma mc_clause_fails : forall sc (device : @cluster_device bool), device sc mc_L mc_th mc_ls (mc_run false) ->
  ~ cluster_bridge_clause sc device (SrcTma, RdGeneric).
Proof.
  intros sc device D B. destruct (mc_sched false) as (st' & p' & K). apply mc_bad.
  exact (B mc_L mc_th mc_ls (mc_run false) st' p' D mc_len mc_wf mc_safe (or_introl mc_settled) K).
Qed.

(** H4 is refutable: a device whose [.release.cluster] launch of [mc_ls] misses the multicast word. *)
Theorem ptx_epoch_bridge_cluster_refutes : forall device : @cluster_device bool,
  device RelCluster mc_L mc_th mc_ls (mc_run false) -> ~ ptx_epoch_bridge_cluster device.
Proof. intros device D B. apply (mc_clause_fails _ _ D). apply B. cbn. tauto. Qed.
(** H5 is refutable: the same, with [.release.cta] remote arrives. *)
Theorem ptx_remote_release_cta_refutes : forall device : @cluster_device bool,
  device RelCta mc_L mc_th mc_ls (mc_run false) -> ~ ptx_remote_release_cta device.
Proof. intros device D B. apply (mc_clause_fails _ _ D). apply B; [cbn; tauto|reflexivity]. Qed.

(** The same launch with the delivered word is an execution of [plain_cluster_device], so the clauses are not vacuous
    on it. *)
Theorem mc_plain_runs : forall sc, plain_cluster_device sc mc_L mc_th mc_ls (mc_run true).
Proof.
  intros sc. unfold plain_cluster_device, plain_device, mc_run, ev_do, ev_put, ev_got. cbn.
  repeat split; intros; repeat match goal with H : _ \/ _ |- _ => destruct H | H : False |- _ => destruct H
                                         | H : (_, _, _) = (_, _, _) |- _ => injection H as <- <- <- end;
    cbn in *; congruence.
Qed.
