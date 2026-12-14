(** * Phased Knowledge Soundness for Two-Ring Consumer-Rounding WGMMA (KCert #1706 Wave 3)

    Proves phased knowledge soundness for BOTH 1-CTA ([tr_clustered = false],
    yielding [PtxMbarPhases.thread_phased]) and 2-CTA multicast cluster
    ([tr_clustered = true], yielding [ClusterPhaseSoundMc.cluster_phased_mc] and
    the thread-level [ClusterPhaseSoundMc.cluster_phase_sound_mc_holds] corollary)
    across all 7 modes of [WgmmaWideGemmPrinter.v] and [WgmmaWidePointwiseFusion.v]:
    - [tr_program_phased_one_cta]
    - [tr_program_phased_cluster]
    - [tr_program_sound_one_cta]
    - [tr_program_sound_cluster]

    Definitions and proofs only; no hardware hypothesis, no axiom. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxClusterSched PtxClusterPhases PtxClusterWf.
From Kcert.Analyses.staged Require Import MbarPhaseSound PhasedRingDef ClusterLower
  ClusterDirectDef ClusterPhaseSoundMc ClusterDirectKnow TwoRingDef TwoRingSafe.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Arguments Nat.div _ _ : simpl never.
Local Arguments Nat.modulo _ _ : simpl never.
Local Ltac split_and := repeat match goal with |- _ /\ _ => split end.

Lemma nat_in_list_false_iff : forall x l, nat_in_list x l = false <-> ~ In x l.
Proof.
  intros x l; split;
    [intros Hf Hin; apply nat_in_list_true_iff in Hin; congruence
    |intros Hni; destruct (nat_in_list x l) eqn:E; [exfalso; apply Hni, nat_in_list_true_iff; exact E | reflexivity]].
Qed.

Lemma in_epoch_pair_add : forall r e l rr re,
  In (rr, re) (epoch_pair_add r e l) -> (rr = r /\ re = e) \/ In (rr, re) l.
Proof.
  intros r e l; induction l as [|[r' e'] rest IH]; intros rr re Hin; cbn [epoch_pair_add] in Hin.
  - destruct Hin as [H | []]; injection H as <- <-; left; split; reflexivity.
  - destruct (Nat.eqb_spec r' r) as [-> | Hne].
    + destruct Hin as [H | Hin]; [injection H as <- <-; destruct (Nat.max_dec e e') as [-> | ->]; [left; auto | right; left; reflexivity]
                                 |right; right; exact Hin].
    + destruct Hin as [H | Hin]; [right; left; exact H | destruct (IH rr re Hin) as [H | H]; [left; exact H | right; right; exact H]].
Qed.

Lemma in_nat_list_union : forall xs ys y, In y (nat_list_union xs ys) <-> In y xs \/ In y ys.
Proof.
  induction xs as [|x rest IH]; intros ys y; cbn [nat_list_union In]; [tauto|].
  unfold nat_list_add; destruct (nat_in_list x (nat_list_union rest ys)) eqn:E.
  - apply nat_in_list_true_iff in E; rewrite IH in E |- *; cbn [In]; split; [tauto | intros [[<- | H] | H]; [exact E | left; exact H | right; exact H]].
  - cbn [In]; rewrite IH; split; [intros [-> | [H | H]]; [left; left; reflexivity | left; right; exact H | right; exact H]
                                 |intros [[-> | H] | H]; [left; reflexivity | right; left; exact H | right; right; exact H]].
Qed.

Definition wgmma_q_eq (st' st : epoch_state) : Prop :=
  forall q,
    rs_wgmma_queue (es_roles st' q) = rs_wgmma_queue (es_roles st q) /\
    rs_wgmma_pending_smem (es_roles st' q) = rs_wgmma_pending_smem (es_roles st q).

Lemma wgmma_q_eq_refl : forall st, wgmma_q_eq st st.
Proof. intros st q; split; reflexivity. Qed.

Lemma wgmma_q_eq_trans : forall st1 st2 st3, wgmma_q_eq st3 st2 -> wgmma_q_eq st2 st1 -> wgmma_q_eq st3 st1.
Proof. intros st1 st2 st3 H32 H21 q; destruct (H32 q) as [A1 A2]; destruct (H21 q) as [B1 B2]; split; congruence. Qed.

Lemma fold_left_wgmma_wait : forall r e (sl_l : list slot_id) s_init,
  let sf := fold_left (fun acc y =>
    let sl := es_slots acc y in
    upd_slot acc y (mk_slot_record (sl_writer sl) (epoch_pair_add r e (sl_readers sl)) (sl_proxy sl) (release_wgmma_owner r (sl_owner sl)))) sl_l s_init in
  es_n_roles sf = es_n_roles s_init /\
  es_n_slots sf = es_n_slots s_init /\
  es_role_threads sf = es_role_threads s_init /\
  es_mbars sf = es_mbars s_init /\
  es_unfenced sf = es_unfenced s_init /\
  es_roles sf = es_roles s_init /\
  (forall s0, sl_writer (es_slots sf s0) = sl_writer (es_slots s_init s0) /\
              sl_proxy (es_slots sf s0) = sl_proxy (es_slots s_init s0)) /\
  (forall s0, ~ In s0 sl_l -> es_slots sf s0 = es_slots s_init s0) /\
  (forall s0 rr re, In (rr, re) (sl_readers (es_slots sf s0)) ->
    In (rr, re) (sl_readers (es_slots s_init s0)) \/ (rr = r /\ re = e /\ In s0 sl_l)).
Proof.
  intros r e sl_l; induction sl_l as [|y ys IH]; intro s_init; cbn [fold_left]; cbv zeta.
  - split_and; try reflexivity.
    + intro s0; split; reflexivity.
    + intros s0 rr re Hin; left; exact Hin.
  - set (sl_y := es_slots s_init y).
    set (s1 := upd_slot s_init y (mk_slot_record (sl_writer sl_y) (epoch_pair_add r e (sl_readers sl_y)) (sl_proxy sl_y) (release_wgmma_owner r (sl_owner sl_y)))).
    change (upd_slot s_init y (mk_slot_record (sl_writer (es_slots s_init y)) (epoch_pair_add r e (sl_readers (es_slots s_init y))) (sl_proxy (es_slots s_init y)) (release_wgmma_owner r (sl_owner (es_slots s_init y))))) with s1.
    specialize (IH s1); cbv zeta in IH; destruct IH as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    split_and; try exact F1; try exact F2; try exact F3; try exact F4; try exact F5; try exact F6.
    + intro s0; destruct (F7 s0) as [Fw Fp]; unfold s1 in Fw, Fp; cbn [es_slots upd_slot] in Fw, Fp;
        case_eq (s0 =? y); intros Heq; rewrite Heq in Fw, Fp; [apply Nat.eqb_eq in Heq; subst s0|];
        cbn [sl_writer sl_proxy] in Fw, Fp; unfold sl_y in *; split; assumption.
    + intros s0 Hni; rewrite (F8 s0 ltac:(intro; apply Hni; right; assumption)); unfold s1; cbn [es_slots upd_slot];
        rewrite (proj2 (Nat.eqb_neq s0 y) ltac:(intro; apply Hni; left; symmetry; assumption)); reflexivity.
    + intros s0 rr re Hin; destruct (F9 s0 rr re Hin) as [Hin1 | (Hr & He & Hin_ys)];
        [|right; split_and; [exact Hr | exact He | right; exact Hin_ys]].
      unfold s1 in Hin1; cbn [es_slots upd_slot] in Hin1; case_eq (s0 =? y); intros Heq; rewrite Heq in Hin1; [|left; exact Hin1].
      apply Nat.eqb_eq in Heq; subst s0; cbn [sl_readers] in Hin1; apply in_epoch_pair_add in Hin1; destruct Hin1 as [[-> ->] | Hin0];
        [right; split_and; [reflexivity | reflexivity | left; reflexivity] | left; exact Hin0].
Qed.

Lemma fold_left_bulk_wait : forall r e (still sl_l : list slot_id) s_init,
  let sf := fold_left (fun acc y =>
    if nat_in_list y still then acc
    else let sl := es_slots acc y in
      match sl_owner sl with
      | OwnerBulkStore r' =>
          if Nat.eqb r' r
          then upd_slot acc y (mk_slot_record (sl_writer sl) (epoch_pair_add r e (sl_readers sl)) (sl_proxy sl) OwnerNone)
          else acc
      | _ => acc
      end) sl_l s_init in
  es_n_roles sf = es_n_roles s_init /\
  es_n_slots sf = es_n_slots s_init /\
  es_role_threads sf = es_role_threads s_init /\
  es_mbars sf = es_mbars s_init /\
  es_unfenced sf = es_unfenced s_init /\
  es_roles sf = es_roles s_init /\
  (forall s0, sl_writer (es_slots sf s0) = sl_writer (es_slots s_init s0) /\
              sl_proxy (es_slots sf s0) = sl_proxy (es_slots s_init s0)) /\
  (forall s0, ~ In s0 sl_l -> es_slots sf s0 = es_slots s_init s0).
Proof.
  intros r e still sl_l; induction sl_l as [|y ys IH]; intro s_init; cbn [fold_left]; cbv zeta.
  - split_and; try reflexivity.
    intro s0; split; reflexivity.
  - destruct (nat_in_list y still).
    + destruct (IH s_init) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8); split_and; try assumption;
        intros s0 Hni; apply F8; intro; apply Hni; right; assumption.
    + destruct (sl_owner (es_slots s_init y)) eqn:Eow;
        try (destruct (IH s_init) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8); split_and; try assumption;
             intros s0 Hni; apply F8; intro; apply Hni; right; assumption).
      destruct (Nat.eqb r0 r);
        try (destruct (IH s_init) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8); split_and; try assumption;
             intros s0 Hni; apply F8; intro; apply Hni; right; assumption).
      set (sl_y := es_slots s_init y).
      set (s1 := upd_slot s_init y (mk_slot_record (sl_writer sl_y) (epoch_pair_add r e (sl_readers sl_y)) (sl_proxy sl_y) OwnerNone)).
      change (upd_slot s_init y (mk_slot_record (sl_writer (es_slots s_init y)) (epoch_pair_add r e (sl_readers (es_slots s_init y))) (sl_proxy (es_slots s_init y)) OwnerNone)) with s1.
      specialize (IH s1); cbv zeta in IH; destruct IH as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8); split_and;
        try exact F1; try exact F2; try exact F3; try exact F4; try exact F5; try exact F6.
      * intro s0; destruct (F7 s0) as [Fw Fp]; unfold s1 in Fw, Fp; cbn [es_slots upd_slot] in Fw, Fp;
          case_eq (s0 =? y); intros Heq; rewrite Heq in Fw, Fp; [apply Nat.eqb_eq in Heq; subst s0|];
          cbn [sl_writer sl_proxy] in Fw, Fp; unfold sl_y in *; split; assumption.
      * intros s0 Hni; rewrite (F8 s0 ltac:(intro; apply Hni; right; assumption)); unfold s1; cbn [es_slots upd_slot];
          rewrite (proj2 (Nat.eqb_neq s0 y) ltac:(intro; apply Hni; left; symmetry; assumption)); reflexivity.
Qed.

Lemma mod_S_neq : forall g m, 2 <= m -> g mod m <> S g mod m.
Proof.
  intros g m Hm Heq.
  replace (S g) with (g + 1) in Heq by lia.
  rewrite Nat.Div0.add_mod in Heq.
  pose proof (Nat.mod_upper_bound g m ltac:(lia)).
  rewrite (Nat.mod_small 1 m ltac:(lia)) in Heq.
  destruct (Nat.eq_dec (g mod m + 1) m) as [Htop | Hntop].
  - rewrite Htop, Nat.Div0.mod_same in Heq; lia.
  - rewrite (Nat.mod_small (g mod m + 1) m ltac:(lia)) in Heq; lia.
Qed.

Lemma mod3_sub2_neq : forall g, 2 <= g -> (g - 2) mod 3 <> g mod 3.
Proof.
  intros g Hg Heq.
  replace g with ((g - 2) + 2) in Heq at 2 by lia.
  rewrite Nat.Div0.add_mod in Heq.
  pose proof (Nat.mod_upper_bound (g - 2) 3 ltac:(lia)).
  destruct ((g - 2) mod 3) as [|[|[|?]]]; [vm_compute in Heq; discriminate | vm_compute in Heq; discriminate | vm_compute in Heq; discriminate | lia].
Qed.

Lemma mod3_S_sub1_neq : forall g, 1 <= g -> (g - 1) mod 3 <> S g mod 3.
Proof.
  intros g Hg Heq.
  replace (S g) with ((g - 1) + 2) in Heq by lia.
  rewrite Nat.Div0.add_mod in Heq.
  pose proof (Nat.mod_upper_bound (g - 1) 3 ltac:(lia)).
  destruct ((g - 1) mod 3) as [|[|[|?]]]; [vm_compute in Heq; discriminate | vm_compute in Heq; discriminate | vm_compute in Heq; discriminate | lia].
Qed.

Lemma Forall2_firstn : forall {A B : Type} (R : A -> B -> Prop) xs ys n,
  Forall2 R xs ys -> Forall2 R (firstn n xs) (firstn n ys).
Proof.
  intros A B R xs ys n H; revert n; induction H; intros [|n]; cbn; constructor; auto.
Qed.

Lemma Forall2_skipn : forall {A B : Type} (R : A -> B -> Prop) xs ys n,
  Forall2 R xs ys -> Forall2 R (skipn n xs) (skipn n ys).
Proof.
  intros A B R xs ys n H; revert n; induction H; intros [|n]; cbn; try constructor; auto.
Qed.

Lemma Forall2_length : forall {A B : Type} (R : A -> B -> Prop) xs ys,
  Forall2 R xs ys -> length xs = length ys.
Proof. intros A B R xs ys H; induction H; cbn; lia. Qed.

Lemma Forall2_concat_in : forall {A B : Type} (f : A -> list slot_id) (P : B -> slot_id -> Prop) xs ys s0,
  Forall2 (fun a b => Forall (P b) (f a)) xs ys ->
  In s0 (concat (map f xs)) ->
  exists b, In b ys /\ P b s0.
Proof.
  intros A B f P xs ys s0 H; induction H; cbn [map concat In]; [tauto|].
  intros Hin; apply in_app_or in Hin as [H1 | H2].
  - rewrite Forall_forall in H; exists y; split; [left; reflexivity | exact (H s0 H1)].
  - destruct (IHForall2 H2) as (b & Hb & Hp); exists b; split; [right; exact Hb | exact Hp].
Qed.

(** ** 1. Unified Parameterized Knowledge Schedule ([tr_ksched]) *)

Definition tr_needs_met (tp : tr_params) (st : epoch_state) (ks : kstate) (a : epoch_action) : bool :=
  if tr_clustered tp then cluster_needs_met st ks a else needs_met st ks a.

Definition tr_teach (tp : tr_params) (st st' : epoch_state) (ks : kstate) (a : epoch_action) : kstate :=
  if tr_clustered tp then cluster_teach_mc st st' ks a else teach st st' ks a.

Definition tr_act_phase (tp : tr_params) (st : epoch_state) (a : epoch_action) : nat :=
  if tr_clustered tp then cluster_act_phase st a else act_phase st a.

Inductive tr_ksched (tp : tr_params) : epoch_state -> kstate -> role_progs ->
    list (epoch_action * nat) -> epoch_state -> kstate -> role_progs -> Prop :=
| TrKsNil : forall st ks p, tr_ksched tp st ks p [] st ks p
| TrKsCons : forall st ks p a st1 p1 tr st2 ks2 p2,
    tr_ready tp st p a p1 ->
    epoch_step st a = Some st1 ->
    tr_needs_met tp st ks a = true ->
    tr_ksched tp st1 (tr_teach tp st st1 ks a) p1 tr st2 ks2 p2 ->
    tr_ksched tp st ks p ((a, tr_act_phase tp st a) :: tr) st2 ks2 p2.

Lemma tr_ksched_to_one_cta : forall tp st0 ks0 p0 tr st1 ks1 p1,
  tr_clustered tp = false ->
  tr_ksched tp st0 ks0 p0 tr st1 ks1 p1 ->
  know_sched st0 ks0 p0 tr st1 p1.
Proof.
  intros tp st0 ks0 p0 tr st1 ks1 p1 Hcl H.
  induction H; [constructor|].
  unfold tr_ready, tr_needs_met, tr_teach, tr_act_phase in *; rewrite Hcl in *.
  econstructor; eassumption.
Qed.

Lemma tr_ksched_to_cluster_mc : forall tp st0 ks0 p0 tr st1 ks1 p1,
  tr_clustered tp = true ->
  tr_ksched tp st0 ks0 p0 tr st1 ks1 p1 ->
  cluster_know_sched_mc st0 ks0 p0 tr st1 p1.
Proof.
  intros tp st0 ks0 p0 tr st1 ks1 p1 Hcl H.
  induction H; [constructor|].
  unfold tr_ready, tr_needs_met, tr_teach, tr_act_phase in *; rewrite Hcl in *.
  econstructor; eassumption.
Qed.

Lemma tr_ksched_trans : forall tp st0 ks0 p0 tr1 st1 ks1 p1 tr2 st2 ks2 p2,
  tr_ksched tp st0 ks0 p0 tr1 st1 ks1 p1 ->
  tr_ksched tp st1 ks1 p1 tr2 st2 ks2 p2 ->
  tr_ksched tp st0 ks0 p0 (tr1 ++ tr2) st2 ks2 p2.
Proof.
  intros tp st0 ks0 p0 tr1 st1 ks1 p1 tr2 st2 ks2 p2 H1 H2.
  induction H1; [exact H2 | cbn [app]; econstructor; eauto].
Qed.

Lemma tr_ksched_one : forall tp st ks p a st1 p1,
  tr_ready tp st p a p1 ->
  epoch_step st a = Some st1 ->
  tr_needs_met tp st ks a = true ->
  tr_ksched tp st ks p [(a, tr_act_phase tp st a)] st1 (tr_teach tp st st1 ks a) p1.
Proof. intros; econstructor; [eassumption | eassumption | eassumption | constructor]. Qed.

Lemma tr_ksched_one_eq : forall tp st ks p a st1 ks1 p1,
  tr_ready tp st p a p1 ->
  epoch_step st a = Some st1 ->
  tr_needs_met tp st ks a = true ->
  tr_teach tp st st1 ks a = ks1 ->
  tr_ksched tp st ks p [(a, tr_act_phase tp st a)] st1 ks1 p1.
Proof. intros tp st ks p a st1 ks1 p1 H1 H2 H3 <-; exact (tr_ksched_one tp st ks p a st1 p1 H1 H2 H3). Qed.

Lemma tr_ready_role : forall tp st p r a rest,
  p r = a :: rest -> act_role a = Some r ->
  tr_ready tp st p a (set_prog p r rest).
Proof.
  intros tp st p r a rest Hp Ha; unfold tr_ready; destruct (tr_clustered tp);
    [eapply CReadyRole | eapply ReadyRole]; eassumption.
Qed.

Lemma tr_ready_bar : forall tp st p b ps th,
  ps <> [] ->
  (forall r, In r ps -> exists rest, p r = ActBarSync b ps th :: rest) ->
  tr_ready tp st p (ActBarSync b ps th) (pass_barrier p ps).
Proof.
  intros tp st p b ps th Hne Hps; unfold tr_ready; destruct (tr_clustered tp);
    [apply CReadyBar | apply ReadyBar]; assumption.
Qed.

Lemma tr_ready_cluster : forall tp st p ps th,
  tr_clustered tp = true ->
  ps <> [] ->
  (forall r, In r ps -> exists rest, p r = ActClusterSync ps th :: rest) ->
  tr_ready tp st p (ActClusterSync ps th) (pass_barrier p ps).
Proof.
  intros tp st p ps th Hcl Hne Hps; unfold tr_ready; rewrite Hcl; apply CReadyCluster; assumption.
Qed.

Lemma tr_ready_tma : forall tp st p m mb,
  es_mbars st m = Some mb ->
  mb_completed_tmas mb < mb_issued_tmas mb ->
  0 < mb_pending_tx mb ->
  tr_ready tp st p (ActMbarTmaComplete m) p.
Proof.
  intros tp st p m mb Em Hlt Htx; unfold tr_ready; destruct (tr_clustered tp);
    [eapply CReadyTma | eapply ReadyTma]; eassumption.
Qed.

Lemma tr_ks_ok_step : forall tp st a st' ks,
  epoch_step st a = Some st' ->
  ks_ok st ks ->
  ks_ok st' (tr_teach tp st st' ks a).
Proof.
  intros tp st a st' ks Hs Hok; unfold tr_teach; destruct (tr_clustered tp);
    [exact (ks_ok_step st a st' ks Hs Hok)|].
  destruct a;
    try exact (ks_ok_step st _ st' ks Hs Hok).
  - (* ActMbarTmaIssue *)
    destruct (cur_bound_step_mono st (ActMbarTmaIssue r m slots) st' ks Hs) as (Hvc & Hph & _).
    destruct (epoch_step_shape st (ActMbarTmaIssue r m slots) st' Hs) as (Hnr & _ & _).
    exact (ks_ok_lift_state st st' ks Hvc Hph Hnr Hok).
  - (* ActMbarArriveWarps *)
    destruct (cur_bound_step_mono st (ActMbarArriveWarps r m) st' ks Hs) as (Hvc & Hph & _).
    destruct (epoch_step_shape st (ActMbarArriveWarps r m) st' Hs) as (Hnr & _ & _).
    exact (ks_ok_lift_state st st' ks Hvc Hph Hnr Hok).
  - (* ActClusterSync *)
    destruct (cur_bound_step_mono st (ActClusterSync participants threads) st' ks Hs) as (Hvc & Hph & _).
    destruct (epoch_step_shape st (ActClusterSync participants threads) st' Hs) as (Hnr & _ & _).
    exact (ks_ok_lift_state st st' ks Hvc Hph Hnr Hok).
Qed.

Lemma tr_kn_all_lead_step_mono : forall tp st a st' ks,
  epoch_step st a = Some st' ->
  ks_ok st ks ->
  (forall r f, count_of (kn_all ks r) f <= count_of (kn_all (tr_teach tp st st' ks a) r) f) /\
  (forall r f, count_of (kn_lead ks r) f <= count_of (kn_lead (tr_teach tp st st' ks a) r) f).
Proof.
  intros tp st a st' ks Hs Hok; unfold tr_teach; destruct (tr_clustered tp);
    [exact (kn_all_lead_step_mono st a st' ks Hs Hok)|].
  destruct a; try exact (kn_all_lead_step_mono st _ st' ks Hs Hok);
    cbn [teach]; split; intros; lia.
Qed.

Lemma tr_scx_to_sc : forall AR r a, is_scx_r AR r a = true -> is_sc_r r a = true.
Proof.
  intros AR r a H; destruct a; cbn [is_scx_r is_sc_r] in *; try discriminate;
    apply andb_prop in H as [H _]; exact H.
Qed.

Lemma knows_read_fences_mono : forall ks k1 k2 s,
  (forall f, count_of k1 f <= count_of k2 f) ->
  knows_read_fences ks k1 s = true ->
  knows_read_fences ks k2 s = true.
Proof.
  intros ks k1 k2 s Hle H; unfold knows_read_fences in *; rewrite forallb_forall in H |- *.
  intros x Hx; eapply knows_mono; [apply Hle | exact (H x Hx)].
Qed.

Lemma knows_writer_env_mono : forall st ks1 ks2 k1 k2 s,
  es_n_roles st = es_n_roles st ->
  (forall f, count_of k1 f <= count_of k2 f) ->
  (forall e v, find (fun z => fst z =? e) (kn_env ks1) = Some (e, v) ->
               find (fun z => fst z =? e) (kn_env ks2) = Some (e, v)) ->
  knows_writer st ks1 k1 s = true ->
  knows_writer st ks2 k2 s = true.
Proof.
  intros st ks1 ks2 k1 k2 s _ Hle Henv Hw; unfold knows_writer in *.
  destruct (sl_writer (es_slots st s)) as [[q e]|]; [|reflexivity].
  destruct (q =? role_env st); [|eapply knows_mono; [apply Hle | exact Hw]].
  destruct (find (fun x => fst x =? e) (kn_env ks1)) as [[e' [m n]]|] eqn:Ef; [|discriminate].
  assert (Ee : e' = e) by (apply find_some in Ef as [_ Hb]; cbn in Hb; apply Nat.eqb_eq in Hb; exact Hb); subst e'.
  rewrite (Henv e (m, n) Ef); eapply knows_mono; [apply Hle | exact Hw].
Qed.

Lemma find_env_cons_old : forall {A : Type} e_new (v_new : A) (l : list (nat * A)) e v,
  (forall e0 v0, In (e0, v0) l -> e0 < e_new) ->
  find (fun z => fst z =? e) l = Some (e, v) ->
  find (fun z => fst z =? e) ((e_new, v_new) :: l) = Some (e, v).
Proof.
  intros A e_new v_new l e v Hlt Hf; cbn [find fst].
  pose proof (find_some _ _ Hf) as [Hin _]; specialize (Hlt e v Hin).
  rewrite (proj2 (Nat.eqb_neq e_new e) ltac:(lia)); exact Hf.
Qed.

Lemma rev_of_S_same : forall SR g, 0 < SR ->
  rev_of SR (S g) (g mod SR) = S (rev_of SR g (g mod SR)).
Proof.
  intros SR g HSR; unfold rev_of.
  pose proof (Nat.div_mod g SR ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound g SR ltac:(lia)) as Hmod.
  destruct (Nat.eq_dec (S (g mod SR)) SR) as [Heq | Hne].
  - assert (Hsg : S g = S (g / SR) * SR) by lia.
    rewrite Hsg, Nat.div_mul by lia; rewrite Nat.Div0.mod_mul, Nat.ltb_irrefl, (proj2 (Nat.ltb_ge (g mod SR) 0) ltac:(lia)); lia.
  - assert (Hsg : S g = (g / SR) * SR + S (g mod SR)) by lia.
    assert (Hlt : S (g mod SR) < SR) by lia.
    assert (Hd : S g / SR = g / SR) by (rewrite Hsg, div_shift by lia; reflexivity).
    assert (Hm : S g mod SR = S (g mod SR)) by (rewrite Hsg, mod_shift by lia; reflexivity).
    rewrite Hd, Hm, (proj2 (Nat.ltb_lt (g mod SR) (S (g mod SR))) ltac:(lia)), Nat.ltb_irrefl; lia.
Qed.

Lemma rev_of_S_other : forall SR g r, 0 < SR -> r < SR -> r <> g mod SR ->
  rev_of SR (S g) r = rev_of SR g r.
Proof.
  intros SR g r HSR Hr Hne; unfold rev_of.
  pose proof (Nat.div_mod g SR ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound g SR ltac:(lia)) as Hmod.
  destruct (Nat.eq_dec (S (g mod SR)) SR) as [Heq | Hne2].
  - assert (Hsg : S g = S (g / SR) * SR) by lia.
    rewrite Hsg, Nat.div_mul by lia; rewrite Nat.Div0.mod_mul.
    rewrite (proj2 (Nat.ltb_lt r (g mod SR)) ltac:(lia)), (proj2 (Nat.ltb_ge r 0) ltac:(lia)); lia.
  - assert (Hsg : S g = (g / SR) * SR + S (g mod SR)) by lia.
    assert (Hlt : S (g mod SR) < SR) by lia.
    assert (Hd : S g / SR = g / SR) by (rewrite Hsg, div_shift by lia; reflexivity).
    assert (Hm : S g mod SR = S (g mod SR)) by (rewrite Hsg, mod_shift by lia; reflexivity).
    rewrite Hd, Hm.
    destruct (Nat.ltb_spec r (g mod SR)); destruct (Nat.ltb_spec r (S (g mod SR))); lia.
Qed.

Lemma rev_of_at_mod : forall SR g, 0 < SR -> rev_of SR g (g mod SR) = g / SR.
Proof.
  intros SR g HSR; unfold rev_of; rewrite Nat.ltb_irrefl; lia.
Qed.

Lemma rev_of_tail_eq : forall SR N d, 0 < SR -> d < SR ->
  rev_of SR N ((N + d) mod SR) = (N + d) / SR.
Proof.
  intros SR N d HSR Hd; unfold rev_of.
  pose proof (Nat.div_mod N SR ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound N SR ltac:(lia)) as Hmod.
  destruct (Nat.lt_ge_cases (N mod SR + d) SR) as [Hlt | Hge].
  - assert (Heq : N + d = (N / SR) * SR + (N mod SR + d)) by lia.
    assert (Hd1 : (N + d) / SR = N / SR) by (rewrite Heq, div_shift by lia; reflexivity).
    assert (Hm1 : (N + d) mod SR = N mod SR + d) by (rewrite Heq, mod_shift by lia; reflexivity).
    rewrite Hd1, Hm1, (proj2 (Nat.ltb_ge (N mod SR + d) (N mod SR)) ltac:(lia)); lia.
  - assert (Heq : N + d = S (N / SR) * SR + (N mod SR + d - SR)) by lia.
    assert (Hlt2 : N mod SR + d - SR < SR) by lia.
    assert (Hd1 : (N + d) / SR = S (N / SR)) by (rewrite Heq, div_shift by lia; reflexivity).
    assert (Hm1 : (N + d) mod SR = N mod SR + d - SR) by (rewrite Heq, mod_shift by lia; reflexivity).
    rewrite Hd1, Hm1, (proj2 (Nat.ltb_lt (N mod SR + d - SR) (N mod SR)) ltac:(lia)); lia.
Qed.

Lemma mod_pred_neq : forall OP g, 2 <= OP -> 0 < g -> g mod OP <> (g - 1) mod OP.
Proof.
  intros OP g HOP Hg Heq.
  destruct g as [|g']; [lia|]; replace (S g' - 1) with g' in Heq by lia.
  pose proof (Nat.div_mod g' OP ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound g' OP ltac:(lia)) as Hmod.
  destruct (Nat.eq_dec (S (g' mod OP)) OP) as [Hs | Hns].
  - assert (Hsg : S g' = S (g' / OP) * OP) by lia.
    rewrite Hsg, Nat.Div0.mod_mul in Heq; lia.
  - assert (Hsg : S g' = (g' / OP) * OP + S (g' mod OP)) by lia.
    rewrite Hsg, mod_shift in Heq by lia; lia.
Qed.

(** ** 2. Scalar List Runner & Canonical Lockstep Invariant *)

Section TrKnow.
  Variable tp : tr_params.
  Variable P : tr_program.
  Hypothesis Hwf : tr_wf tp.
  Hypothesis Hpok : tr_program_ok tp P.

  Let NC := tr_n_ctas tp.
  Let SR := tr_SR tp.
  Let OP := tr_OP tp.
  Let S_ := tr_S tp.
  Let M_ := tr_n_mbars_cta tp.
  Let T := trp_T P.
  Let C := trp_C P.
  Let N := T * C.
  Let L := tr_layout tp.
  Let env_r := NC * tr_n_roles_cta.

  Lemma tr_HNC : NC = 1 \/ NC = 2.
  Proof. unfold NC, tr_n_ctas; destruct (tr_clustered tp); auto. Qed.

  Lemma tr_HSR_pos : 2 <= SR.
  Proof. exact (tr_HSR tp Hwf). Qed.

  Lemma tr_HOP_b : 2 <= OP /\ OP <= 3.
  Proof. exact (tr_OP_bounds tp Hwf). Qed.

  Lemma tr_HC_pos : 1 <= C.
  Proof. exact (trp_HC tp P Hpok). Qed.

  Lemma tr_mempty_neq_mfull_rev : forall k1 r1 k2 r2,
    r1 < SR -> r2 < SR -> tr_mempty tp k1 r1 <> tr_mfull tp k2 r2.
  Proof. intros k1 r1 k2 r2 H1 H2 Heq; exact (tr_mfull_neq_mempty tp P Hwf k2 r2 k1 r1 H2 H1 (eq_sym Heq)). Qed.

  Lemma tr_is_sc_step_meta : forall r a st st',
    is_sc_r r a = true ->
    epoch_step st a = Some st' ->
    es_n_roles st' = es_n_roles st /\
    es_n_slots st' = es_n_slots st /\
    es_role_threads st' = es_role_threads st /\
    es_slots st' = es_slots st /\
    es_mbars st' = es_mbars st /\
    wgmma_q_eq st' st /\
    es_unfenced st' = es_unfenced st /\
    (forall q, own_epoch st' q = own_epoch st q) /\
    (forall ks, tr_needs_met tp st ks a = true) /\
    (forall ks, tr_teach tp st st' ks a = ks).
  Proof.
    intros r a st st' Hsc Hs.
    destruct a; cbn [is_sc_r] in Hsc; try discriminate;
      unfold epoch_step in Hs; destruct (act_wf st _); try discriminate;
      cbn [epoch_step_core] in Hs.
    - match type of Hs with (if ?b then _ else _) = _ => destruct b; try discriminate end;
        injection Hs as <-; split_and; try reflexivity; try exact (wgmma_q_eq_refl st);
        intro ks; unfold tr_needs_met, tr_teach; destruct (tr_clustered tp); reflexivity.
    - match type of Hs with (if ?b then _ else _) = _ => destruct b; try discriminate end;
        injection Hs as <-; split_and; try reflexivity;
        try (intro q; cbn [es_roles]; destruct (Nat.eqb_spec q r0) as [-> | Hne];
             [rewrite upd_role_same; split; reflexivity | rewrite upd_role_other by exact Hne; split; reflexivity]);
        try (intro q; unfold own_epoch; cbn [es_roles];
             destruct (Nat.eqb_spec q r0) as [-> | Hne];
             [rewrite upd_role_same; reflexivity | rewrite upd_role_other by exact Hne; reflexivity]);
        intro ks; unfold tr_needs_met, tr_teach; destruct (tr_clustered tp); reflexivity.
  Qed.

  Lemma tr_ksched_sc_list : forall r l st ks p tail,
    tr_inv tp P st p ->
    forallb (is_sc_r r) l = true ->
    p r = l ++ tail ->
    exists tr st' p',
      tr_ksched tp st ks p tr st' ks p' /\
      tr_inv tp P st' p' /\
      (forall q, p' q = set_prog p r tail q) /\
      es_n_roles st' = es_n_roles st /\
      es_n_slots st' = es_n_slots st /\
      es_role_threads st' = es_role_threads st /\
      es_slots st' = es_slots st /\
      es_mbars st' = es_mbars st /\
      wgmma_q_eq st' st /\
      es_unfenced st' = es_unfenced st /\
      (forall q, own_epoch st' q = own_epoch st q).
  Proof.
    intros r l; induction l as [|a rest IH]; intros st ks p tail Hinv Hsc Hpr.
    - cbn [app] in Hpr; exists [], st, p; split_and; try assumption; try constructor; try reflexivity; try exact (wgmma_q_eq_refl st).
      intro q; unfold set_prog; destruct (Nat.eqb_spec q r) as [-> |]; [exact Hpr | reflexivity].
    - cbn [forallb app] in Hsc, Hpr; apply andb_prop in Hsc as [Ha Hrest].
      assert (Hact : act_role a = Some r)
        by (destruct a; cbn [is_sc_r act_role] in *; try discriminate; apply Nat.eqb_eq in Ha; subst; reflexivity).
      assert (Hntw : match a with ActMbarTryWait _ _ _ _ => False | _ => True end)
        by (destruct a; cbn in Ha; try discriminate; exact I).
      assert (Hrd : tr_ready tp st p a (set_prog p r (rest ++ tail)))
        by (eapply tr_ready_role; [exact Hpr | exact Hact]).
      destruct (tr_inv_step tp P Hwf Hpok st p a _ Hinv Hrd) as [Hne Hnext].
      destruct (non_trywait_step_some st a Hntw Hne) as [st1 Hs1].
      destruct (tr_is_sc_step_meta r a st st1 Ha Hs1) as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & Mnm & Mtc).
      specialize (Hnext st1 Hs1).
      assert (Hpr1 : set_prog p r (rest ++ tail) r = rest ++ tail)
        by (unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
      destruct (IH st1 ks (set_prog p r (rest ++ tail)) tail Hnext Hrest Hpr1)
        as (tr2 & st2 & p2 & Hck2 & Hinv2 & Hp2 & N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8).
      exists ((a, tr_act_phase tp st a) :: tr2), st2, p2.
      split_and; try assumption; try congruence; try exact (wgmma_q_eq_trans st st1 st2 N6 M6).
      + econstructor; [exact Hrd | exact Hs1 | apply Mnm | rewrite Mtc; exact Hck2].
      + intro q; rewrite Hp2; unfold set_prog; destruct (q =? r); reflexivity.
  Qed.

  Lemma tr_ksched_scx_list : forall r l st ks p tail,
    tr_inv tp P st p ->
    forallb (is_scx_r (tr_AR tp) r) l = true ->
    p r = l ++ tail ->
    exists tr st' p',
      tr_ksched tp st ks p tr st' ks p' /\
      tr_inv tp P st' p' /\
      (forall q, p' q = set_prog p r tail q) /\
      es_n_roles st' = es_n_roles st /\
      es_n_slots st' = es_n_slots st /\
      es_role_threads st' = es_role_threads st /\
      es_slots st' = es_slots st /\
      es_mbars st' = es_mbars st /\
      wgmma_q_eq st' st /\
      es_unfenced st' = es_unfenced st /\
      (forall q, own_epoch st' q = own_epoch st q).
  Proof.
    intros r l st ks p tail Hinv Hscx Hpr; apply (tr_ksched_sc_list r l st ks p tail Hinv); [|exact Hpr].
    rewrite forallb_forall in Hscx |- *; intros a Ha; exact (tr_scx_to_sc _ _ _ (Hscx a Ha)).
  Qed.

  (** ** Canonical Lockstep Knowledge Invariant at Chunk Boundary [(t, ck)] *)

  Definition tr_expected_wq (t ck : nat) : list nat :=
    if (ck =? 0) || tr_do_promo tp C (ck - 1) then []
    else if (ck =? 1) || tr_do_promo tp C (ck - 2) then [(t * C + ck - 1) mod OP]
    else [(t * C + ck - 2) mod OP; (t * C + ck - 1) mod OP].

  Record tr_lock_inv (t ck : nat) (st : epoch_state) (ks : kstate) : Prop := {
    tlk_meta :
      es_n_roles st = NC * tr_n_roles_cta /\
      es_n_slots st = NC * S_ /\
      es_role_threads st = tr_threads;
    tlk_ks_ok : ks_ok st ks;
    tlk_unfenced : es_unfenced st = [];
    tlk_no_gen : forall s0, sl_proxy (es_slots st s0) <> VisGeneric;
    tlk_env_bound : forall e v, In (e, v) (kn_env ks) -> e <= own_epoch st env_r;
    tlk_inits : forall k r, k < NC -> r < SR ->
      exists ef ff ee fe,
        kn_init ks (tr_mfull tp k r) = Some (tr_prod k, ef, ff) /\
        kn_init ks (tr_mempty tp k r) = Some (tr_prod k, ee, fe);
    tlk_all_mbar : forall q, q < NC * tr_n_roles_cta ->
      forall k r, k < NC -> r < SR ->
        knows_mbar ks (kn_all ks q) (tr_mfull tp k r) = true /\
        knows_mbar ks (kn_all ks q) (tr_mempty tp k r) = true /\
        knows_mbar ks (kn_lead ks q) (tr_mfull tp k r) = true /\
        knows_mbar ks (kn_lead ks q) (tr_mempty tp k r) = true;
    tlk_full_ph : forall k r, k < NC -> r < SR ->
      exists mb, es_mbars st (tr_mfull tp k r) = Some mb /\
        mb_init_arrivals mb = 1 /\
        mb_phase mb = rev_of SR (t * C + ck) r /\
        mb_arrived mb = 0 /\ mb_pending_tx mb = 0 /\
        mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\
        mb_phase_slots mb = [];
    tlk_empty_ph : forall k r, k < NC -> r < SR ->
      exists mb, es_mbars st (tr_mempty tp k r) = Some mb /\
        mb_init_arrivals mb = tr_empty_arrivals tp /\
        mb_phase mb = rev_of SR (t * C + ck) r /\
        mb_arrived mb = 0 /\ mb_pending_tx mb = 0 /\
        mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\
        mb_phase_slots mb = [] /\
        (forall p', rev_of SR (t * C + ck) r = S p' ->
          count_of (kn_done ks (tr_mempty tp k r)) (FPhase (tr_mempty tp k r)) = S p' /\
          count_of (kn_done ks (tr_mempty tp k r)) (FPhase (tr_mfull tp k r)) = S p' /\
          (tr_clustered tp = true ->
            count_of (kn_done ks (tr_mempty tp k r)) (FPhase (tr_mfull tp (1 - k) r)) = S p') /\
          (forall x, In x (tr_raw_stage_slots tp r) ->
            knows_readers st (kn_done ks (tr_mempty tp k r)) (tr_slot tp k x) = true /\
            knows_read_fences ks (kn_done ks (tr_mempty tp k r)) (tr_slot tp k x) = true) /\
          (tr_clustered tp = true -> forall x, In x (tr_raw_stage_slots tp r) ->
            knows_readers st (kn_done ks (tr_mempty tp k r)) (tr_slot tp (1 - k) x) = true /\
            knows_read_fences ks (kn_done ks (tr_mempty tp k r)) (tr_slot tp (1 - k) x) = true));
    tlk_prod_know : forall k r, k < NC -> r < SR ->
      rev_of SR (t * C + ck) r <= S (count_of (kn_lead ks (tr_prod k)) (FPhase (tr_mempty tp k r)));
    tlk_cons_know : forall k c r, k < NC -> c < 2 -> r < SR ->
      rev_of SR (t * C + ck) r <= count_of (kn_all ks (tr_role k c)) (FPhase (tr_mfull tp k r));
    tlk_raw_slot : forall k r x, k < NC -> r < SR -> In x (tr_raw_stage_slots tp r) ->
      let s0 := tr_slot tp k x in
      (forall f0 n0, In (f0, n0) (kn_rf ks s0) ->
        exists c0, c0 < 2 /\ f0 = FFence (tr_role k c0) /\ n0 <= kn_fence ks (tr_role k c0)) /\
      (rev_of SR (t * C + ck) r = 0 ->
        sl_writer (es_slots st s0) = None /\ sl_readers (es_slots st s0) = [] /\ kn_rf ks s0 = []) /\
      (forall p', rev_of SR (t * C + ck) r = S p' ->
        exists e, sl_writer (es_slots st s0) = Some (env_r, e) /\
          find (fun z => fst z =? e) (kn_env ks) = Some (e, (tr_mfull tp k r, S p')));
    tlk_op_slot : forall k c s0 (isB : bool), k < NC -> c < 2 -> s0 < OP ->
      let ls := if isB then tr_opB_loc tp c s0 else tr_opA_loc tp c s0 in
      let sl := es_slots st (tr_slot tp k ls) in
      (forall wr we, sl_writer sl = Some (wr, we) ->
        wr = tr_role k c /\
        forall c', c' < 2 -> we <= count_of (kn_all ks (tr_role k c')) (FAcc (tr_role k c))) /\
      (forall rr re, In (rr, re) (sl_readers sl) ->
        exists c', c' < 2 /\ rr = tr_role k c' /\ re <= own_epoch st rr /\
          ((ck = 0 \/ (ck < C /\ s0 = (t * C + ck) mod OP)) ->
            forall c2, c2 < 2 -> re <= count_of (kn_all ks (tr_role k c2)) (FAcc rr)));
    tlk_wq : forall k c, k < NC -> c < 2 ->
      rs_wgmma_pending_smem (es_roles st (tr_role k c)) = [] /\
      ((ck < C \/ tr_split tp = true) ->
        Forall2 (fun grp stg =>
          Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp))
          (rs_wgmma_queue (es_roles st (tr_role k c)))
          (tr_expected_wq t ck))
  }.

  Lemma tr_inv_bulk_queue : forall st p a rest k c,
    tr_inv tp P st p ->
    k < NC -> c < 2 -> p (tr_role k c) = a :: rest ->
    rs_bulk_queue (es_roles st (tr_role k c)) = [] \/
    rs_bulk_queue (es_roles st (tr_role k c)) = [[tr_bulk_slot tp k c]].
  Proof.
    intros st p a rest k c (ppc & cpc & gp & Hbody) Hk Hc Hp.
    destruct gp as [|[|[|?]]].
    - destruct (ti_phase0 _ _ _ _ _ _ _ Hbody eq_refl) as (_ & _ & _ & _ & Hrl & _);
        destruct (Hrl (tr_role k c) ltac:(unfold NC, tr_role, tr_n_roles_cta in *; lia)) as (_ & _ & _ & Hbq & _);
        left; exact Hbq.
    - destruct (ti_phase1 _ _ _ _ _ _ _ Hbody eq_refl) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Q12 & _).
      destruct (Q12 k c Hk Hc) as (_ & _ & _ & _ & _ & _ & _ & Hbs).
      destruct (cons_bulk_stage (cpc k c)) as [|[|[|[|?]]]];
        try (left; exact (proj1 Hbs)).
      destruct Hbs as [_ [(Hbq & _) | (Hbq & _)]]; [left | right]; exact Hbq.
    - exfalso; destruct (ti_phase2 _ _ _ _ _ _ _ Hbody eq_refl) as (_ & _ & Hc2 & _).
      pose proof (ti_progs_cons _ _ _ _ _ _ _ Hbody k c Hk Hc) as Hpc0; rewrite (Hc2 k c Hk Hc) in Hpc0; cbn in Hpc0; congruence.
    - exfalso; pose proof (ti_gphase_bound _ _ _ _ _ _ _ Hbody); destruct (tr_clustered tp); lia.
  Qed.

  Lemma tr_inv_wgmma_queue_all_op : forall st p a rest k c n s0,
    tr_inv tp P st p ->
    k < NC -> c < 2 -> p (tr_role k c) = a :: rest ->
    In s0 (concat (map wg_smem_slots (firstn n (rs_wgmma_queue (es_roles st (tr_role k c)))))) ->
    exists stg x, stg < OP /\ s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg).
  Proof.
    intros st p a rest k c n s0 (ppc & cpc & gp & Hbody) Hk Hc Hp Hin.
    destruct gp as [|[|[|?]]].
    - destruct (ti_phase0 _ _ _ _ _ _ _ Hbody eq_refl) as (_ & _ & _ & _ & Hrl & _);
        destruct (Hrl (tr_role k c) ltac:(unfold NC, tr_role, tr_n_roles_cta in *; lia)) as (Hwq & _);
        rewrite Hwq, firstn_nil in Hin; destruct Hin.
    - destruct (ti_phase1 _ _ _ _ _ _ _ Hbody eq_refl) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Q12 & _).
      destruct (Q12 k c Hk Hc) as (Hwq & _).
      assert (Hwq' : Forall2 (fun grp stg => Forall (fun s1 => exists x, s1 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp))
                       (rs_wgmma_queue (es_roles st (tr_role k c))) (cons_wgmma_queued tp P (cpc k c))).
      { clear Hin; induction Hwq; constructor; [exact (proj1 H) | exact IHHwq]. }
      destruct (Forall2_concat_in wg_smem_slots _ _ _ s0 (Forall2_firstn _ _ _ n Hwq') Hin) as (stg & Hstg & x & -> & Hx).
      assert (Hstg_in : In stg (cons_wgmma_queued tp P (cpc k c)))
        by (rewrite <- (firstn_skipn n (cons_wgmma_queued tp P (cpc k c))); apply in_or_app; left; exact Hstg).
      assert (Hstg_lt : stg < OP).
      { pose proof tr_HOP_b as [HOP _].
        unfold cons_wgmma_queued in Hstg_in; destruct (cpc k c); try destruct Hstg_in;
          repeat match type of Hstg_in with
          | In _ (match ?s with _ => _ end) => destruct s
          | In _ (if ?b then _ else _) => destruct b
          | In _ (_ ++ _) => apply in_app_or in Hstg_in as [Hstg_in | Hstg_in]
          | In _ [] => destruct Hstg_in
          | In _ (_ :: _) => destruct Hstg_in as [<- | Hstg_in]
          end; unfold OP in *; apply Nat.mod_upper_bound; lia. }
      exists stg, x; split_and; try assumption; reflexivity.
    - exfalso; destruct (ti_phase2 _ _ _ _ _ _ _ Hbody eq_refl) as (_ & _ & Hc2 & _).
      pose proof (ti_progs_cons _ _ _ _ _ _ _ Hbody k c Hk Hc) as Hpc0; rewrite (Hc2 k c Hk Hc) in Hpc0; cbn in Hpc0; congruence.
    - exfalso; pose proof (ti_gphase_bound _ _ _ _ _ _ _ Hbody); destruct (tr_clustered tp); lia.
  Qed.

  Lemma tr_lock_inv_sc : forall r l t ck st ks p tail,
    tr_inv tp P st p ->
    tr_lock_inv t ck st ks ->
    forallb (is_sc_r r) l = true ->
    p r = l ++ tail ->
    exists tr st' p',
      tr_ksched tp st ks p tr st' ks p' /\
      tr_inv tp P st' p' /\
      tr_lock_inv t ck st' ks /\
      (forall q, p' q = set_prog p r tail q).
  Proof.
    intros r l t ck st ks p tail Hinv Hlk Hsc Hpr.
    destruct (tr_ksched_sc_list r l st ks p tail Hinv Hsc Hpr)
      as (tr & st' & p' & Hck & Hinv' & Hp' & M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8).
    exists tr, st', p'; split_and; try assumption.
    constructor; try (rewrite M1, M2, M3; exact (tlk_meta _ _ _ _ Hlk));
      try (rewrite M7; exact (tlk_unfenced _ _ _ _ Hlk));
      try (intro s0; rewrite M4; exact (tlk_no_gen _ _ _ _ Hlk s0));
      try exact (tlk_inits _ _ _ _ Hlk);
      try exact (tlk_all_mbar _ _ _ _ Hlk);
      try exact (tlk_prod_know _ _ _ _ Hlk);
      try exact (tlk_cons_know _ _ _ _ Hlk).
    - apply (ks_ok_lift_state st st' ks);
        [intro q; rewrite M8; lia | intro m; unfold phase_of; rewrite M5; lia | exact M1 | exact (tlk_ks_ok _ _ _ _ Hlk)].
    - intros e v Hin; rewrite M8; exact (tlk_env_bound _ _ _ _ Hlk e v Hin).
    - intros k0 r0 Hk0 Hr0; rewrite M5; exact (tlk_full_ph _ _ _ _ Hlk k0 r0 Hk0 Hr0).
    - intros k0 r0 Hk0 Hr0; rewrite M5; destruct (tlk_empty_ph _ _ _ _ Hlk k0 r0 Hk0 Hr0)
        as (mb & Emb & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8);
        exists mb; split_and; try assumption; intros p0 Ep0;
        destruct (E8 p0 Ep0) as (A1 & A2 & A3 & A4 & A5); split_and; try assumption;
        [intros x Hx; unfold knows_readers; rewrite M4; exact (A4 x Hx)
        |intros Hcl x Hx; unfold knows_readers; rewrite M4; exact (A5 Hcl x Hx)].
    - intros k0 r0 x Hk0 Hr0 Hx; cbv zeta; rewrite M4; exact (tlk_raw_slot _ _ _ _ Hlk k0 r0 x Hk0 Hr0 Hx).
    - intros k0 c0 s0 isB Hk0 Hc0 Hs0; cbv zeta; rewrite M4;
        destruct (tlk_op_slot _ _ _ _ Hlk k0 c0 s0 isB Hk0 Hc0 Hs0) as [Aw Ar]; split; [exact Aw|];
        intros rr re Hin; destruct (Ar rr re Hin) as (c' & Hc' & Err & Hle & Hkn);
        exists c'; rewrite M8; split_and; assumption.
    - intros k0 c0 Hk0 Hc0; destruct (M6 (tr_role k0 c0)) as [Hq Hp]; rewrite Hq, Hp;
        exact (tlk_wq _ _ _ _ Hlk k0 c0 Hk0 Hc0).
  Qed.

  Lemma tr_lock_inv_scx : forall r l t ck st ks p tail,
    tr_inv tp P st p ->
    tr_lock_inv t ck st ks ->
    forallb (is_scx_r (tr_AR tp) r) l = true ->
    p r = l ++ tail ->
    exists tr st' p',
      tr_ksched tp st ks p tr st' ks p' /\
      tr_inv tp P st' p' /\
      tr_lock_inv t ck st' ks /\
      (forall q, p' q = set_prog p r tail q).
  Proof.
    intros r l t ck st ks p tail Hinv Hlk Hscx Hpr;
      apply (tr_lock_inv_sc r l t ck st ks p tail Hinv Hlk); [|exact Hpr].
    rewrite forallb_forall in Hscx |- *; intros a Ha; exact (tr_scx_to_sc _ _ _ (Hscx a Ha)).
  Qed.

  (** ** 3. Init Phase ([tr_know_init]) *)

  Definition tr_prod_from_chunk (k g : nat) : list epoch_action :=
    flat_map (fun g' => tr_prod_chunk_acts tp P k g') (seq g (N - g)) ++
    flat_map (fun d => tr_prod_tail_step tp P k d) (seq 0 SR) ++
    trp_prod_post P k ++ (if tr_clustered tp then [csync L] else []).

  Definition tr_cons_from_tile (k c t : nat) : list epoch_action :=
    flat_map (fun t' => tr_cons_tile_acts tp P k c t') (seq t (T - t)) ++
    (if tr_store tp then [ActBulkWait (tr_role k c) 0] else []) ++
    trp_cons_post P k c ++ (if tr_clustered tp then [csync L] else []).

  Definition tr_cons_from_chunk (k c t ck : nat) : list epoch_action :=
    flat_map (fun ck' => tr_cons_chunk_acts tp P k c t ck') (seq ck (C - ck)) ++
    (if negb (tr_split tp) then [ActWgmmaWait (tr_role k c) 0] else []) ++
    tr_cons_vote_acts tp P k c t ++
    flat_map (tr_epi_item_acts tp k c) (trp_cons_tile_epi P k c t) ++
    tr_cons_from_tile k c (S t).

  Lemma tr_mbar_inits_step : forall k r_start count st ks p tail,
    k < NC -> r_start + count <= SR ->
    tr_inv tp P st p ->
    ks_ok st ks ->
    p (tr_prod k) =
      flat_map (fun r => [ActMbarInit (tr_prod k) (tr_mfull tp k r) 1;
                          ActMbarInit (tr_prod k) (tr_mempty tp k r) (tr_empty_arrivals tp)])
               (seq r_start count) ++ tail ->
    exists tr st' p',
      tr_ksched tp st ks p tr st' ks p' /\
      tr_inv tp P st' p' /\
      ks_ok st' ks /\
      (forall q, p' q = set_prog p (tr_prod k) tail q) /\
      es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
      es_role_threads st' = es_role_threads st /\ es_slots st' = es_slots st /\
      es_unfenced st' = es_unfenced st /\
      wgmma_q_eq st' st /\
      (forall q, own_epoch st q <= own_epoch st' q) /\
      (forall r0, r_start <= r0 < r_start + count ->
        (exists mb, es_mbars st' (tr_mfull tp k r0) = Some mb /\
          mb_init_role mb = tr_prod k /\ mb_init_arrivals mb = 1 /\
          mb_phase mb = 0 /\ mb_arrived mb = 0 /\ mb_pending_tx mb = 0 /\
          mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\ mb_phase_slots mb = []) /\
        (exists mb, es_mbars st' (tr_mempty tp k r0) = Some mb /\
          mb_init_role mb = tr_prod k /\ mb_init_arrivals mb = tr_empty_arrivals tp /\
          mb_phase mb = 0 /\ mb_arrived mb = 0 /\ mb_pending_tx mb = 0 /\
          mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\ mb_phase_slots mb = [])) /\
      (forall m, (forall r0, r_start <= r0 < r_start + count -> m <> tr_mfull tp k r0 /\ m <> tr_mempty tp k r0) ->
        es_mbars st' m = es_mbars st m).
  Proof.
    intros k r_start count; revert r_start; induction count as [|cnt IH]; intros r_start st ks p tail Hk Hle Hinv Hks Hpr.
    - cbn [seq flat_map app] in Hpr; exists [], st, p; split_and; try assumption; try constructor; try reflexivity; try lia; try exact (wgmma_q_eq_refl st).
      intro q; unfold set_prog; destruct (Nat.eqb_spec q (tr_prod k)) as [-> |]; [exact Hpr | reflexivity].
    - cbn [seq flat_map app] in Hpr.
      set (pr := tr_prod k) in *.
      set (a1 := ActMbarInit pr (tr_mfull tp k r_start) 1).
      set (a2 := ActMbarInit pr (tr_mempty tp k r_start) (tr_empty_arrivals tp)).
      set (rest1 := flat_map (fun r => [ActMbarInit pr (tr_mfull tp k r) 1;
                                        ActMbarInit pr (tr_mempty tp k r) (tr_empty_arrivals tp)]) (seq (S r_start) cnt) ++ tail).
      assert (Hrd1 : tr_ready tp st p a1 (set_prog p pr (a2 :: rest1))) by (eapply tr_ready_role; [exact Hpr | reflexivity]).
      destruct (tr_inv_step tp P Hwf Hpok st p a1 _ Hinv Hrd1) as [Hne1 Hnext1].
      destruct (non_trywait_step_some st a1 I Hne1) as [st1 Hs1].
      assert (Hks1 : ks_ok st1 ks)
        by (pose proof (tr_ks_ok_step tp st a1 st1 ks Hs1 Hks) as H; unfold tr_teach, a1 in H; destruct (tr_clustered tp) in H; exact H).
      specialize (Hnext1 st1 Hs1).
      assert (Hm1 : es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
                    es_role_threads st1 = es_role_threads st /\ es_slots st1 = es_slots st /\
                    es_unfenced st1 = es_unfenced st /\ wgmma_q_eq st1 st /\
                    (exists mb, es_mbars st1 (tr_mfull tp k r_start) = Some mb /\
                      mb_init_role mb = pr /\ mb_init_arrivals mb = 1 /\ mb_phase mb = 0 /\
                      mb_arrived mb = 0 /\ mb_pending_tx mb = 0 /\ mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\ mb_phase_slots mb = []) /\
                    (forall m, m <> tr_mfull tp k r_start -> es_mbars st1 m = es_mbars st m)).
      { unfold epoch_step in Hs1; destruct (act_wf st a1); [|discriminate]; unfold a1 in Hs1; cbn [epoch_step_core] in Hs1.
        destruct (es_mbars st (tr_mfull tp k r_start)); [discriminate|]; injection Hs1 as <-; split_and; try reflexivity.
        - intro q; cbn [es_roles upd_mbar]; destruct (Nat.eqb_spec q pr) as [->|Hne];
            [rewrite upd_role_same; split; reflexivity | rewrite upd_role_other by exact Hne; split; reflexivity].
        - eexists; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; repeat split; reflexivity.
        - intros m Hne; cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq _ _) Hne); reflexivity. }
      destruct Hm1 as (A1 & A2 & A3 & A4 & A5 & Awq1 & Amf & Amo1).
      set (p1 := set_prog p pr (a2 :: rest1)).
      assert (Hpr1 : p1 pr = a2 :: rest1) by (unfold p1, set_prog; rewrite Nat.eqb_refl; reflexivity).
      assert (Hrd2 : tr_ready tp st1 p1 a2 (set_prog p1 pr rest1)) by (eapply tr_ready_role; [exact Hpr1 | reflexivity]).
      destruct (tr_inv_step tp P Hwf Hpok st1 p1 a2 _ Hnext1 Hrd2) as [Hne2 Hnext2].
      destruct (non_trywait_step_some st1 a2 I Hne2) as [st2 Hs2].
      assert (Hks2 : ks_ok st2 ks)
        by (pose proof (tr_ks_ok_step tp st1 a2 st2 ks Hs2 Hks1) as H; unfold tr_teach, a2 in H; destruct (tr_clustered tp) in H; exact H).
      specialize (Hnext2 st2 Hs2).
      assert (Hm2 : es_n_roles st2 = es_n_roles st1 /\ es_n_slots st2 = es_n_slots st1 /\
                    es_role_threads st2 = es_role_threads st1 /\ es_slots st2 = es_slots st1 /\
                    es_unfenced st2 = es_unfenced st1 /\ wgmma_q_eq st2 st1 /\
                    (exists mb, es_mbars st2 (tr_mempty tp k r_start) = Some mb /\
                      mb_init_role mb = pr /\ mb_init_arrivals mb = tr_empty_arrivals tp /\ mb_phase mb = 0 /\
                      mb_arrived mb = 0 /\ mb_pending_tx mb = 0 /\ mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\ mb_phase_slots mb = []) /\
                    (forall m, m <> tr_mempty tp k r_start -> es_mbars st2 m = es_mbars st1 m)).
      { unfold epoch_step in Hs2; destruct (act_wf st1 a2); [|discriminate]; unfold a2 in Hs2; cbn [epoch_step_core] in Hs2.
        repeat match type of Hs2 with (if ?b then _ else _) = _ => destruct b; try discriminate | match ?x with _ => _ end = _ => destruct x; try discriminate end;
          injection Hs2 as <-; split_and; try reflexivity.
        - intro q; cbn [es_roles upd_mbar]; destruct (Nat.eqb_spec q pr) as [->|Hne];
            [rewrite upd_role_same; split; reflexivity | rewrite upd_role_other by exact Hne; split; reflexivity].
        - eexists; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; repeat split; reflexivity.
        - intros m Hne; cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq _ _) Hne); reflexivity. }
      destruct Hm2 as (B1 & B2 & B3 & B4 & B5 & Awq2 & Ame & Amo2).
      assert (Hpr2 : set_prog p1 pr rest1 pr = rest1) by (unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
      destruct (IH (S r_start) st2 ks (set_prog p1 pr rest1) tail Hk ltac:(lia) Hnext2 Hks2 Hpr2)
        as (tr3 & st3 & p3 & Hck3 & Hinv3 & Hks3 & Hp3 & C1 & C2 & C3 & C4 & C5 & Cwq & Cown & Cmb & Coth).
      exists ((a1, tr_act_phase tp st a1) :: (a2, tr_act_phase tp st1 a2) :: tr3), st3, p3.
      split_and; try assumption; try congruence; try exact (wgmma_q_eq_trans st st1 st3 (wgmma_q_eq_trans st1 st2 st3 Cwq Awq2) Awq1).
      + econstructor; [exact Hrd1 | exact Hs1 | unfold tr_needs_met, a1; destruct (tr_clustered tp); reflexivity|].
        replace (tr_teach tp st st1 ks a1) with ks by (unfold tr_teach, a1; destruct (tr_clustered tp); reflexivity).
        econstructor; [exact Hrd2 | exact Hs2 | unfold tr_needs_met, a2; destruct (tr_clustered tp); reflexivity|].
        replace (tr_teach tp st1 st2 ks a2) with ks by (unfold tr_teach, a2; destruct (tr_clustered tp); reflexivity).
        exact Hck3.
      + intro q; rewrite Hp3; unfold p1, set_prog; destruct (q =? pr); reflexivity.
      + intro q; pose proof (epoch_step_own_epoch_mono st a1 st1 q Hs1);
          pose proof (epoch_step_own_epoch_mono st1 a2 st2 q Hs2); pose proof (Cown q); lia.
      + intros r0 Hr0; destruct (Nat.eqb_spec r0 r_start) as [-> | Hne].
        * split.
          -- rewrite Coth by (intros r1 Hr1; split; unfold tr_mfull, tr_mempty, tr_n_mbars_cta; fold SR; lia).
             rewrite Amo2 by (unfold tr_mfull, tr_mempty, tr_n_mbars_cta; fold SR; lia); exact Amf.
          -- rewrite Coth by (intros r1 Hr1; split; unfold tr_mfull, tr_mempty, tr_n_mbars_cta; fold SR; lia); exact Ame.
        * apply Cmb; lia.
      + intros m Hm; rewrite Coth by (intros r1 Hr1; apply Hm; lia).
        rewrite Amo2 by (exact (proj2 (Hm r_start ltac:(lia)))).
        rewrite Amo1 by (exact (proj1 (Hm r_start ltac:(lia)))); reflexivity.
  Qed.

  Lemma tr_init_cta : forall k st ks p,
    k < NC ->
    tr_inv tp P st p ->
    ks_ok st ks ->
    (forall lr, lr < tr_n_roles_cta -> p (tr_role k lr) = tr_role_list tp P k lr) ->
    (forall r0, r0 < SR -> kn_init ks (tr_mfull tp k r0) = None /\ kn_init ks (tr_mempty tp k r0) = None) ->
    (forall m mb, es_mbars st m = Some mb -> mb_init_role mb <> tr_prod k) ->
    exists tr st' ks' p',
      tr_ksched tp st ks p tr st' ks' p' /\
      tr_inv tp P st' p' /\
      ks_ok st' ks' /\
      (forall lr, lr < tr_n_roles_cta ->
        p' (tr_role k lr) =
          (if tr_clustered tp then [csync L] else []) ++
          tr_role_body tp P k lr ++
          (if tr_clustered tp then [csync L] else [])) /\
      (forall q, (forall lr, lr < tr_n_roles_cta -> q <> tr_role k lr) -> p' q = p q) /\
      es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
      es_role_threads st' = es_role_threads st /\ es_slots st' = es_slots st /\
      es_unfenced st' = es_unfenced st /\
      wgmma_q_eq st' st /\
      (forall q, own_epoch st q <= own_epoch st' q) /\
      (forall r0, r0 < SR ->
        (exists mb, es_mbars st' (tr_mfull tp k r0) = Some mb /\
          mb_init_role mb = tr_prod k /\ mb_init_arrivals mb = 1 /\ mb_phase mb = 0 /\ mb_arrived mb = 0 /\
          mb_pending_tx mb = 0 /\ mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\ mb_phase_slots mb = []) /\
        (exists mb, es_mbars st' (tr_mempty tp k r0) = Some mb /\
          mb_init_role mb = tr_prod k /\ mb_init_arrivals mb = tr_empty_arrivals tp /\ mb_phase mb = 0 /\ mb_arrived mb = 0 /\
          mb_pending_tx mb = 0 /\ mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\ mb_phase_slots mb = []) /\
        (exists e f, kn_init ks' (tr_mfull tp k r0) = Some (tr_prod k, e, f) /\
          forall lr, lr < tr_n_roles_cta ->
            knows_mbar ks' (kn_all ks' (tr_role k lr)) (tr_mfull tp k r0) = true /\
            knows_mbar ks' (kn_lead ks' (tr_role k lr)) (tr_mfull tp k r0) = true) /\
        (exists e f, kn_init ks' (tr_mempty tp k r0) = Some (tr_prod k, e, f) /\
          forall lr, lr < tr_n_roles_cta ->
            knows_mbar ks' (kn_all ks' (tr_role k lr)) (tr_mempty tp k r0) = true /\
            knows_mbar ks' (kn_lead ks' (tr_role k lr)) (tr_mempty tp k r0) = true)) /\
      (forall m, (forall r0, r0 < SR -> m <> tr_mfull tp k r0 /\ m <> tr_mempty tp k r0) ->
        es_mbars st' m = es_mbars st m /\ kn_init ks' m = kn_init ks m) /\
      kn_rf ks' = kn_rf ks /\
      kn_env ks' = kn_env ks /\
      (forall q, (forall lr, lr < tr_n_roles_cta -> q <> tr_role k lr) ->
        kn_all ks' q = kn_all ks q /\ kn_lead ks' q = kn_lead ks q).
  Proof.
    intros k st ks p Hk Hinv Hks Hpr Hkni Hmbni.
    set (cl_pre := if tr_clustered tp then [csync L] else []).
    (* Step 1: producer init_sc *)
    assert (Hp_prod : p (tr_prod k) = trp_init_sc P k 2 ++
      (tr_mbar_init_acts tp k ++ [tr_bar0 k] ++ cl_pre ++ tr_prod_body tp P k ++ cl_pre)).
    { unfold tr_prod; rewrite Hpr by (unfold tr_n_roles_cta; lia); unfold tr_role_list, tr_role_init, tr_role_body, cl_pre;
        cbn [Nat.eqb Nat.ltb]; rewrite <- ?app_assoc; reflexivity. }
    destruct (tr_ksched_sc_list (tr_prod k) _ st ks p _ Hinv (trp_Hinit_sc tp P Hpok k 2 Hk ltac:(unfold tr_n_roles_cta; lia)) Hp_prod)
      as (tr1 & st1 & p1 & Hck1 & Hinv1 & Hp1 & A1 & A2 & A3 & A4 & A5 & Awq1 & A6 & A7).
    assert (Hks1 : ks_ok st1 ks)
      by (apply (ks_ok_lift_state st st1 ks); [intro q; rewrite A7; lia | intro m; unfold phase_of; rewrite A5; lia | exact A1 | exact Hks]).
    (* Step 2: producer mbar_inits *)
    assert (Hp1_prod : p1 (tr_prod k) =
      flat_map (fun r => [ActMbarInit (tr_prod k) (tr_mfull tp k r) 1;
                          ActMbarInit (tr_prod k) (tr_mempty tp k r) (tr_empty_arrivals tp)]) (seq 0 SR) ++
      (ActFenceMbarInit (tr_prod k) :: tr_bar0 k :: cl_pre ++ tr_prod_body tp P k ++ cl_pre)).
    { rewrite Hp1; unfold set_prog; rewrite Nat.eqb_refl; unfold tr_mbar_init_acts; rewrite <- ?app_assoc; reflexivity. }
    destruct (tr_mbar_inits_step k 0 SR st1 ks p1 _ Hk ltac:(lia) Hinv1 Hks1 Hp1_prod)
      as (tr2 & st2 & p2 & Hck2 & Hinv2 & Hks2 & Hp2 & B1 & B2 & B3 & B4 & B5 & Bwq & Bown & Bmb & Both).
    (* Step 3: producer ActFenceMbarInit *)
    set (af := ActFenceMbarInit (tr_prod k)).
    set (ptail := tr_bar0 k :: cl_pre ++ tr_prod_body tp P k ++ cl_pre).
    assert (Hp2_prod : p2 (tr_prod k) = af :: ptail) by (rewrite Hp2; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
    assert (Hrd_f : tr_ready tp st2 p2 af (set_prog p2 (tr_prod k) ptail)) by (eapply tr_ready_role; [exact Hp2_prod | reflexivity]).
    destruct (tr_inv_step tp P Hwf Hpok st2 p2 af _ Hinv2 Hrd_f) as [Hne_f Hnext_f].
    destruct (non_trywait_step_some st2 af I Hne_f) as [st3 Hs3].
    set (ks3 := tr_teach tp st2 st3 ks af).
    assert (Hks3 : ks_ok st3 ks3) by (exact (tr_ks_ok_step tp st2 af st3 ks Hs3 Hks2)).
    specialize (Hnext_f st3 Hs3).
    assert (Hf_meta : es_n_roles st3 = es_n_roles st2 /\ es_n_slots st3 = es_n_slots st2 /\
                      es_role_threads st3 = es_role_threads st2 /\ es_slots st3 = es_slots st2 /\
                      es_unfenced st3 = es_unfenced st2 /\ wgmma_q_eq st3 st2 /\ (forall q, own_epoch st3 q = own_epoch st2 q) /\
                      (forall r0, r0 < SR ->
                        (exists mb, es_mbars st3 (tr_mfull tp k r0) = Some mb /\
                          mb_init_role mb = tr_prod k /\ mb_init_arrivals mb = 1 /\ mb_phase mb = 0 /\ mb_arrived mb = 0 /\
                          mb_pending_tx mb = 0 /\ mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\ mb_phase_slots mb = []) /\
                        (exists mb, es_mbars st3 (tr_mempty tp k r0) = Some mb /\
                          mb_init_role mb = tr_prod k /\ mb_init_arrivals mb = tr_empty_arrivals tp /\ mb_phase mb = 0 /\ mb_arrived mb = 0 /\
                          mb_pending_tx mb = 0 /\ mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\ mb_phase_slots mb = [])) /\
                      (forall m, (forall r0, r0 < SR -> m <> tr_mfull tp k r0 /\ m <> tr_mempty tp k r0) ->
                        es_mbars st3 m = es_mbars st2 m)).
    { unfold epoch_step in Hs3; destruct (act_wf st2 af); [|discriminate]; unfold af in Hs3; cbn [epoch_step_core] in Hs3.
      injection Hs3 as <-; split_and; try reflexivity; try exact (wgmma_q_eq_refl st2).
      - intros r0 Hr0; destruct (Bmb r0 ltac:(lia)) as [(mbf & Ef & Er & Eia & Ep & Ea & Etx & Ei & Ec & Eps) (mbe & Ee & Eer & Eeia & Eep & Eea & Eetx & Eei & Eec & Eeps)];
          split; cbn [es_mbars]; [rewrite Ef, Er, Nat.eqb_refl; eexists; split_and; try reflexivity; assumption
                                 |rewrite Ee, Eer, Nat.eqb_refl; eexists; split_and; try reflexivity; assumption].
      - intros m Hm; cbn [es_mbars]; destruct (es_mbars st2 m) as [mb|] eqn:Em; [|reflexivity].
        assert (Hst_m : es_mbars st m = Some mb) by (rewrite <- A5, <- (Both m (fun r0 Hr0 => Hm r0 ltac:(lia))); exact Em).
        rewrite (proj2 (Nat.eqb_neq _ _) (Hmbni m mb Hst_m)); reflexivity. }
    destruct Hf_meta as (C1 & C2 & C3 & C4 & C5 & Cwq & Cown & Cmb & Coth).
    (* Step 4: consumer 0 and consumer 1 init_sc *)
    set (p3 := set_prog p2 (tr_prod k) ptail).
    assert (Hp3_c0 : p3 (tr_role k 0) = trp_init_sc P k 0 ++ (tr_bar0 k :: cl_pre ++ tr_cons_body tp P k 0 ++ cl_pre)).
    { unfold p3, set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hp2;
        unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hp1;
        unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hpr by (unfold tr_n_roles_cta; lia).
      unfold tr_role_list, tr_role_init, tr_role_body, cl_pre; cbn [Nat.eqb Nat.ltb app]; rewrite <- ?app_assoc; reflexivity. }
    destruct (tr_ksched_sc_list (tr_role k 0) _ st3 ks3 p3 _ Hnext_f (trp_Hinit_sc tp P Hpok k 0 Hk ltac:(unfold tr_n_roles_cta; lia)) Hp3_c0)
      as (tr4a & st4a & p4a & Hck4a & Hinv4a & Hp4a & D1a & D2a & D3a & D4a & D5a & Dwqa & D6a & D7a).
    assert (Hp4a_c1 : p4a (tr_role k 1) = trp_init_sc P k 1 ++ (tr_bar0 k :: cl_pre ++ tr_cons_body tp P k 1 ++ cl_pre)).
    { rewrite Hp4a; unfold p3, set_prog;
        rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite
                (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hp2;
        unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hp1;
        unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hpr by (unfold tr_n_roles_cta; lia).
      unfold tr_role_list, tr_role_init, tr_role_body, cl_pre; cbn [Nat.eqb Nat.ltb app]; rewrite <- ?app_assoc; reflexivity. }
    destruct (tr_ksched_sc_list (tr_role k 1) _ st4a ks3 p4a _ Hinv4a (trp_Hinit_sc tp P Hpok k 1 Hk ltac:(unfold tr_n_roles_cta; lia)) Hp4a_c1)
      as (tr4b & st4 & p4 & Hck4b & Hinv4 & Hp4 & D1b & D2b & D3b & D4b & D5b & Dwqb & D6b & D7b).
    assert (Hks4 : ks_ok st4 ks3)
      by (apply (ks_ok_lift_state st3 st4 ks3); [intro q; rewrite D7b, D7a; lia | intro m; unfold phase_of; rewrite D5b, D5a; lia | congruence | exact Hks3]).
    (* Step 5: CTA bar0 *)
    assert (Hp4_bar : forall lr, lr < tr_n_roles_cta ->
      p4 (tr_role k lr) = tr_bar0 k :: cl_pre ++ tr_role_body tp P k lr ++ cl_pre).
    { intros lr Hlr; destruct lr as [|[|[|?]]]; try (unfold tr_n_roles_cta in Hlr; lia).
      - rewrite Hp4; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hp4a;
          unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
      - rewrite Hp4; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
      - rewrite Hp4; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hp4a;
          unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia);
          unfold p3, set_prog; unfold tr_prod; rewrite Nat.eqb_refl; reflexivity. }
    assert (Hrd_b : tr_ready tp st4 p4 (tr_bar0 k) (pass_barrier p4 (tr_cta_roles k))).
    { unfold tr_bar0; apply tr_ready_bar; [unfold tr_cta_roles; discriminate|].
      intros q Hin; unfold tr_cta_roles in Hin;
        destruct Hin as [<- | [<- | [<- | []]]]; eexists; apply Hp4_bar; unfold tr_n_roles_cta; lia. }
    destruct (tr_inv_step tp P Hwf Hpok st4 p4 (tr_bar0 k) _ Hinv4 Hrd_b) as [Hne_b Hnext_b].
    destruct (non_trywait_step_some st4 (tr_bar0 k) I Hne_b) as [st5 Hs5].
    set (ks5 := tr_teach tp st4 st5 ks3 (tr_bar0 k)).
    assert (Hks5 : ks_ok st5 ks5) by (exact (tr_ks_ok_step tp st4 (tr_bar0 k) st5 ks3 Hs5 Hks4)).
    specialize (Hnext_b st5 Hs5).
    assert (Hb_meta : es_n_roles st5 = es_n_roles st4 /\ es_n_slots st5 = es_n_slots st4 /\
                      es_role_threads st5 = es_role_threads st4 /\ es_slots st5 = es_slots st4 /\
                      es_mbars st5 = es_mbars st4 /\ es_unfenced st5 = es_unfenced st4 /\ wgmma_q_eq st5 st4).
    { unfold epoch_step in Hs5; destruct (act_wf st4 (tr_bar0 k)); [|discriminate]; unfold tr_bar0 in Hs5; cbn [epoch_step_core] in Hs5.
      destruct (bar_ok st4 _ _ _); [|discriminate]; injection Hs5 as <-.
      destruct (bar_sync_keeps_queues (bar_bind st4 (tr_bar0_id k) (tr_cta_roles k) tr_cta_threads) (tr_cta_roles k) 0)
        as (_ & _ & _ & Msl & Mmb & _ & _ & Munf & Mnr & Mns & Mth).
      split_and; try (unfold bar_bind in *; destruct (es_bars st4 (tr_bar0_id k)); cbn in *; assumption).
      intro q; destruct (bar_sync_keeps_queues (bar_bind st4 (tr_bar0_id k) (tr_cta_roles k) tr_cta_threads) (tr_cta_roles k) q) as [Hq1 [Hq2 _]];
        unfold bar_bind in *; destruct (es_bars st4 (tr_bar0_id k)); cbn in *; split; assumption. }
    destruct Hb_meta as (E1 & E2 & E3 & E4 & E5 & E6 & Ewq).
    exists (tr1 ++ tr2 ++ [(af, tr_act_phase tp st2 af)] ++ tr4a ++ tr4b ++ [(tr_bar0 k, tr_act_phase tp st4 (tr_bar0 k))]),
           st5, ks5, (pass_barrier p4 (tr_cta_roles k)).
    split_and; try assumption; try congruence;
      try exact (wgmma_q_eq_trans st st4 st5 Ewq (wgmma_q_eq_trans st st3 st4 (wgmma_q_eq_trans st3 st4a st4 Dwqb Dwqa) (wgmma_q_eq_trans st st2 st3 Cwq (wgmma_q_eq_trans st st1 st2 Bwq Awq1)))).
    - eapply tr_ksched_trans; [exact Hck1|]; eapply tr_ksched_trans; [exact Hck2|].
      eapply tr_ksched_trans; [apply tr_ksched_one; [exact Hrd_f | exact Hs3 | unfold tr_needs_met, af; destruct (tr_clustered tp); reflexivity]|].
      eapply tr_ksched_trans; [exact Hck4a|]; eapply tr_ksched_trans; [exact Hck4b|].
      apply tr_ksched_one; [exact Hrd_b | exact Hs5 | unfold tr_needs_met, tr_bar0; destruct (tr_clustered tp); reflexivity].
    - intros lr Hlr; unfold pass_barrier;
        assert (Hin : In (tr_role k lr) (tr_cta_roles k)) by (unfold tr_cta_roles; destruct lr as [|[|[|?]]]; cbn; auto; unfold tr_n_roles_cta in Hlr; lia);
        rewrite (proj2 (nat_in_list_true_iff _ _) Hin), (Hp4_bar lr Hlr); reflexivity.
    - intros q Hq; unfold pass_barrier;
        assert (Hni : ~ In q (tr_cta_roles k)) by (intro Hin; unfold tr_cta_roles in Hin; destruct Hin as [<- | [<- | [<- | []]]]; [exact (Hq 0 ltac:(unfold tr_n_roles_cta; lia) eq_refl) | exact (Hq 1 ltac:(unfold tr_n_roles_cta; lia) eq_refl) | exact (Hq 2 ltac:(unfold tr_n_roles_cta; lia) eq_refl)]).
      rewrite (proj2 (nat_in_list_false_iff _ _) Hni), Hp4; unfold set_prog;
        rewrite (proj2 (Nat.eqb_neq _ _) (Hq 1 ltac:(unfold tr_n_roles_cta; lia))), Hp4a; unfold set_prog;
        rewrite (proj2 (Nat.eqb_neq _ _) (Hq 0 ltac:(unfold tr_n_roles_cta; lia))); unfold p3, set_prog, tr_prod;
        rewrite (proj2 (Nat.eqb_neq _ _) (Hq 2 ltac:(unfold tr_n_roles_cta; lia))), Hp2; unfold set_prog, tr_prod;
        rewrite (proj2 (Nat.eqb_neq _ _) (Hq 2 ltac:(unfold tr_n_roles_cta; lia))), Hp1; unfold set_prog, tr_prod;
        rewrite (proj2 (Nat.eqb_neq _ _) (Hq 2 ltac:(unfold tr_n_roles_cta; lia))); reflexivity.
    - intro q; pose proof (epoch_step_own_epoch_mono st4 (tr_bar0 k) st5 q Hs5);
        rewrite D7b, D7a, Cown in H; pose proof (Bown q); rewrite A7 in H0; lia.
    - intros r0 Hr0; destruct (Cmb r0 Hr0) as [Hmf Hme]; split_and;
        try (rewrite E5, D5b, D5a; exact Hmf); try (rewrite E5, D5b, D5a; exact Hme).
      + destruct (Bmb r0 ltac:(lia)) as [(mbf & Emf & Erf & _) _].
        exists (own_epoch st2 (tr_prod k)), (S (kn_fence ks (tr_prod k))).
        assert (Hki : kn_init ks5 (tr_mfull tp k r0) = Some (tr_prod k, own_epoch st2 (tr_prod k), S (kn_fence ks (tr_prod k)))).
        { unfold ks5, ks3, af, tr_bar0, tr_teach; destruct (tr_clustered tp); cbn [cluster_teach_mc cluster_teach teach set_kn set_fence kn_init];
            rewrite (proj1 (Hkni r0 Hr0)), Emf, Erf, Nat.eqb_refl; reflexivity. }
        split; [exact Hki|]; intros lr Hlr; unfold knows_mbar; rewrite Hki;
          assert (Hin_lr : In (tr_role k lr) (tr_cta_roles k)) by (unfold tr_cta_roles; destruct lr as [|[|[|?]]]; cbn; auto; unfold tr_n_roles_cta in Hlr; lia);
          assert (Hin_p : In (tr_prod k) (tr_cta_roles k)) by (unfold tr_prod, tr_cta_roles; cbn; auto);
          assert (Hacc : own_epoch st2 (tr_prod k) <= count_of (fold_left (fun k0 r => know_join (role_gives st4 ks3 r) k0) (tr_cta_roles k) []) (FAcc (tr_prod k)))
            by (eapply Nat.le_trans; [|apply (count_of_fold_join_ge_in _ _ _ (tr_prod k) _ Hin_p)]; eapply Nat.le_trans; [|apply count_of_role_gives_acc]; rewrite D7b, D7a, Cown; lia);
          assert (Hfn : S (kn_fence ks (tr_prod k)) <= count_of (fold_left (fun k0 r => know_join (role_gives st4 ks3 r) k0) (tr_cta_roles k) []) (FFence (tr_prod k)))
            by (eapply Nat.le_trans; [|apply (count_of_fold_join_ge_in _ _ _ (tr_prod k) _ Hin_p)]; eapply Nat.le_trans; [|apply count_of_role_gives_fence]; unfold ks3, af, tr_teach; destruct (tr_clustered tp); cbn [cluster_teach_mc cluster_teach teach set_fence kn_fence]; unfold upd; rewrite Nat.eqb_refl; lia);
          split; (unfold ks5, tr_bar0, tr_teach; destruct (tr_clustered tp); cbn [cluster_teach_mc cluster_teach teach set_kn kn_all kn_lead];
                  rewrite (proj2 (nat_in_list_true_iff _ _) Hin_lr); apply andb_true_intro; split; unfold knows; apply Nat.leb_le; assumption).
      + destruct (Bmb r0 ltac:(lia)) as [_ (mbe & Eme & Ere & _)].
        exists (own_epoch st2 (tr_prod k)), (S (kn_fence ks (tr_prod k))).
        assert (Hki : kn_init ks5 (tr_mempty tp k r0) = Some (tr_prod k, own_epoch st2 (tr_prod k), S (kn_fence ks (tr_prod k)))).
        { unfold ks5, ks3, af, tr_bar0, tr_teach; destruct (tr_clustered tp); cbn [cluster_teach_mc cluster_teach teach set_kn set_fence kn_init];
            rewrite (proj2 (Hkni r0 Hr0)), Eme, Ere, Nat.eqb_refl; reflexivity. }
        split; [exact Hki|]; intros lr Hlr; unfold knows_mbar; rewrite Hki;
          assert (Hin_lr : In (tr_role k lr) (tr_cta_roles k)) by (unfold tr_cta_roles; destruct lr as [|[|[|?]]]; cbn; auto; unfold tr_n_roles_cta in Hlr; lia);
          assert (Hin_p : In (tr_prod k) (tr_cta_roles k)) by (unfold tr_prod, tr_cta_roles; cbn; auto);
          assert (Hacc : own_epoch st2 (tr_prod k) <= count_of (fold_left (fun k0 r => know_join (role_gives st4 ks3 r) k0) (tr_cta_roles k) []) (FAcc (tr_prod k)))
            by (eapply Nat.le_trans; [|apply (count_of_fold_join_ge_in _ _ _ (tr_prod k) _ Hin_p)]; eapply Nat.le_trans; [|apply count_of_role_gives_acc]; rewrite D7b, D7a, Cown; lia);
          assert (Hfn : S (kn_fence ks (tr_prod k)) <= count_of (fold_left (fun k0 r => know_join (role_gives st4 ks3 r) k0) (tr_cta_roles k) []) (FFence (tr_prod k)))
            by (eapply Nat.le_trans; [|apply (count_of_fold_join_ge_in _ _ _ (tr_prod k) _ Hin_p)]; eapply Nat.le_trans; [|apply count_of_role_gives_fence]; unfold ks3, af, tr_teach; destruct (tr_clustered tp); cbn [cluster_teach_mc cluster_teach teach set_fence kn_fence]; unfold upd; rewrite Nat.eqb_refl; lia);
          split; (unfold ks5, tr_bar0, tr_teach; destruct (tr_clustered tp); cbn [cluster_teach_mc cluster_teach teach set_kn kn_all kn_lead];
                  rewrite (proj2 (nat_in_list_true_iff _ _) Hin_lr); apply andb_true_intro; split; unfold knows; apply Nat.leb_le; assumption).
    - intros m Hm; split; [rewrite E5, D5b, D5a, Coth, Both, A5 by (intros r0 Hr0; apply Hm; lia); reflexivity|].
      unfold ks5, ks3, af, tr_bar0, tr_teach; destruct (tr_clustered tp); cbn [cluster_teach_mc cluster_teach teach set_kn set_fence kn_init];
        (destruct (kn_init ks m); [reflexivity|];
         rewrite Both, A5 by (intros r0 Hr0; apply Hm; lia); destruct (es_mbars st m) as [mb|] eqn:Em; [|reflexivity];
         rewrite (proj2 (Nat.eqb_neq _ _) (Hmbni m mb Em)); reflexivity).
    - unfold ks5, ks3, af, tr_bar0, tr_teach; destruct (tr_clustered tp); reflexivity.
    - unfold ks5, ks3, af, tr_bar0, tr_teach; destruct (tr_clustered tp); reflexivity.
    - intros q Hq;
        assert (Hni : ~ In q (tr_cta_roles k)) by (intro Hin; unfold tr_cta_roles in Hin; destruct Hin as [<- | [<- | [<- | []]]]; [exact (Hq 0 ltac:(unfold tr_n_roles_cta; lia) eq_refl) | exact (Hq 1 ltac:(unfold tr_n_roles_cta; lia) eq_refl) | exact (Hq 2 ltac:(unfold tr_n_roles_cta; lia) eq_refl)]).
      unfold ks5, ks3, af, tr_bar0, tr_teach; destruct (tr_clustered tp); cbn [cluster_teach_mc cluster_teach teach set_kn set_fence kn_all kn_lead];
        rewrite (proj2 (nat_in_list_false_iff _ _) Hni); split; reflexivity.
  Qed.

  (** Establish [tr_lock_inv 0 0] at the entry of tile 0 (after init + [csync] + pre-tile scalars). *)
  Lemma tr_know_init :
    exists tr st ks p,
      tr_ksched tp (tr_st0 tp) kstate0 (tr_progs tp P) tr st ks p /\
      tr_inv tp P st p /\
      tr_lock_inv 0 0 st ks /\
      (forall k, k < NC -> p (tr_prod k) = tr_prod_from_chunk k 0) /\
      (forall k c, k < NC -> c < 2 -> p (tr_role k c) = tr_cons_from_tile k c 0) /\
      (forall r, NC * tr_n_roles_cta <= r -> p r = []).
  Proof.
    assert (Hpre_to_lock : forall st0 ks0 p0,
      tr_inv tp P st0 p0 ->
      tr_lock_inv 0 0 st0 ks0 ->
      (forall k, k < NC -> p0 (tr_prod k) = trp_prod_pre P k ++ tr_prod_from_chunk k 0) ->
      (forall k c, k < NC -> c < 2 -> p0 (tr_role k c) = trp_cons_pre P k c ++ tr_cons_from_tile k c 0) ->
      (forall r, NC * tr_n_roles_cta <= r -> p0 r = []) ->
      exists tr st ks p,
        tr_ksched tp st0 ks0 p0 tr st ks p /\
        tr_inv tp P st p /\
        tr_lock_inv 0 0 st ks /\
        (forall k, k < NC -> p (tr_prod k) = tr_prod_from_chunk k 0) /\
        (forall k c, k < NC -> c < 2 -> p (tr_role k c) = tr_cons_from_tile k c 0) /\
        (forall r, NC * tr_n_roles_cta <= r -> p r = [])).
    { intros st0 ks0 p0 Hinv0 Hlk0 Hpp0 Hpc0 Hoob0.
      assert (Hrun_cta : forall k st1 p1, k < NC ->
        tr_inv tp P st1 p1 -> tr_lock_inv 0 0 st1 ks0 ->
        p1 (tr_prod k) = trp_prod_pre P k ++ tr_prod_from_chunk k 0 ->
        p1 (tr_role k 0) = trp_cons_pre P k 0 ++ tr_cons_from_tile k 0 0 ->
        p1 (tr_role k 1) = trp_cons_pre P k 1 ++ tr_cons_from_tile k 1 0 ->
        exists tr st2 p2,
          tr_ksched tp st1 ks0 p1 tr st2 ks0 p2 /\
          tr_inv tp P st2 p2 /\ tr_lock_inv 0 0 st2 ks0 /\
          p2 (tr_prod k) = tr_prod_from_chunk k 0 /\
          p2 (tr_role k 0) = tr_cons_from_tile k 0 0 /\
          p2 (tr_role k 1) = tr_cons_from_tile k 1 0 /\
          (forall q, q <> tr_prod k -> q <> tr_role k 0 -> q <> tr_role k 1 -> p2 q = p1 q)).
      { intros k st1 p1 Hk Hi1 Hl1 Hp_p Hp_c0 Hp_c1.
        destruct (tr_lock_inv_sc (tr_prod k) _ 0 0 st1 ks0 p1 _ Hi1 Hl1 (trp_Hprod_pre tp P Hpok k Hk) Hp_p)
          as (tr_a & st_a & p_a & Hka & Hia & Hla & Hpa).
        assert (Hp_a0 : p_a (tr_role k 0) = trp_cons_pre P k 0 ++ tr_cons_from_tile k 0 0)
          by (rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact Hp_c0).
        destruct (tr_lock_inv_sc (tr_role k 0) _ 0 0 st_a ks0 p_a _ Hia Hla (trp_Hcons_pre tp P Hpok k 0 Hk ltac:(lia)) Hp_a0)
          as (tr_b & st_b & p_b & Hkb & Hib & Hlb & Hpb).
        assert (Hp_b1 : p_b (tr_role k 1) = trp_cons_pre P k 1 ++ tr_cons_from_tile k 1 0)
          by (rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact Hp_c1).
        destruct (tr_lock_inv_sc (tr_role k 1) _ 0 0 st_b ks0 p_b _ Hib Hlb (trp_Hcons_pre tp P Hpok k 1 Hk ltac:(lia)) Hp_b1)
          as (tr_c & st_c & p_c & Hkc & Hic & Hlc & Hpc).
        exists (tr_a ++ tr_b ++ tr_c), st_c, p_c; split_and; try assumption.
        - eapply tr_ksched_trans; [exact Hka | eapply tr_ksched_trans; [exact Hkb | exact Hkc]].
        - rewrite Hpc; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hpa; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
        - rewrite Hpc; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hpb; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
        - rewrite Hpc; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
        - intros q H1 H2 H3; rewrite Hpc; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) H3), Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) H2), Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) H1); reflexivity. }
      destruct (Hrun_cta 0 st0 p0 ltac:(destruct tr_HNC; lia) Hinv0 Hlk0 (Hpp0 0 ltac:(destruct tr_HNC; lia)) (Hpc0 0 0 ltac:(destruct tr_HNC; lia) ltac:(lia)) (Hpc0 0 1 ltac:(destruct tr_HNC; lia) ltac:(lia)))
        as (tr1 & st1 & p1 & Hk1 & Hi1 & Hl1 & H1p & H1c0 & H1c1 & H1o).
      destruct tr_HNC as [HNC1 | HNC2].
      - exists tr1, st1, ks0, p1; split_and; try assumption.
        + intros k Hk; replace k with 0 by lia; exact H1p.
        + intros k c Hk Hc; replace k with 0 by lia; destruct c as [|[|?]]; [exact H1c0 | exact H1c1 | lia].
        + intros r Hr; rewrite H1o by (unfold tr_prod, tr_role, tr_n_roles_cta in *; lia); exact (Hoob0 r Hr).
      - assert (H1_p1 : p1 (tr_prod 1) = trp_prod_pre P 1 ++ tr_prod_from_chunk 1 0)
          by (rewrite H1o by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); apply Hpp0; lia).
        assert (H1_c10 : p1 (tr_role 1 0) = trp_cons_pre P 1 0 ++ tr_cons_from_tile 1 0 0)
          by (rewrite H1o by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); apply Hpc0; lia).
        assert (H1_c11 : p1 (tr_role 1 1) = trp_cons_pre P 1 1 ++ tr_cons_from_tile 1 1 0)
          by (rewrite H1o by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); apply Hpc0; lia).
        destruct (Hrun_cta 1 st1 p1 ltac:(lia) Hi1 Hl1 H1_p1 H1_c10 H1_c11)
          as (tr2 & st2 & p2 & Hk2 & Hi2 & Hl2 & H2p & H2c0 & H2c1 & H2o).
        exists (tr1 ++ tr2), st2, ks0, p2; split_and; try assumption.
        + eapply tr_ksched_trans; [exact Hk1 | exact Hk2].
        + intros k Hk; destruct k as [|[|?]]; [rewrite H2o by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact H1p | exact H2p | lia].
        + intros k c Hk Hc; destruct k as [|[|?]]; try lia; destruct c as [|[|?]]; try lia;
            try (rewrite H2o by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); first [exact H1c0 | exact H1c1]);
            first [exact H2c0 | exact H2c1].
        + intros r Hr; rewrite H2o by (unfold tr_prod, tr_role, tr_n_roles_cta in *; lia);
            rewrite H1o by (unfold tr_prod, tr_role, tr_n_roles_cta in *; lia); exact (Hoob0 r Hr). }
    (* Run init_cta for CTA 0 (and CTA 1 + csync if clustered) *)
    pose proof (tr_inv_init tp P Hpok) as Hinv0.
    pose proof (ks_ok_init (tr_st0 tp)) as Hks0.
    destruct (tr_init_cta 0 (tr_st0 tp) kstate0 (tr_progs tp P) ltac:(destruct tr_HNC; lia) Hinv0 Hks0
                (fun lr Hlr => tr_progs_in_bounds tp P 0 lr ltac:(destruct tr_HNC; lia) Hlr)
                (fun _ _ => conj eq_refl eq_refl)
                ltac:(intros m mb Em; discriminate))
      as (tr0 & st1 & ks1 & p1 & Hk0 & Hi1 & Hks1 & Hp1_0 & Hp1_o & M1 & M2 & M3 & M4 & M5 & Mwq1 & _ & Hmb1 & Hoth1 & Hrf1 & Henv1 & _).
    destruct (tr_clustered tp) eqn:Hcl.
    - (* 2-CTA Cluster: init CTA 1, then csync L *)
      assert (HNC2 : NC = 2) by (unfold NC, tr_n_ctas; rewrite Hcl; reflexivity).
      assert (Hkni1 : forall r0, r0 < SR -> kn_init ks1 (tr_mfull tp 1 r0) = None /\ kn_init ks1 (tr_mempty tp 1 r0) = None).
      { intros r0 Hr0; split;
          [rewrite (proj2 (Hoth1 (tr_mfull tp 1 r0) ltac:(intros r1 Hr1; unfold tr_mfull, tr_mempty, tr_n_mbars_cta; fold SR; lia))); reflexivity
          |rewrite (proj2 (Hoth1 (tr_mempty tp 1 r0) ltac:(intros r1 Hr1; unfold tr_mfull, tr_mempty, tr_n_mbars_cta; fold SR; lia))); reflexivity]. }
      assert (Hmbni1 : forall m mb, es_mbars st1 m = Some mb -> mb_init_role mb <> tr_prod 1).
      { intros m mb Em; destruct (tr_mbar_dec tp P Hwf m) as [(k0 & r0 & Hk0' & Hr0 & ->) | [(k0 & r0 & Hk0' & Hr0 & ->) | Hothm]].
        - destruct k0 as [|[|?]]; try lia.
          + destruct (Hmb1 r0 Hr0) as [(mbf & Ef & Er & _) _]; rewrite Ef in Em; injection Em as <-; rewrite Er; unfold tr_prod, tr_role, tr_n_roles_cta; lia.
          + rewrite (proj1 (Hoth1 (tr_mfull tp 1 r0) ltac:(intros r1 Hr1; unfold tr_mfull, tr_mempty, tr_n_mbars_cta; fold SR; lia))) in Em; discriminate.
        - destruct k0 as [|[|?]]; try lia.
          + destruct (Hmb1 r0 Hr0) as [_ [(mbe & Ee & Er & _) _]]; rewrite Ee in Em; injection Em as <-; rewrite Er; unfold tr_prod, tr_role, tr_n_roles_cta; lia.
          + rewrite (proj1 (Hoth1 (tr_mempty tp 1 r0) ltac:(intros r1 Hr1; unfold tr_mfull, tr_mempty, tr_n_mbars_cta; fold SR; lia))) in Em; discriminate.
        - rewrite (proj1 (Hoth1 m ltac:(intros r1 Hr1; exact (Hothm 0 r1 ltac:(lia) Hr1)))) in Em; discriminate. }
      destruct (tr_init_cta 1 st1 ks1 p1 ltac:(lia) Hi1 Hks1
                  (fun lr Hlr => eq_trans (Hp1_o (tr_role 1 lr) (fun lr0 Hlr0 Heq => ltac:(unfold tr_role, tr_n_roles_cta in *; lia)))
                                          (tr_progs_in_bounds tp P 1 lr ltac:(unfold tr_n_ctas; rewrite Hcl; lia) Hlr))
                  Hkni1 Hmbni1)
        as (tr1 & st2 & ks2 & p2 & Hk1 & Hi2 & Hks2 & Hp2_1 & Hp2_o & N1 & N2 & N3 & N4 & N5 & Nwq2 & _ & Hmb2 & Hoth2 & Hrf2 & Henv2 & Hk2o).
      (* Step: csync L across all 6 roles *)
      set (ac := csync L).
      assert (Hac_eq : ac = ActClusterSync (PtxClusterWf.all_roles L) (2 * tr_cta_threads)) by reflexivity.
      assert (Hin_cl : forall q, q < 6 <-> In q (PtxClusterWf.all_roles L))
        by (intro q; unfold PtxClusterWf.all_roles, L, tr_layout; cbn; lia).
      assert (Hp2_all : forall k lr, k < 2 -> lr < tr_n_roles_cta ->
        p2 (tr_role k lr) = ac :: tr_role_body tp P k lr ++ [ac]).
      { intros k lr Hk Hlr; destruct k as [|[|?]]; try lia.
        - rewrite Hp2_o by (intros lr0 Hlr0; unfold tr_role, tr_n_roles_cta in *; lia); rewrite Hp1_0 by exact Hlr; rewrite ?Hcl; reflexivity.
        - rewrite Hp2_1 by exact Hlr; rewrite ?Hcl; reflexivity. }
      assert (Hrd_cs : tr_ready tp st2 p2 ac (pass_barrier p2 (PtxClusterWf.all_roles L))).
      { rewrite Hac_eq; apply tr_ready_cluster; [exact Hcl | unfold PtxClusterWf.all_roles, L, tr_layout; cbn; discriminate|].
        intros q Hin; apply Hin_cl in Hin;
          destruct (tr_role_decomp tp P q ltac:(unfold tr_n_roles_cta; lia)) as [(k & Hk & ->) | (k & c & Hk & Hc & ->)];
          eexists; [apply (Hp2_all k 2 ltac:(lia) ltac:(unfold tr_n_roles_cta; lia)) | apply (Hp2_all k c ltac:(lia) ltac:(unfold tr_n_roles_cta; lia))]. }
      destruct (tr_inv_step tp P Hwf Hpok st2 p2 ac _ Hi2 Hrd_cs) as [Hne_cs Hnext_cs].
      destruct (non_trywait_step_some st2 ac I Hne_cs) as [st3 Hs3].
      set (ks3 := tr_teach tp st2 st3 ks2 ac).
      assert (Hks3 : ks_ok st3 ks3) by (exact (tr_ks_ok_step tp st2 ac st3 ks2 Hs3 Hks2)).
      specialize (Hnext_cs st3 Hs3).
      assert (Hcs_meta : es_n_roles st3 = es_n_roles st2 /\ es_n_slots st3 = es_n_slots st2 /\
                         es_role_threads st3 = es_role_threads st2 /\ es_slots st3 = es_slots st2 /\
                         es_mbars st3 = es_mbars st2 /\ es_unfenced st3 = es_unfenced st2 /\ wgmma_q_eq st3 st2).
      { unfold epoch_step in Hs3; destruct (act_wf st2 ac); [|discriminate]; rewrite Hac_eq in Hs3; cbn [epoch_step_core] in Hs3;
          destruct (tma_quiet st2); [|discriminate]; injection Hs3 as <-.
        destruct (bar_sync_keeps_queues st2 (PtxClusterWf.all_roles L) 0) as (_ & _ & _ & Xsl & Xmb & _ & _ & Xuf & Xnr & Xns & Xth);
          split_and; try assumption.
        intro q; destruct (bar_sync_keeps_queues st2 (PtxClusterWf.all_roles L) q) as [Hq1 [Hq2 _]]; split; assumption. }
      destruct Hcs_meta as (E1 & E2 & E3 & E4 & E5 & E6 & Ewq).
      assert (Hlk3 : tr_lock_inv 0 0 st3 ks3).
      { constructor; try exact Hks3; try (split_and; [rewrite E1, N1, M1; reflexivity | rewrite E2, N2, M2; reflexivity | rewrite E3, N3, M3; reflexivity]).
        - rewrite E6, N5, M5; reflexivity.
        - intro s0; rewrite E4, N4, M4; discriminate.
        - intros e v Hin; unfold ks3, ac, csync, tr_teach in Hin; rewrite Hcl in Hin; cbn [cluster_teach_mc cluster_teach set_kn kn_env] in Hin; rewrite Henv2, Henv1 in Hin; destruct Hin.
        - intros k r Hk Hr; destruct k as [|[|?]]; try lia.
          + destruct (Hmb1 r Hr) as (_ & _ & (ef & ff & Ef & _) & (ee & fe & Ee & _)); exists ef, ff, ee, fe.
            unfold ks3, ac, csync, tr_teach; rewrite Hcl; cbn [cluster_teach_mc cluster_teach set_kn kn_init].
            rewrite (proj2 (Hoth2 (tr_mfull tp 0 r) ltac:(intros r1 Hr1; unfold tr_mfull, tr_mempty, tr_n_mbars_cta; fold SR; lia))),
                    (proj2 (Hoth2 (tr_mempty tp 0 r) ltac:(intros r1 Hr1; unfold tr_mfull, tr_mempty, tr_n_mbars_cta; fold SR; lia))); split; assumption.
          + destruct (Hmb2 r Hr) as (_ & _ & (ef & ff & Ef & _) & (ee & fe & Ee & _)); exists ef, ff, ee, fe.
            unfold ks3, ac, csync, tr_teach; rewrite Hcl; cbn [cluster_teach_mc cluster_teach set_kn kn_init]; split; assumption.
        - intros q Hq k r Hk Hr.
          assert (Hinq : In q (PtxClusterWf.all_roles L)) by (apply Hin_cl; unfold tr_n_roles_cta in *; lia).
          assert (Hinp : In (tr_prod k) (PtxClusterWf.all_roles L)) by (apply Hin_cl; unfold tr_prod, tr_role, tr_n_roles_cta; lia).
          assert (Hle_p : forall f, count_of (kn_lead ks2 (tr_prod k)) f <= count_of (kn_all ks3 q) f /\
                                    count_of (kn_lead ks2 (tr_prod k)) f <= count_of (kn_lead ks3 q) f).
          { intro f; unfold ks3, ac, csync, tr_teach; rewrite Hcl; cbn [cluster_teach_mc cluster_teach set_kn kn_all kn_lead];
              rewrite (proj2 (nat_in_list_true_iff _ _) Hinq); split;
              (eapply Nat.le_trans; [apply count_of_role_gives_ge_lead | apply (count_of_fold_join_ge_in _ _ _ (tr_prod k) f Hinp)]). }
          destruct k as [|[|?]]; try lia.
          + destruct (Hmb1 r Hr) as (_ & _ & (ef & ff & Ef & Hkmf) & (ee & fe & Ee & Hkme)).
            destruct (Hkmf 2 ltac:(unfold tr_n_roles_cta; lia)) as [_ Hkmf_p]; destruct (Hkme 2 ltac:(unfold tr_n_roles_cta; lia)) as [_ Hkme_p].
            assert (Hkl2 : kn_lead ks2 (tr_prod 0) = kn_lead ks1 (tr_role 0 2))
              by (apply (proj2 (Hk2o (tr_prod 0) (fun lr0 Hlr0 => ltac:(unfold tr_prod, tr_role, tr_n_roles_cta in *; lia))))).
            assert (Hki_f : kn_init ks3 (tr_mfull tp 0 r) = kn_init ks1 (tr_mfull tp 0 r))
              by (unfold ks3, ac, csync, tr_teach; rewrite Hcl; cbn [cluster_teach_mc cluster_teach set_kn kn_init]; apply (proj2 (Hoth2 (tr_mfull tp 0 r) ltac:(intros r1 Hr1; unfold tr_mfull, tr_mempty, tr_n_mbars_cta; fold SR; lia)))).
            assert (Hki_e : kn_init ks3 (tr_mempty tp 0 r) = kn_init ks1 (tr_mempty tp 0 r))
              by (unfold ks3, ac, csync, tr_teach; rewrite Hcl; cbn [cluster_teach_mc cluster_teach set_kn kn_init]; apply (proj2 (Hoth2 (tr_mempty tp 0 r) ltac:(intros r1 Hr1; unfold tr_mfull, tr_mempty, tr_n_mbars_cta; fold SR; lia)))).
            split_and;
              [eapply knows_mbar_mono with (ks1 := ks1) (k1 := kn_lead ks1 (tr_role 0 2)); [exact Hki_f | intro f; rewrite <- Hkl2; exact (proj1 (Hle_p f)) | exact Hkmf_p]
              |eapply knows_mbar_mono with (ks1 := ks1) (k1 := kn_lead ks1 (tr_role 0 2)); [exact Hki_e | intro f; rewrite <- Hkl2; exact (proj1 (Hle_p f)) | exact Hkme_p]
              |eapply knows_mbar_mono with (ks1 := ks1) (k1 := kn_lead ks1 (tr_role 0 2)); [exact Hki_f | intro f; rewrite <- Hkl2; exact (proj2 (Hle_p f)) | exact Hkmf_p]
              |eapply knows_mbar_mono with (ks1 := ks1) (k1 := kn_lead ks1 (tr_role 0 2)); [exact Hki_e | intro f; rewrite <- Hkl2; exact (proj2 (Hle_p f)) | exact Hkme_p]].
          + destruct (Hmb2 r Hr) as (_ & _ & (ef & ff & Ef & Hkmf) & (ee & fe & Ee & Hkme)).
            destruct (Hkmf 2 ltac:(unfold tr_n_roles_cta; lia)) as [_ Hkmf_p]; destruct (Hkme 2 ltac:(unfold tr_n_roles_cta; lia)) as [_ Hkme_p].
            split_and;
              [eapply knows_mbar_mono with (ks1 := ks2) (k1 := kn_lead ks2 (tr_prod 1)); [unfold ks3, ac, csync, tr_teach; rewrite Hcl; reflexivity | intro f; exact (proj1 (Hle_p f)) | exact Hkmf_p]
              |eapply knows_mbar_mono with (ks1 := ks2) (k1 := kn_lead ks2 (tr_prod 1)); [unfold ks3, ac, csync, tr_teach; rewrite Hcl; reflexivity | intro f; exact (proj1 (Hle_p f)) | exact Hkme_p]
              |eapply knows_mbar_mono with (ks1 := ks2) (k1 := kn_lead ks2 (tr_prod 1)); [unfold ks3, ac, csync, tr_teach; rewrite Hcl; reflexivity | intro f; exact (proj2 (Hle_p f)) | exact Hkmf_p]
              |eapply knows_mbar_mono with (ks1 := ks2) (k1 := kn_lead ks2 (tr_prod 1)); [unfold ks3, ac, csync, tr_teach; rewrite Hcl; reflexivity | intro f; exact (proj2 (Hle_p f)) | exact Hkme_p]].
        - intros k r Hk Hr; cbn [Nat.mul Nat.add]; rewrite rev_of_0 by (pose proof tr_HSR_pos; lia); rewrite E5; destruct k as [|[|?]]; try lia.
          + rewrite (proj1 (Hoth2 (tr_mfull tp 0 r) ltac:(intros r1 Hr1; unfold tr_mfull, tr_mempty, tr_n_mbars_cta; fold SR; lia))).
            destruct (Hmb1 r Hr) as [(mb & Emb & _ & H1 & H2 & H3 & H4 & H5 & H6 & H7) _]; exists mb; split_and; assumption.
          + destruct (Hmb2 r Hr) as [(mb & Emb & _ & H1 & H2 & H3 & H4 & H5 & H6 & H7) _]; exists mb; split_and; assumption.
        - intros k r Hk Hr; cbn [Nat.mul Nat.add]; rewrite rev_of_0 by (pose proof tr_HSR_pos; lia); rewrite E5; destruct k as [|[|?]]; try lia.
          + rewrite (proj1 (Hoth2 (tr_mempty tp 0 r) ltac:(intros r1 Hr1; unfold tr_mfull, tr_mempty, tr_n_mbars_cta; fold SR; lia))).
            destruct (Hmb1 r Hr) as [_ [(mb & Emb & _ & H1 & H2 & H3 & H4 & H5 & H6 & H7) _]]; exists mb; split_and; try assumption; intros ? H; discriminate.
          + destruct (Hmb2 r Hr) as [_ [(mb & Emb & _ & H1 & H2 & H3 & H4 & H5 & H6 & H7) _]]; exists mb; split_and; try assumption; intros ? H; discriminate.
        - intros k r Hk Hr; cbn [Nat.mul Nat.add]; rewrite rev_of_0 by (pose proof tr_HSR_pos; lia); lia.
        - intros k c r Hk Hc Hr; cbn [Nat.mul Nat.add]; rewrite rev_of_0 by (pose proof tr_HSR_pos; lia); lia.
        - intros k r x Hk Hr Hx; cbv zeta; cbn [Nat.mul Nat.add]; rewrite rev_of_0 by (pose proof tr_HSR_pos; lia); rewrite E4, N4, M4;
            unfold ks3, ac, csync, tr_teach; rewrite Hcl; cbn [cluster_teach_mc cluster_teach set_kn kn_rf]; rewrite Hrf2, Hrf1;
            split_and; [intros ? ? [] | intros _; repeat split | intros ? H; discriminate].
        - intros k c s0 isB Hk Hc Hs0; cbv zeta; rewrite E4, N4, M4; split; [intros wr we Hw; discriminate | intros rr re Hin; destruct Hin].
        - intros k c Hk Hc; unfold tr_expected_wq; cbn [Nat.eqb orb];
            destruct (wgmma_q_eq_trans (tr_st0 tp) st2 st3 Ewq (wgmma_q_eq_trans (tr_st0 tp) st1 st2 Nwq2 Mwq1) (tr_role k c)) as [Hq Hp];
            rewrite Hq, Hp; split; [reflexivity | intros _; constructor]. }
      set (p3 := pass_barrier p2 (PtxClusterWf.all_roles L)).
      assert (Hp3_p : forall k, k < NC -> p3 (tr_prod k) = trp_prod_pre P k ++ tr_prod_from_chunk k 0).
      { intros k Hk; unfold p3, pass_barrier; rewrite (proj2 (nat_in_list_true_iff _ _) (proj1 (Hin_cl (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia))); unfold tr_prod;
          rewrite (Hp2_all k 2 ltac:(lia) ltac:(unfold tr_n_roles_cta; lia)); cbn [tl]; unfold tr_role_body, tr_prod_body, tr_prod_from_chunk, N, T, C; replace (2 <? 2) with false by reflexivity; rewrite Nat.sub_0_r, ?Hcl; rewrite <- ?app_assoc; reflexivity. }
      assert (Hp3_c : forall k c, k < NC -> c < 2 -> p3 (tr_role k c) = trp_cons_pre P k c ++ tr_cons_from_tile k c 0).
      { intros k c Hk Hc; unfold p3, pass_barrier; rewrite (proj2 (nat_in_list_true_iff _ _) (proj1 (Hin_cl (tr_role k c)) ltac:(unfold tr_role, tr_n_roles_cta; lia))),
          (Hp2_all k c ltac:(lia) ltac:(unfold tr_n_roles_cta; lia)); cbn [tl]; unfold tr_role_body, tr_cons_body, tr_cons_from_tile, T;
          rewrite (proj2 (Nat.ltb_lt c 2) Hc), Nat.sub_0_r, ?Hcl; rewrite <- ?app_assoc; reflexivity. }
      assert (Hp3_oob : forall r, NC * tr_n_roles_cta <= r -> p3 r = []).
      { intros r Hr; unfold p3, pass_barrier; rewrite (proj2 (nat_in_list_false_iff r (PtxClusterWf.all_roles L)) ltac:(intro Hin; apply Hin_cl in Hin; unfold tr_n_roles_cta in *; lia)),
          Hp2_o by (intros lr Hlr; unfold tr_role, tr_n_roles_cta in *; lia);
          rewrite Hp1_o by (intros lr Hlr; unfold tr_role, tr_n_roles_cta in *; lia); apply tr_progs_oob; exact Hr. }
      destruct (Hpre_to_lock st3 ks3 p3 Hnext_cs Hlk3 Hp3_p Hp3_c Hp3_oob)
        as (tr_pre & st_f & ks_f & p_f & Hk_pre & Hi_f & Hlk_f & Hpp_f & Hpc_f & Hoob_f).
      exists (tr0 ++ tr1 ++ [(ac, tr_act_phase tp st2 ac)] ++ tr_pre), st_f, ks_f, p_f; split_and; try assumption.
      eapply tr_ksched_trans; [exact Hk0 | eapply tr_ksched_trans; [exact Hk1 | eapply tr_ksched_trans; [apply tr_ksched_one; [exact Hrd_cs | exact Hs3 | unfold tr_needs_met; rewrite Hcl; reflexivity] | exact Hk_pre]]].
    - (* 1-CTA: already done with init_cta 0! *)
      assert (HNC1 : NC = 1) by (unfold NC, tr_n_ctas; rewrite Hcl; reflexivity).
      assert (Hlk1 : tr_lock_inv 0 0 st1 ks1).
      { constructor; try exact Hks1; try (split_and; [rewrite M1; reflexivity | rewrite M2; reflexivity | rewrite M3; reflexivity]).
        - rewrite M5; reflexivity.
        - intro s0; rewrite M4; discriminate.
        - intros e v Hin; rewrite Henv1 in Hin; destruct Hin.
        - intros k r Hk Hr; replace k with 0 by lia; destruct (Hmb1 r Hr) as (_ & _ & (ef & ff & Ef & _) & (ee & fe & Ee & _)); exists ef, ff, ee, fe; split; assumption.
        - intros q Hq k r Hk Hr; replace k with 0 by lia;
            assert (Eq : q = tr_role 0 q) by (unfold tr_role; lia);
            destruct (Hmb1 r Hr) as (_ & _ & (_ & _ & _ & Hkmf) & (_ & _ & _ & Hkme));
            rewrite Eq; destruct (Hkmf q ltac:(unfold tr_n_roles_cta in *; lia)) as [A1 A2];
            destruct (Hkme q ltac:(unfold tr_n_roles_cta in *; lia)) as [B1 B2]; split_and; assumption.
        - intros k r Hk Hr; replace k with 0 by lia; cbn [Nat.mul Nat.add]; rewrite rev_of_0 by (pose proof tr_HSR_pos; lia);
            destruct (Hmb1 r Hr) as [(mb & Emb & _ & H1 & H2 & H3 & H4 & H5 & H6 & H7) _]; exists mb; split_and; assumption.
        - intros k r Hk Hr; replace k with 0 by lia; cbn [Nat.mul Nat.add]; rewrite rev_of_0 by (pose proof tr_HSR_pos; lia);
            destruct (Hmb1 r Hr) as [_ [(mb & Emb & _ & H1 & H2 & H3 & H4 & H5 & H6 & H7) _]]; exists mb; split_and; try assumption; intros ? H; discriminate.
        - intros k r Hk Hr; cbn [Nat.mul Nat.add]; rewrite rev_of_0 by (pose proof tr_HSR_pos; lia); lia.
        - intros k c r Hk Hc Hr; cbn [Nat.mul Nat.add]; rewrite rev_of_0 by (pose proof tr_HSR_pos; lia); lia.
        - intros k r x Hk Hr Hx; cbv zeta; cbn [Nat.mul Nat.add]; rewrite rev_of_0 by (pose proof tr_HSR_pos; lia); rewrite M4, Hrf1; split_and; [intros ? ? [] | intros _; repeat split | intros ? H; discriminate].
        - intros k c s0 isB Hk Hc Hs0; cbv zeta; rewrite M4; split; [intros wr we Hw; discriminate | intros rr re Hin; destruct Hin].
        - intros k c Hk Hc; unfold tr_expected_wq; cbn [Nat.eqb orb];
            destruct (Mwq1 (tr_role k c)) as [Hq Hp]; rewrite Hq, Hp; split; [reflexivity | intros _; constructor]. }
      assert (Hp1_p : forall k, k < NC -> p1 (tr_prod k) = trp_prod_pre P k ++ tr_prod_from_chunk k 0).
      { intros k Hk; replace k with 0 by lia; unfold tr_prod; rewrite Hp1_0 by (unfold tr_n_roles_cta; lia);
          rewrite ?Hcl; cbn [app]; unfold tr_role_body, tr_prod_body, tr_prod_from_chunk, N, T, C; replace (2 <? 2) with false by reflexivity; rewrite Nat.sub_0_r, ?Hcl; rewrite <- ?app_assoc; reflexivity. }
      assert (Hp1_c : forall k c, k < NC -> c < 2 -> p1 (tr_role k c) = trp_cons_pre P k c ++ tr_cons_from_tile k c 0).
      { intros k c Hk Hc; replace k with 0 by lia; rewrite Hp1_0 by (unfold tr_n_roles_cta; lia);
          rewrite ?Hcl; cbn [app]; unfold tr_role_body, tr_cons_body, tr_cons_from_tile, T; rewrite (proj2 (Nat.ltb_lt c 2) Hc), Nat.sub_0_r, ?Hcl; rewrite <- ?app_assoc; reflexivity. }
      assert (Hp1_oob : forall r, NC * tr_n_roles_cta <= r -> p1 r = []).
      { intros r Hr; rewrite Hp1_o by (intros lr Hlr; unfold tr_role, tr_n_roles_cta in *; lia); apply tr_progs_oob; exact Hr. }
      destruct (Hpre_to_lock st1 ks1 p1 Hi1 Hlk1 Hp1_p Hp1_c Hp1_oob)
        as (tr_pre & st_f & ks_f & p_f & Hk_pre & Hi_f & Hlk_f & Hpp_f & Hpc_f & Hoob_f).
      exists (tr0 ++ tr_pre), st_f, ks_f, p_f; split_and; try assumption.
      eapply tr_ksched_trans; [exact Hk0 | exact Hk_pre].
  Qed.

  (** ** 4. Chunk Sub-Step Helpers *)

  (** Helper: run a [tr_is_round_rd] list for consumer [(k, c)] at stage [r]. *)
  Lemma tr_ksched_round_rd_list : forall k c r l st ks p tail,
    k < NC -> c < 2 -> r < SR ->
    tr_inv tp P st p ->
    ks_ok st ks ->
    es_n_roles st = NC * tr_n_roles_cta ->
    es_n_slots st = NC * S_ ->
    es_role_threads st = tr_threads ->
    (forall x, In x (tr_raw_stage_slots tp r) ->
      knows_writer st ks (kn_all ks (tr_role k c)) (tr_slot tp k x) = true) ->
    (forall q s0, In (q, s0) (es_unfenced st) ->
      q = tr_role k c /\ exists x, In x (tr_raw_stage_slots tp r) /\ s0 = tr_slot tp k x) ->
    forallb (tr_is_round_rd tp k c r) l = true ->
    p (tr_role k c) = l ++ tail ->
    exists tr st' p',
      tr_ksched tp st ks p tr st' ks p' /\
      tr_inv tp P st' p' /\
      ks_ok st' ks /\
      (forall q, p' q = set_prog p (tr_role k c) tail q) /\
      es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
      es_role_threads st' = es_role_threads st /\ es_mbars st' = es_mbars st /\
      (forall s0, sl_writer (es_slots st' s0) = sl_writer (es_slots st s0) /\
                  sl_proxy (es_slots st' s0) = sl_proxy (es_slots st s0)) /\
      (forall s0, (forall x, In x (tr_raw_stage_slots tp r) -> s0 <> tr_slot tp k x) ->
                  es_slots st' s0 = es_slots st s0) /\
      (forall x rr re, In x (tr_raw_stage_slots tp r) ->
        In (rr, re) (sl_readers (es_slots st' (tr_slot tp k x))) ->
        In (rr, re) (sl_readers (es_slots st (tr_slot tp k x))) \/
        (rr = tr_role k c /\ re <= own_epoch st' (tr_role k c))) /\
      (forall q s0, In (q, s0) (es_unfenced st') ->
        q = tr_role k c /\ exists x, In x (tr_raw_stage_slots tp r) /\ s0 = tr_slot tp k x) /\
      (forall q, own_epoch st q <= own_epoch st' q) /\
      (forall q, q <> tr_role k c -> own_epoch st' q = own_epoch st q) /\
      wgmma_q_eq st' st.
  Proof.
    intros k c r l; induction l as [|a rest IH];
      intros st ks p tail Hk Hc Hr Hinv Hks Hnr Hns Hth Hkw Hunf Hrd_l Hpr.
    - cbn [app] in Hpr; exists [], st, p; split_and; try assumption; try exact (TrKsNil _ _ _ _); try reflexivity; try lia; try exact (wgmma_q_eq_refl st).
      + intro q; unfold set_prog; destruct (Nat.eqb_spec q (tr_role k c)) as [-> |]; [exact Hpr | reflexivity].
      + intro s0; split; reflexivity.
      + intros x rr re _ Hin; left; exact Hin.
    - cbn [forallb app] in Hrd_l, Hpr; apply andb_prop in Hrd_l as [Ha Hrest].
      unfold tr_is_round_rd in Ha; apply orb_prop in Ha as [Hscx | Hgr].
      + (* Scalar action *)
        assert (Hsc : is_sc_r (tr_role k c) a = true) by (exact (tr_scx_to_sc _ _ _ Hscx)).
        assert (Hact : act_role a = Some (tr_role k c))
          by (destruct a; cbn [is_sc_r act_role] in *; try discriminate; apply Nat.eqb_eq in Hsc; subst; reflexivity).
        assert (Hntw : match a with ActMbarTryWait _ _ _ _ => False | _ => True end)
          by (destruct a; cbn in Hsc; try discriminate; exact I).
        assert (Hrd1 : tr_ready tp st p a (set_prog p (tr_role k c) (rest ++ tail)))
          by (eapply tr_ready_role; [exact Hpr | exact Hact]).
        destruct (tr_inv_step tp P Hwf Hpok st p a _ Hinv Hrd1) as [Hne1 Hnext1].
        destruct (non_trywait_step_some st a Hntw Hne1) as [st1 Hs1].
        destruct (tr_is_sc_step_meta (tr_role k c) a st st1 Hsc Hs1)
          as (M1 & M2 & M3 & M4 & M5 & Mw1 & M7 & M8 & Mnm & Mtc).
        specialize (Hnext1 st1 Hs1).
        assert (Hks1 : ks_ok st1 ks)
          by (apply (ks_ok_lift_state st st1 ks); [intro q; rewrite M8; lia | intro m; unfold phase_of; rewrite M5; lia | exact M1 | exact Hks]).
        assert (Hkw1 : forall x, In x (tr_raw_stage_slots tp r) -> knows_writer st1 ks (kn_all ks (tr_role k c)) (tr_slot tp k x) = true)
          by (intros x Hx; unfold knows_writer, role_env in *; rewrite M1, M4; exact (Hkw x Hx)).
        assert (Hpr1 : set_prog p (tr_role k c) (rest ++ tail) (tr_role k c) = rest ++ tail)
          by (unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
        destruct (IH st1 ks (set_prog p (tr_role k c) (rest ++ tail)) tail Hk Hc Hr Hnext1 Hks1
                    ltac:(congruence) ltac:(congruence) ltac:(congruence) Hkw1 ltac:(rewrite M7; exact Hunf) Hrest Hpr1)
          as (tr2 & st2 & p2 & Hck2 & Hinv2 & Hks2 & Hp2 & N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9 & N10 & Nwq).
        exists ((a, tr_act_phase tp st a) :: tr2), st2, p2; split_and; try assumption; try congruence; try exact (wgmma_q_eq_trans st st1 st2 Nwq Mw1).
        * econstructor; [exact Hrd1 | exact Hs1 | apply Mnm | rewrite Mtc; exact Hck2].
        * intro q; rewrite Hp2; unfold set_prog; destruct (q =? tr_role k c); reflexivity.
        * intro s0; rewrite <- M4; exact (N5 s0).
        * intros s0 Hs0; rewrite <- M4; exact (N6 s0 Hs0).
        * intros x rr re Hx Hin; rewrite <- M4; exact (N7 x rr re Hx Hin).
        * intro q; rewrite <- M8; exact (N9 q).
        * intros q Hq; rewrite N10 by exact Hq; exact (M8 q).
      + (* ActGenericRead (tr_role k c) (tr_slot tp k x) *)
        destruct a; try discriminate Hgr; apply andb_prop in Hgr as [Hq Hxin];
          apply Nat.eqb_eq in Hq; subst r0; apply nat_in_list_true_iff, in_map_iff in Hxin as (x & <- & Hx).
        set (a := ActGenericRead (tr_role k c) (tr_slot tp k x)).
        assert (Hrd1 : tr_ready tp st p a (set_prog p (tr_role k c) (rest ++ tail)))
          by (eapply tr_ready_role; [exact Hpr | reflexivity]).
        destruct (tr_inv_step tp P Hwf Hpok st p a _ Hinv Hrd1) as [Hne1 Hnext1].
        destruct (non_trywait_step_some st a I Hne1) as [st1 Hs1].
        specialize (Hnext1 st1 Hs1).
        assert (Hnm1 : tr_needs_met tp st ks a = true)
          by (unfold tr_needs_met, cluster_needs_met, needs_met, a; destruct (tr_clustered tp); exact (Hkw x Hx)).
        assert (Htc1 : tr_teach tp st st1 ks a = ks)
          by (unfold tr_teach, a; destruct (tr_clustered tp); reflexivity).
        assert (Hks1 : ks_ok st1 ks)
          by (pose proof (tr_ks_ok_step tp st a st1 ks Hs1 Hks) as H; rewrite Htc1 in H; exact H).
        assert (Hstep1 :
          es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
          es_role_threads st1 = es_role_threads st /\ es_mbars st1 = es_mbars st /\
          (forall s0, sl_writer (es_slots st1 s0) = sl_writer (es_slots st s0) /\
                      sl_proxy (es_slots st1 s0) = sl_proxy (es_slots st s0)) /\
          (forall s0, s0 <> tr_slot tp k x -> es_slots st1 s0 = es_slots st s0) /\
          (forall rr re, In (rr, re) (sl_readers (es_slots st1 (tr_slot tp k x))) ->
            In (rr, re) (sl_readers (es_slots st (tr_slot tp k x))) \/
            (rr = tr_role k c /\ re = own_epoch st1 (tr_role k c))) /\
          (forall q s0, In (q, s0) (es_unfenced st1) ->
            (q = tr_role k c /\ s0 = tr_slot tp k x) \/ In (q, s0) (es_unfenced st)) /\
          own_epoch st1 (tr_role k c) = S (own_epoch st (tr_role k c)) /\
          (forall q, q <> tr_role k c -> own_epoch st1 q = own_epoch st q) /\
          wgmma_q_eq st1 st).
        { unfold epoch_step in Hs1; destruct (act_wf st a); [|discriminate]; unfold a in Hs1; cbn [epoch_step_core] in Hs1.
          match type of Hs1 with (if ?b then _ else _) = _ => destruct b; [|discriminate] end; injection Hs1 as <-;
            unfold own_epoch, set_unfenced, upd_slot, upd_role, set_role_vc, vc_inc;
            cbn [es_n_roles es_n_slots es_role_threads es_mbars es_slots es_roles es_unfenced];
            split_and; try reflexivity.
          - intro s0; destruct (Nat.eqb_spec s0 (tr_slot tp k x)) as [->|]; cbn [sl_writer sl_proxy]; split; reflexivity.
          - intros s0 Hne; rewrite (proj2 (Nat.eqb_neq _ _) Hne); reflexivity.
          - intros rr re Hin; rewrite !Nat.eqb_refl in Hin; cbn [sl_readers rs_vc] in Hin;
              rewrite !Nat.eqb_refl; cbn [rs_vc]; rewrite ?Nat.eqb_refl in Hin; rewrite ?Nat.eqb_refl;
              apply in_epoch_pair_add in Hin; destruct Hin as [[-> ->] | Hin]; [right; split; reflexivity | left; exact Hin].
          - intros q s0 Hin; unfold unfenced_add in Hin; destruct (existsb _ _); [right; exact Hin | destruct Hin as [Heq | Hin]; [injection Heq as <- <-; left; split; reflexivity | right; exact Hin]].
          - rewrite !Nat.eqb_refl; cbn [rs_vc]; rewrite ?Nat.eqb_refl; reflexivity.
          - intros q Hq; rewrite (proj2 (Nat.eqb_neq _ _) Hq); reflexivity.
          - unfold wgmma_q_eq; intro q; cbn [es_roles]; destruct (Nat.eqb_spec q (tr_role k c)) as [->|Hne]; split; reflexivity. }
        destruct Hstep1 as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10 & Mwq).
        assert (Hkw1 : forall x0, In x0 (tr_raw_stage_slots tp r) -> knows_writer st1 ks (kn_all ks (tr_role k c)) (tr_slot tp k x0) = true)
          by (intros x0 Hx0; unfold knows_writer, role_env in *; rewrite M1, (proj1 (M5 _)); exact (Hkw x0 Hx0)).
        assert (Hunf1 : forall q s0, In (q, s0) (es_unfenced st1) -> q = tr_role k c /\ exists x0, In x0 (tr_raw_stage_slots tp r) /\ s0 = tr_slot tp k x0).
        { intros q s0 Hin; destruct (M8 q s0 Hin) as [[-> ->] | Hin0];
            [split; [reflexivity | exists x; split; [exact Hx | reflexivity]]
            |exact (Hunf q s0 Hin0)]. }
        assert (Hpr1 : set_prog p (tr_role k c) (rest ++ tail) (tr_role k c) = rest ++ tail)
          by (unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
        destruct (IH st1 ks (set_prog p (tr_role k c) (rest ++ tail)) tail Hk Hc Hr Hnext1 Hks1
                    ltac:(congruence) ltac:(congruence) ltac:(congruence) Hkw1 Hunf1 Hrest Hpr1)
          as (tr2 & st2 & p2 & Hck2 & Hinv2 & Hks2 & Hp2 & N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9 & N10 & Nwq).
        exists ((a, tr_act_phase tp st a) :: tr2), st2, p2; split_and; try assumption; try congruence; try exact (wgmma_q_eq_trans st st1 st2 Nwq Mwq).
        * econstructor; [exact Hrd1 | exact Hs1 | exact Hnm1 | rewrite Htc1; exact Hck2].
        * intro q; rewrite Hp2; unfold set_prog; destruct (q =? tr_role k c); reflexivity.
        * intro s0; split; [rewrite (proj1 (N5 s0)), (proj1 (M5 s0)); reflexivity | rewrite (proj2 (N5 s0)), (proj2 (M5 s0)); reflexivity].
        * intros s0 Hs0; rewrite (N6 s0 Hs0), (M6 s0 (Hs0 x Hx)); reflexivity.
        * intros x0 rr re Hx0 Hin; destruct (N7 x0 rr re Hx0 Hin) as [Hin1 | Hnew]; [|right; exact Hnew].
          destruct (Nat.eq_dec (tr_slot tp k x0) (tr_slot tp k x)) as [Heq | Hne].
          -- rewrite Heq in Hin1; destruct (M7 rr re Hin1) as [Hin0 | [-> ->]];
               [left; rewrite Heq; exact Hin0 | right; split; [reflexivity | exact (N9 (tr_role k c))]].
          -- rewrite (M6 _ Hne) in Hin1; left; exact Hin1.
        * intro q; destruct (Nat.eqb_spec q (tr_role k c)) as [-> | Hne];
            [pose proof (N9 (tr_role k c)); lia | rewrite (N10 q Hne), (M10 q Hne); lia].
        * intros q Hq; rewrite (N10 q Hq), (M10 q Hq); reflexivity.
  Qed.

  (** Helper: run a [tr_is_iss] list for consumer [(k, c)] at operand stage [s]. *)
  Lemma tr_ksched_wg_iss_list : forall k c s l st ks p tail,
    k < NC -> c < 2 -> s < OP ->
    tr_inv tp P st p ->
    ks_ok st ks ->
    es_n_roles st = NC * tr_n_roles_cta ->
    es_n_slots st = NC * S_ ->
    es_role_threads st = tr_threads ->
    (forall x, In x (tr_op_wgmma_slots tp c s) ->
      knows_writer st ks (kn_all ks (tr_role k c)) (tr_slot tp k x) = true /\
      knows_fence st ks (kn_all ks (tr_role k c)) (tr_slot tp k x) = true) ->
    forallb (tr_is_iss tp k c s) l = true ->
    p (tr_role k c) = l ++ tail ->
    exists tr st' p',
      tr_ksched tp st ks p tr st' ks p' /\
      tr_inv tp P st' p' /\
      ks_ok st' ks /\
      (forall q, p' q = set_prog p (tr_role k c) tail q) /\
      es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
      es_role_threads st' = es_role_threads st /\ es_mbars st' = es_mbars st /\
      es_unfenced st' = es_unfenced st /\
      (forall s0, sl_writer (es_slots st' s0) = sl_writer (es_slots st s0) /\
                  sl_readers (es_slots st' s0) = sl_readers (es_slots st s0) /\
                  sl_proxy (es_slots st' s0) = sl_proxy (es_slots st s0)) /\
      (forall s0, (forall x, In x (tr_op_wgmma_slots tp c s) -> s0 <> tr_slot tp k x) ->
                  es_slots st' s0 = es_slots st s0) /\
      (forall q, rs_wgmma_queue (es_roles st' q) = rs_wgmma_queue (es_roles st q)) /\
      (forall q, q <> tr_role k c -> rs_wgmma_pending_smem (es_roles st' q) = rs_wgmma_pending_smem (es_roles st q)) /\
      (Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c s)) (rs_wgmma_pending_smem (es_roles st (tr_role k c))) ->
       Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c s)) (rs_wgmma_pending_smem (es_roles st' (tr_role k c)))) /\
      (forall q, own_epoch st' q = own_epoch st q).
  Proof.
    intros k c s l; induction l as [|a rest IH];
      intros st ks p tail Hk Hc Hs Hinv Hks Hnr Hns Hth Hkw Hiss_l Hpr.
    - cbn [app] in Hpr; exists [], st, p; split_and; try assumption; try exact (TrKsNil _ _ _ _); try reflexivity; try lia.
      + intro q; unfold set_prog; destruct (Nat.eqb_spec q (tr_role k c)) as [-> |]; [exact Hpr | reflexivity].
      + intro s0; split_and; reflexivity.
      + intro H; exact H.
    - cbn [forallb app] in Hiss_l, Hpr; apply andb_prop in Hiss_l as [Ha Hrest].
      unfold tr_is_iss in Ha; apply orb_prop in Ha as [Hscx | Hwg].
      + (* Scalar action *)
        assert (Hsc : is_sc_r (tr_role k c) a = true) by (exact (tr_scx_to_sc _ _ _ Hscx)).
        assert (Hact : act_role a = Some (tr_role k c))
          by (destruct a; cbn [is_sc_r act_role] in *; try discriminate; apply Nat.eqb_eq in Hsc; subst; reflexivity).
        assert (Hntw : match a with ActMbarTryWait _ _ _ _ => False | _ => True end)
          by (destruct a; cbn in Hsc; try discriminate; exact I).
        assert (Hrd1 : tr_ready tp st p a (set_prog p (tr_role k c) (rest ++ tail)))
          by (eapply tr_ready_role; [exact Hpr | exact Hact]).
        destruct (tr_inv_step tp P Hwf Hpok st p a _ Hinv Hrd1) as [Hne1 Hnext1].
        destruct (non_trywait_step_some st a Hntw Hne1) as [st1 Hs1].
        destruct (tr_is_sc_step_meta (tr_role k c) a st st1 Hsc Hs1)
          as (M1 & M2 & M3 & M4 & M5 & Mwq1 & M7 & M8 & Mnm & Mtc).
        specialize (Hnext1 st1 Hs1).
        assert (Hks1 : ks_ok st1 ks)
          by (apply (ks_ok_lift_state st st1 ks); [intro q; rewrite M8; lia | intro m; unfold phase_of; rewrite M5; lia | exact M1 | exact Hks]).
        assert (Hkw1 : forall x, In x (tr_op_wgmma_slots tp c s) ->
          knows_writer st1 ks (kn_all ks (tr_role k c)) (tr_slot tp k x) = true /\
          knows_fence st1 ks (kn_all ks (tr_role k c)) (tr_slot tp k x) = true)
          by (intros x Hx; unfold knows_writer, knows_fence, role_env in *; rewrite M1, M4; exact (Hkw x Hx)).
        assert (Hpr1 : set_prog p (tr_role k c) (rest ++ tail) (tr_role k c) = rest ++ tail)
          by (unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
        destruct (IH st1 ks (set_prog p (tr_role k c) (rest ++ tail)) tail Hk Hc Hs Hnext1 Hks1
                    ltac:(congruence) ltac:(congruence) ltac:(congruence) Hkw1 Hrest Hpr1)
          as (tr2 & st2 & p2 & Hck2 & Hinv2 & Hks2 & Hp2 & N1 & N2 & N3 & N4 & N5 & N6 & N7 & Nq & Npo & Npf & Nown).
        exists ((a, tr_act_phase tp st a) :: tr2), st2, p2; split_and; try assumption;
          try exact (eq_trans N1 M1); try exact (eq_trans N2 M2); try exact (eq_trans N3 M3);
          try exact (eq_trans N4 M5); try exact (eq_trans N5 M7).
        * econstructor; [exact Hrd1 | exact Hs1 | apply Mnm | rewrite Mtc; exact Hck2].
        * intro q; rewrite Hp2; unfold set_prog; destruct (q =? tr_role k c); reflexivity.
        * intro s0; rewrite <- M4; exact (N6 s0).
        * intros s0 Hs0; rewrite <- M4; exact (N7 s0 Hs0).
        * intro q; rewrite Nq, (proj1 (Mwq1 q)); reflexivity.
        * intros q Hq; rewrite Npo by exact Hq; exact (proj2 (Mwq1 q)).
        * intro Hf; apply Npf; rewrite (proj2 (Mwq1 (tr_role k c))); exact Hf.
        * intro q; rewrite Nown; exact (M8 q).
      + (* ActWgmmaIssue (tr_role k c) ss regs *)
        destruct a; try discriminate Hwg.
        repeat rewrite andb_true_iff in Hwg; destruct Hwg as ((((Hq & _) & _) & Hss) & _);
          apply Nat.eqb_eq in Hq; subst r.
        set (a := ActWgmmaIssue (tr_role k c) smem regs).
        assert (Hrd1 : tr_ready tp st p a (set_prog p (tr_role k c) (rest ++ tail)))
          by (eapply tr_ready_role; [exact Hpr | reflexivity]).
        destruct (tr_inv_step tp P Hwf Hpok st p a _ Hinv Hrd1) as [Hne1 Hnext1].
        destruct (non_trywait_step_some st a I Hne1) as [st1 Hs1].
        specialize (Hnext1 st1 Hs1).
        assert (Hss_in : forall s0, In s0 smem -> exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c s)).
        { intros s0 Hs0; rewrite forallb_forall in Hss; pose proof (Hss s0 Hs0) as Hm;
            apply nat_in_list_true_iff, in_map_iff in Hm as (x & <- & Hx); exists x; split; [reflexivity | exact Hx]. }
        assert (Hnm1 : tr_needs_met tp st ks a = true).
        { unfold tr_needs_met, cluster_needs_met, needs_met, a; destruct (tr_clustered tp);
            apply forallb_forall; intros s0 Hs0; destruct (Hss_in s0 Hs0) as (x & -> & Hx);
            destruct (Hkw x Hx) as [Hw Hf]; rewrite Hw, Hf; reflexivity. }
        assert (Htc1 : tr_teach tp st st1 ks a = ks)
          by (unfold tr_teach, a; destruct (tr_clustered tp); reflexivity).
        assert (Hks1 : ks_ok st1 ks)
          by (pose proof (tr_ks_ok_step tp st a st1 ks Hs1 Hks) as H; rewrite Htc1 in H; exact H).
        assert (Hstep1 :
          es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
          es_role_threads st1 = es_role_threads st /\ es_mbars st1 = es_mbars st /\
          es_unfenced st1 = es_unfenced st /\
          (forall s0, sl_writer (es_slots st1 s0) = sl_writer (es_slots st s0) /\
                      sl_readers (es_slots st1 s0) = sl_readers (es_slots st s0) /\
                      sl_proxy (es_slots st1 s0) = sl_proxy (es_slots st s0)) /\
          (forall s0, ~ In s0 smem -> es_slots st1 s0 = es_slots st s0) /\
          (forall q, rs_wgmma_queue (es_roles st1 q) = rs_wgmma_queue (es_roles st q)) /\
          (forall q, q <> tr_role k c -> rs_wgmma_pending_smem (es_roles st1 q) = rs_wgmma_pending_smem (es_roles st q)) /\
          rs_wgmma_pending_smem (es_roles st1 (tr_role k c)) = smem ++ rs_wgmma_pending_smem (es_roles st (tr_role k c)) /\
          (forall q, own_epoch st1 q = own_epoch st q)).
        { unfold epoch_step in Hs1; destruct (act_wf st a); [|discriminate]; unfold a in Hs1; cbn [epoch_step_core] in Hs1.
          match type of Hs1 with (if ?b then _ else _) = _ => destruct b; [|discriminate] end; injection Hs1 as <-.
          set (rid := tr_role k c).
          set (st_r := upd_role st rid _).
          assert (Hfl : forall (sl_l : list slot_id) s_init,
            let sf := fold_left (fun acc y => let sl := es_slots acc y in
              upd_slot acc y (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner rid (sl_owner sl)))) sl_l s_init in
            es_n_roles sf = es_n_roles s_init /\ es_n_slots sf = es_n_slots s_init /\
            es_role_threads sf = es_role_threads s_init /\ es_mbars sf = es_mbars s_init /\
            es_unfenced sf = es_unfenced s_init /\ es_roles sf = es_roles s_init /\
            (forall s0, sl_writer (es_slots sf s0) = sl_writer (es_slots s_init s0) /\
                        sl_readers (es_slots sf s0) = sl_readers (es_slots s_init s0) /\
                        sl_proxy (es_slots sf s0) = sl_proxy (es_slots s_init s0)) /\
            (forall s0, ~ In s0 sl_l -> es_slots sf s0 = es_slots s_init s0)).
          { induction sl_l as [|y ys IHl]; intro s_init; cbn [fold_left].
            - split_and; try reflexivity; intro s0; split_and; reflexivity.
            - set (sl_y := es_slots s_init y);
              destruct (IHl (upd_slot s_init y (mk_slot_record (sl_writer sl_y) (sl_readers sl_y) (sl_proxy sl_y) (add_wgmma_owner rid (sl_owner sl_y))))) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8);
                cbn [es_n_roles es_n_slots es_role_threads es_mbars es_unfenced es_roles upd_slot] in *;
                split_and; try assumption.
              + intro s0; destruct (A7 s0) as (Aw & Ar & Ap); cbn [es_slots upd_slot] in Aw, Ar, Ap;
                  case_eq (s0 =? y); intros Heq; rewrite Heq in Aw, Ar, Ap; [apply Nat.eqb_eq in Heq; subst s0|];
                  cbn [sl_writer sl_readers sl_proxy] in Aw, Ar, Ap; unfold sl_y in *; split_and; assumption.
              + intros s0 Hni; rewrite (A8 s0 ltac:(intro; apply Hni; right; assumption));
                  cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq s0 y) ltac:(intro; apply Hni; left; symmetry; assumption)); reflexivity. }
          destruct (Hfl smem st_r) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
          split_and; try exact F1; try exact F2; try exact F3; try exact F4; try exact F5; try exact F7; try exact F8.
          - intro q; cbv zeta in F6; fold rid st_r; rewrite F6; unfold st_r;
              destruct (Nat.eqb_spec q rid) as [->|Hq]; [rewrite upd_role_same; reflexivity | rewrite upd_role_other by exact Hq; reflexivity].
          - intros q Hq; cbv zeta in F6; fold rid st_r; rewrite F6; unfold st_r; rewrite upd_role_other by exact Hq; reflexivity.
          - cbv zeta in F6; fold rid st_r; rewrite F6; unfold st_r; rewrite upd_role_same; reflexivity.
          - intro q; unfold own_epoch; cbv zeta in F6; fold rid st_r; rewrite F6; unfold st_r;
              destruct (Nat.eqb_spec q rid) as [->|Hq]; [rewrite upd_role_same; reflexivity | rewrite upd_role_other by exact Hq; reflexivity]. }
        destruct Hstep1 as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & Mq & Mpo & Mpr & Mown).
        assert (Hkw1 : forall x, In x (tr_op_wgmma_slots tp c s) ->
          knows_writer st1 ks (kn_all ks (tr_role k c)) (tr_slot tp k x) = true /\
          knows_fence st1 ks (kn_all ks (tr_role k c)) (tr_slot tp k x) = true)
          by (intros x Hx; unfold knows_writer, knows_fence, role_env in *; rewrite M1, (proj1 (M6 _)); exact (Hkw x Hx)).
        assert (Hpr1 : set_prog p (tr_role k c) (rest ++ tail) (tr_role k c) = rest ++ tail)
          by (unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
        destruct (IH st1 ks (set_prog p (tr_role k c) (rest ++ tail)) tail Hk Hc Hs Hnext1 Hks1
                    ltac:(congruence) ltac:(congruence) ltac:(congruence) Hkw1 Hrest Hpr1)
          as (tr2 & st2 & p2 & Hck2 & Hinv2 & Hks2 & Hp2 & N1 & N2 & N3 & N4 & N5 & N6 & N7 & Nq & Npo & Npf & Nown).
        exists ((a, tr_act_phase tp st a) :: tr2), st2, p2; split_and; try assumption;
          try exact (eq_trans N1 M1); try exact (eq_trans N2 M2); try exact (eq_trans N3 M3);
          try exact (eq_trans N4 M4); try exact (eq_trans N5 M5).
        * econstructor; [exact Hrd1 | exact Hs1 | exact Hnm1 | rewrite Htc1; exact Hck2].
        * intro q; rewrite Hp2; unfold set_prog; destruct (q =? tr_role k c); reflexivity.
        * intro s0; destruct (N6 s0) as (A1 & A2 & A3); destruct (M6 s0) as (B1 & B2 & B3); split_and; congruence.
        * intros s0 Hs0; rewrite (N7 s0 Hs0), (M7 s0 ltac:(intro Hin; destruct (Hss_in s0 Hin) as (x & -> & Hx); exact (Hs0 x Hx eq_refl))); reflexivity.
        * intro q; rewrite Nq, Mq; reflexivity.
        * intros q Hq; rewrite Npo, Mpo by exact Hq; reflexivity.
        * intro Hf; apply Npf; rewrite Mpr; apply Forall_app; split; [rewrite Forall_forall; exact Hss_in | exact Hf].
        * intro q; rewrite Nown, Mown; reflexivity.
  Qed.

  (** Helper: run a single producer [k]'s chunk actions [tr_prod_chunk_acts tp P k g]. *)
  Lemma tr_know_chunk_prod_cta : forall k g st ks p tail,
    k < NC -> g < N ->
    let r := g mod SR in
    let q := g / SR in
    tr_inv tp P st p ->
    ks_ok st ks ->
    es_n_roles st = NC * tr_n_roles_cta ->
    es_n_slots st = NC * S_ ->
    es_role_threads st = tr_threads ->
    es_unfenced st = [] ->
    (forall k0 r0, k0 < NC -> r0 < SR ->
      knows_mbar ks (kn_lead ks (tr_prod k)) (tr_mfull tp k0 r0) = true /\
      knows_mbar ks (kn_lead ks (tr_prod k)) (tr_mempty tp k0 r0) = true) ->
    q <= S (count_of (kn_lead ks (tr_prod k)) (FPhase (tr_mempty tp k r))) ->
    (exists mbe, es_mbars st (tr_mempty tp k r) = Some mbe /\ mb_phase mbe = q) ->
    (forall p', q = S p' ->
      count_of (kn_done ks (tr_mempty tp k r)) (FPhase (tr_mempty tp k r)) = S p' /\
      count_of (kn_done ks (tr_mempty tp k r)) (FPhase (tr_mfull tp k r)) = S p' /\
      (tr_clustered tp = true -> count_of (kn_done ks (tr_mempty tp k r)) (FPhase (tr_mfull tp (1 - k) r)) = S p') /\
      (forall x, In x (tr_raw_stage_slots tp r) ->
        knows_readers st (kn_done ks (tr_mempty tp k r)) (tr_slot tp k x) = true /\
        knows_read_fences ks (kn_done ks (tr_mempty tp k r)) (tr_slot tp k x) = true) /\
      (tr_clustered tp = true -> forall x, In x (tr_raw_stage_slots tp r) ->
        knows_readers st (kn_done ks (tr_mempty tp k r)) (tr_slot tp (1 - k) x) = true /\
        knows_read_fences ks (kn_done ks (tr_mempty tp k r)) (tr_slot tp (1 - k) x) = true)) ->
    (exists mbf, es_mbars st (tr_mfull tp k r) = Some mbf /\
      mb_init_arrivals mbf = 1 /\ mb_phase mbf = q /\ mb_arrived mbf = 0 /\ mb_pending_tx mbf = 0 /\
      mb_completed_tmas mbf = 0) ->
    (tr_clustered tp = true -> exists mbf_p, es_mbars st (tr_mfull tp (1 - k) r) = Some mbf_p /\
      mb_phase mbf_p = q) ->
    (forall k0 x, k0 < NC -> In x (tr_raw_stage_slots tp r) ->
      let s0 := tr_slot tp k0 x in
      (q = 0 -> sl_writer (es_slots st s0) = None /\ sl_readers (es_slots st s0) = [] /\ kn_rf ks s0 = []) /\
      (forall p', q = S p' ->
        exists e, sl_writer (es_slots st s0) = Some (env_r, e) /\
          find (fun z => fst z =? e) (kn_env ks) = Some (e, (tr_mfull tp k0 r, S p')))) ->
    p (tr_prod k) = tr_prod_chunk_acts tp P k g ++ tail ->
    exists tr st' ks' p',
      tr_ksched tp st ks p tr st' ks' p' /\
      tr_inv tp P st' p' /\
      ks_ok st' ks' /\
      (forall q0, p' q0 = set_prog p (tr_prod k) tail q0) /\
      es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
      es_role_threads st' = es_role_threads st /\ es_unfenced st' = [] /\
      (forall s0, sl_writer (es_slots st' s0) = sl_writer (es_slots st s0) /\
                  sl_readers (es_slots st' s0) = sl_readers (es_slots st s0)) /\
      (forall s0, s0 <> tr_slot tp k (tr_rawA_loc tp r) ->
                  s0 <> tr_slot tp k (tr_rawB_of_loc tp k r) ->
                  (tr_clustered tp = true -> s0 <> tr_slot tp (1 - k) (tr_rawB_of_loc tp k r)) ->
                  es_slots st' s0 = es_slots st s0) /\
      sl_owner (es_slots st' (tr_slot tp k (tr_rawA_loc tp r))) = OwnerTma (tr_mfull tp k r) q /\
      sl_owner (es_slots st' (tr_slot tp k (tr_rawB_of_loc tp k r))) = OwnerTma (tr_mfull tp k r) q /\
      (tr_clustered tp = true ->
        sl_owner (es_slots st' (tr_slot tp (1 - k) (tr_rawB_of_loc tp k r))) = OwnerTma (tr_mfull tp (1 - k) r) q) /\
      (forall m, m <> tr_mfull tp k r -> (tr_clustered tp = true -> m <> tr_mfull tp (1 - k) r) ->
        es_mbars st' m = es_mbars st m) /\
      (forall mbf_old mbf_new, es_mbars st (tr_mfull tp k r) = Some mbf_old ->
        es_mbars st' (tr_mfull tp k r) = Some mbf_new ->
        mb_init_arrivals mbf_new = 1 /\ mb_phase mbf_new = q /\ mb_arrived mbf_new = 1 /\
        mb_pending_tx mbf_new = tr_full_tx tp /\
        mb_issued_tmas mbf_new = mb_issued_tmas mbf_old + 2 /\
        mb_completed_tmas mbf_new = 0 /\
        (forall s0, In s0 (mb_phase_slots mbf_new) <->
          s0 = tr_slot tp k (tr_rawA_loc tp r) \/ s0 = tr_slot tp k (tr_rawB_of_loc tp k r) \/ In s0 (mb_phase_slots mbf_old))) /\
      (exists mbf_new, es_mbars st' (tr_mfull tp k r) = Some mbf_new) /\
      (tr_clustered tp = true ->
        (exists mbf_p_new, es_mbars st' (tr_mfull tp (1 - k) r) = Some mbf_p_new) /\
        forall mbf_old mbf_new, es_mbars st (tr_mfull tp (1 - k) r) = Some mbf_old ->
          es_mbars st' (tr_mfull tp (1 - k) r) = Some mbf_new ->
          mb_init_arrivals mbf_new = mb_init_arrivals mbf_old /\ mb_phase mbf_new = q /\
          mb_arrived mbf_new = mb_arrived mbf_old /\ mb_pending_tx mbf_new = mb_pending_tx mbf_old /\
          mb_issued_tmas mbf_new = S (mb_issued_tmas mbf_old) /\
          mb_completed_tmas mbf_new = mb_completed_tmas mbf_old /\
          (forall s0, In s0 (mb_phase_slots mbf_new) <->
            s0 = tr_slot tp (1 - k) (tr_rawB_of_loc tp k r) \/ In s0 (mb_phase_slots mbf_old))) /\
      kn_all ks' = kn_all ks /\ kn_done ks' = kn_done ks /\ kn_env ks' = kn_env ks /\
      kn_init ks' = kn_init ks /\ kn_rf ks' = kn_rf ks /\ kn_fence ks' = kn_fence ks /\ kn_px ks' = kn_px ks /\
      (forall q0, q0 <> tr_prod k -> kn_lead ks' q0 = kn_lead ks q0) /\
      (forall f, count_of (kn_lead ks (tr_prod k)) f <= count_of (kn_lead ks' (tr_prod k)) f) /\
      q <= count_of (kn_lead ks' (tr_prod k)) (FPhase (tr_mempty tp k r)) /\
      (forall m f, count_of (kn_now ks m) f <= count_of (kn_now ks' m) f) /\
      q <= count_of (kn_now ks' (tr_mfull tp k r)) (FPhase (tr_mempty tp k r)) /\
      (tr_clustered tp = true -> q <= count_of (kn_now ks' (tr_mfull tp (1 - k) r)) (FPhase (tr_mempty tp k r))) /\
      (forall q0, own_epoch st q0 <= own_epoch st' q0) /\
      (forall q0, q0 <> tr_prod k -> own_epoch st' q0 = own_epoch st q0) /\
      wgmma_q_eq st' st.
  Proof.
    intros k g st ks p tail Hk Hg r q Hinv Hks Hnr Hns Hth Hunf Hkm Hpk (mbe & Embe & Ephe) Hdone
           (mbf0 & Embf0 & Fia0 & Fph0 & Far0 & Ftx0 & Fcp0) Hpeer Hraw Hpr.
    pose proof tr_HSR_pos as HSR.
    assert (Hr : r < SR) by (unfold r; apply Nat.mod_upper_bound; lia).
    set (pr := tr_prod k) in *.
    unfold tr_prod_chunk_acts in Hpr; fold r q pr in Hpr; rewrite <- ?app_assoc in Hpr; cbn [app] in Hpr.
    (* 1. pre scalars *)
    destruct (tr_ksched_sc_list pr _ st ks p _ Hinv (trp_Hprod_chunk_pre tp P Hpok k g Hk Hg) Hpr)
      as (tr1 & st1 & p1 & Hk1 & Hi1 & Hp1 & A1 & A2 & A3 & A4 & A5 & Awq1 & A7 & A8).
    assert (Hks1 : ks_ok st1 ks)
      by (apply (ks_ok_lift_state st st1 ks); [intro x; rewrite A8; lia | intro m; unfold phase_of; rewrite A5; lia | exact A1 | exact Hks]).
    (* 2. ActMbarTryWait pr (tr_mempty tp k r) (negb (Nat.odd q)) true *)
    set (atw := ActMbarTryWait pr (tr_mempty tp k r) (negb (Nat.odd q)) true).
    set (tail2 := trp_prod_chunk_mid P k g ++ ActMbarExpectTx pr (tr_mfull tp k r) (tr_full_tx tp) true :: tr_prod_tma_acts tp k r ++ trp_prod_chunk_post P k g ++ tail).
    assert (Hp1_pr : p1 pr = atw :: tail2) by (rewrite Hp1; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
    assert (Hrd2 : tr_ready tp st1 p1 atw (set_prog p1 pr tail2)) by (eapply tr_ready_role; [exact Hp1_pr | reflexivity]).
    destruct (tr_inv_step tp P Hwf Hpok st1 p1 atw _ Hi1 Hrd2) as [Hne2 Hnext2].
    assert (Hpar_ne : Nat.odd (mb_phase mbe) <> negb (Nat.odd q)) by (rewrite Ephe; destruct (Nat.odd q); discriminate).
    destruct (trywait_step_some st1 pr (tr_mempty tp k r) (negb (Nat.odd q)) true mbe ltac:(rewrite A5; exact Embe) Hpar_ne Hne2) as [st2 Hs2].
    set (ks2 := tr_teach tp st1 st2 ks atw).
    assert (Hks2 : ks_ok st2 ks2) by (exact (tr_ks_ok_step tp st1 atw st2 ks Hs2 Hks1)).
    specialize (Hnext2 st2 Hs2).
    assert (Hnm2 : tr_needs_met tp st1 ks atw = true).
    { unfold tr_needs_met, cluster_needs_met, needs_met, atw; destruct (tr_clustered tp);
        apply andb_true_intro; split; [exact (proj2 (Hkm k r Hk Hr)) | unfold phase_of; rewrite A5, Embe, Ephe; apply Nat.leb_le; exact Hpk
                                      |exact (proj2 (Hkm k r Hk Hr)) | unfold phase_of; rewrite A5, Embe, Ephe; apply Nat.leb_le; exact Hpk]. }
    assert (Hst2_meta : es_n_roles st2 = es_n_roles st1 /\ es_n_slots st2 = es_n_slots st1 /\
                        es_role_threads st2 = es_role_threads st1 /\ es_slots st2 = es_slots st1 /\
                        es_mbars st2 = es_mbars st1 /\ es_unfenced st2 = es_unfenced st1 /\
                        (forall q0, q0 <> pr -> own_epoch st2 q0 = own_epoch st1 q0) /\
                        wgmma_q_eq st2 st1).
    { unfold epoch_step in Hs2; destruct (act_wf st1 _); [|discriminate]; cbn [epoch_step_core] in Hs2;
        rewrite A5, Embe in Hs2; destruct (mbar_visible_to _ _ _); [|discriminate]; destruct (Bool.eqb _ _); [discriminate|];
        destruct (mb_phase mbe); [injection Hs2 as <-; split_and; try reflexivity; exact (wgmma_q_eq_refl st1)|];
        destruct (mb_completed_vcs mbe _); [|discriminate]; injection Hs2 as <-;
        split_and; try reflexivity;
        [intros q0 Hq0; unfold own_epoch; cbn [es_roles]; rewrite upd_role_other by exact Hq0; reflexivity
        |intro q0; cbn [es_roles]; destruct (Nat.eqb_spec q0 pr) as [->|Hne];
           [rewrite upd_role_same; split; reflexivity | rewrite upd_role_other by exact Hne; split; reflexivity]]. }
    destruct Hst2_meta as (B1 & B2 & B3 & B4 & B5 & B6 & Bown_o & Bwq2).
    (* Extract ks2 facts *)
    assert (Hks2_eq : kn_all ks2 = kn_all ks /\ kn_done ks2 = kn_done ks /\ kn_now ks2 = kn_now ks /\
                      kn_env ks2 = kn_env ks /\ kn_init ks2 = kn_init ks /\ kn_rf ks2 = kn_rf ks /\
                      kn_fence ks2 = kn_fence ks /\ kn_px ks2 = kn_px ks /\
                      kn_lead ks2 pr = know_join (kn_done ks (tr_mempty tp k r)) (kn_lead ks pr) /\
                      forall q0, q0 <> pr -> kn_lead ks2 q0 = kn_lead ks q0).
    { unfold ks2, atw, tr_teach; destruct (tr_clustered tp); cbn [cluster_teach_mc cluster_teach teach set_kn kn_all kn_lead kn_now kn_done kn_env kn_init kn_rf kn_fence kn_px];
        unfold upd; repeat split; try rewrite Nat.eqb_refl; try reflexivity;
        intros q0 Hq0; rewrite (proj2 (Nat.eqb_neq _ _) Hq0); reflexivity. }
    destruct Hks2_eq as (K2a & K2d & K2n & K2e & K2i & K2rf & K2f & K2px & K2lp & K2lo).
    assert (Hkl2_mono : forall f, count_of (kn_lead ks pr) f <= count_of (kn_lead ks2 pr) f)
      by (intro f; rewrite K2lp; apply count_of_join_ge_r).
    assert (Hkl2_done : forall f, count_of (kn_done ks (tr_mempty tp k r)) f <= count_of (kn_lead ks2 pr) f)
      by (intro f; rewrite K2lp; apply count_of_join_ge_l).
    assert (Hkl2_me : q <= count_of (kn_lead ks2 pr) (FPhase (tr_mempty tp k r))).
    { destruct q as [|p'] eqn:Eq; [lia|]; destruct (Hdone p' eq_refl) as (D1 & _);
        pose proof (Hkl2_done (FPhase (tr_mempty tp k r))); lia. }
    assert (Hkl2_mf : count_of (kn_lead ks2 pr) (FPhase (tr_mfull tp k r)) = q).
    { destruct Hks2 as (_ & Hle2 & _); pose proof (know_le_count _ _ (FPhase (tr_mfull tp k r)) (Hle2 pr)) as Hub;
        cbn [cur_bound] in Hub; unfold phase_of in Hub; rewrite B5, A5, Embf0, Fph0 in Hub.
      destruct q as [|p'] eqn:Eq; [lia|]; destruct (Hdone p' eq_refl) as (_ & D2 & _);
        pose proof (Hkl2_done (FPhase (tr_mfull tp k r))); lia. }
    assert (Hkl2_mfp : tr_clustered tp = true -> count_of (kn_lead ks2 pr) (FPhase (tr_mfull tp (1 - k) r)) = q).
    { intro Hcl; destruct (Hpeer Hcl) as (mbf_p & Embf_p & Ephp).
      destruct Hks2 as (_ & Hle2 & _); pose proof (know_le_count _ _ (FPhase (tr_mfull tp (1 - k) r)) (Hle2 pr)) as Hub;
        cbn [cur_bound] in Hub; unfold phase_of in Hub; rewrite B5, A5, Embf_p, Ephp in Hub.
      destruct q as [|p'] eqn:Eq; [lia|]; destruct (Hdone p' eq_refl) as (_ & _ & D3 & _);
        pose proof (Hkl2_done (FPhase (tr_mfull tp (1 - k) r))); pose proof (D3 Hcl); lia. }
    (* 3. mid scalars *)
    set (p2 := set_prog p1 pr tail2).
    assert (Hp2_pr : p2 pr = trp_prod_chunk_mid P k g ++ (ActMbarExpectTx pr (tr_mfull tp k r) (tr_full_tx tp) true :: tr_prod_tma_acts tp k r ++ trp_prod_chunk_post P k g ++ tail))
      by (unfold p2, set_prog, tail2; rewrite Nat.eqb_refl; reflexivity).
    destruct (tr_ksched_sc_list pr _ st2 ks2 p2 _ Hnext2 (trp_Hprod_chunk_mid tp P Hpok k g Hk Hg) Hp2_pr)
      as (tr3 & st3 & p3 & Hk3 & Hi3 & Hp3 & C1 & C2 & C3 & C4 & C5 & Cwq3 & C7 & C8).
    assert (Hks3 : ks_ok st3 ks2)
      by (apply (ks_ok_lift_state st2 st3 ks2); [intro x; rewrite C8; lia | intro m; unfold phase_of; rewrite C5; lia | exact C1 | exact Hks2]).
    (* 4. ActMbarExpectTx pr (tr_mfull tp k r) (tr_full_tx tp) true *)
    set (aex := ActMbarExpectTx pr (tr_mfull tp k r) (tr_full_tx tp) true).
    set (tail4 := tr_prod_tma_acts tp k r ++ trp_prod_chunk_post P k g ++ tail).
    assert (Hp3_pr : p3 pr = aex :: tail4) by (rewrite Hp3; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
    assert (Hrd4 : tr_ready tp st3 p3 aex (set_prog p3 pr tail4)) by (eapply tr_ready_role; [exact Hp3_pr | reflexivity]).
    destruct (tr_inv_step tp P Hwf Hpok st3 p3 aex _ Hi3 Hrd4) as [Hne4 Hnext4].
    destruct (non_trywait_step_some st3 aex I Hne4) as [st4 Hs4].
    set (ks4 := tr_teach tp st3 st4 ks2 aex).
    assert (Hks4 : ks_ok st4 ks4) by (exact (tr_ks_ok_step tp st3 aex st4 ks2 Hs4 Hks3)).
    specialize (Hnext4 st4 Hs4).
    assert (Hkm2 : forall k0 r0, k0 < NC -> r0 < SR -> knows_mbar ks2 (kn_lead ks2 pr) (tr_mfull tp k0 r0) = true)
      by (intros k0 r0 Hk0 Hr0; eapply knows_mbar_mono; [rewrite K2i; reflexivity | exact Hkl2_mono | exact (proj1 (Hkm k0 r0 Hk0 Hr0))]).
    assert (Hnm4 : tr_needs_met tp st3 ks2 aex = true).
    { unfold tr_needs_met, cluster_needs_met, needs_met, aex; destruct (tr_clustered tp);
        apply andb_true_intro; split;
        [exact (Hkm2 k r Hk Hr) | unfold phase_of; rewrite C5, B5, A5, Embf0, Fph0, Hkl2_mf; apply Nat.eqb_refl
        |exact (Hkm2 k r Hk Hr) | unfold phase_of; rewrite C5, B5, A5, Embf0, Fph0, Hkl2_mf; apply Nat.eqb_refl]. }
    assert (Hst4_step :
      es_n_roles st4 = es_n_roles st3 /\ es_n_slots st4 = es_n_slots st3 /\
      es_role_threads st4 = es_role_threads st3 /\ es_slots st4 = es_slots st3 /\
      es_unfenced st4 = es_unfenced st3 /\ wgmma_q_eq st4 st3 /\
      (forall q0, q0 <> pr -> own_epoch st4 q0 = own_epoch st3 q0) /\
      (forall m, m <> tr_mfull tp k r -> es_mbars st4 m = es_mbars st3 m) /\
      exists mbf4, es_mbars st4 (tr_mfull tp k r) = Some mbf4 /\
        mb_init_arrivals mbf4 = 1 /\ mb_phase mbf4 = q /\ mb_arrived mbf4 = 1 /\
        mb_pending_tx mbf4 = tr_full_tx tp /\ mb_issued_tmas mbf4 = mb_issued_tmas mbf0 /\
        mb_completed_tmas mbf4 = 0 /\ mb_phase_slots mbf4 = mb_phase_slots mbf0).
    { unfold epoch_step in Hs4; destruct (act_wf st3 aex); [|discriminate]; unfold aex in Hs4; cbn [epoch_step_core] in Hs4;
        rewrite C5, B5, A5, Embf0 in Hs4; destruct (mbar_visible_to _ _ _); [|discriminate];
        rewrite Far0, Fia0, Ftx0 in Hs4; cbn [Nat.add Nat.leb] in Hs4;
        unfold mbar_maybe_complete in Hs4; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas] in Hs4;
        replace (tr_full_tx tp =? 0) with false in Hs4 by (unfold tr_full_tx; destruct (tr_clustered tp); reflexivity);
        rewrite Bool.andb_false_r in Hs4; cbn [andb] in Hs4; injection Hs4 as <-;
        cbn [es_n_roles es_n_slots es_role_threads es_slots es_unfenced es_mbars upd_mbar upd_role];
        split_and; try reflexivity; try exact (wgmma_q_eq_refl st3).
      - intros m Hm; rewrite (proj2 (Nat.eqb_neq _ _) Hm); reflexivity.
      - eexists; rewrite Nat.eqb_refl; cbn; split_and; try reflexivity; assumption. }
    destruct Hst4_step as (D1 & D2 & D3 & D4 & D5 & Dwq4 & Down_o & Dmb_o & (mbf4 & Embf4 & F4ia & F4ph & F4ar & F4tx & F4is & F4cp & F4ps)).
    assert (Hks4_eq : kn_all ks4 = kn_all ks /\ kn_lead ks4 = kn_lead ks2 /\ kn_done ks4 = kn_done ks /\
                      kn_env ks4 = kn_env ks /\ kn_init ks4 = kn_init ks /\ kn_rf ks4 = kn_rf ks /\
                      kn_fence ks4 = kn_fence ks /\ kn_px ks4 = kn_px ks /\
                      kn_now ks4 = upd (kn_now ks) (tr_mfull tp k r) (know_join (kn_lead ks2 pr) (kn_now ks (tr_mfull tp k r)))).
    { unfold ks4, aex, tr_teach; destruct (tr_clustered tp); cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase;
        unfold phase_of; rewrite C5, B5, A5, Embf0, Embf4, Fph0, F4ph, Nat.eqb_refl;
        cbn [set_kn kn_all kn_lead kn_done kn_now kn_env kn_init kn_rf kn_fence kn_px];
        rewrite K2a, K2d, K2n, K2e, K2i, K2rf, K2f, K2px; repeat split; reflexivity. }
    destruct Hks4_eq as (K4a & K4l & K4d & K4e & K4i & K4rf & K4f & K4px & K4n).
    (* Helper for a single TMA leg [ActMbarTmaIssue pr (tr_mfull tp k_dst r) [tr_slot tp k_dst x]] *)
    assert (Htma_leg : forall k_dst x st_i ks_i p_i tl_i mbf_i,
      k_dst < NC -> In x (tr_raw_stage_slots tp r) ->
      (k_dst = k \/ (tr_clustered tp = true /\ k_dst = 1 - k)) ->
      tr_inv tp P st_i p_i -> ks_ok st_i ks_i ->
      es_n_roles st_i = es_n_roles st -> es_n_slots st_i = es_n_slots st ->
      es_role_threads st_i = es_role_threads st -> es_unfenced st_i = [] ->
      (forall s0, sl_writer (es_slots st_i s0) = sl_writer (es_slots st s0) /\
                  sl_readers (es_slots st_i s0) = sl_readers (es_slots st s0)) ->
      es_mbars st_i (tr_mfull tp k_dst r) = Some mbf_i -> mb_phase mbf_i = q ->
      kn_lead ks_i = kn_lead ks2 -> kn_all ks_i = kn_all ks -> kn_done ks_i = kn_done ks ->
      kn_env ks_i = kn_env ks -> kn_init ks_i = kn_init ks -> kn_rf ks_i = kn_rf ks ->
      kn_fence ks_i = kn_fence ks -> kn_px ks_i = kn_px ks ->
      p_i pr = ActMbarTmaIssue pr (tr_mfull tp k_dst r) [tr_slot tp k_dst x] :: tl_i ->
      exists st_o ks_o,
        tr_ksched tp st_i ks_i p_i [(ActMbarTmaIssue pr (tr_mfull tp k_dst r) [tr_slot tp k_dst x], tr_act_phase tp st_i (ActMbarTmaIssue pr (tr_mfull tp k_dst r) [tr_slot tp k_dst x]))]
                  st_o ks_o (set_prog p_i pr tl_i) /\
        tr_inv tp P st_o (set_prog p_i pr tl_i) /\
        ks_ok st_o ks_o /\
        es_n_roles st_o = es_n_roles st_i /\ es_n_slots st_o = es_n_slots st_i /\
        es_role_threads st_o = es_role_threads st_i /\ es_unfenced st_o = [] /\
        (forall s0, sl_writer (es_slots st_o s0) = sl_writer (es_slots st_i s0) /\
                    sl_readers (es_slots st_o s0) = sl_readers (es_slots st_i s0)) /\
        (forall s0, s0 <> tr_slot tp k_dst x -> es_slots st_o s0 = es_slots st_i s0) /\
        sl_owner (es_slots st_o (tr_slot tp k_dst x)) = OwnerTma (tr_mfull tp k_dst r) q /\
        (forall m, m <> tr_mfull tp k_dst r -> es_mbars st_o m = es_mbars st_i m) /\
        (exists mbf_o, es_mbars st_o (tr_mfull tp k_dst r) = Some mbf_o /\
          mb_init_arrivals mbf_o = mb_init_arrivals mbf_i /\ mb_phase mbf_o = q /\
          mb_arrived mbf_o = mb_arrived mbf_i /\ mb_pending_tx mbf_o = mb_pending_tx mbf_i /\
          mb_issued_tmas mbf_o = S (mb_issued_tmas mbf_i) /\ mb_completed_tmas mbf_o = mb_completed_tmas mbf_i /\
          (forall s0, In s0 (mb_phase_slots mbf_o) <-> s0 = tr_slot tp k_dst x \/ In s0 (mb_phase_slots mbf_i))) /\
        kn_lead ks_o = kn_lead ks2 /\ kn_all ks_o = kn_all ks /\ kn_done ks_o = kn_done ks /\
        kn_env ks_o = kn_env ks /\ kn_init ks_o = kn_init ks /\ kn_rf ks_o = kn_rf ks /\
        kn_fence ks_o = kn_fence ks /\ kn_px ks_o = kn_px ks /\
        (forall m f, count_of (kn_now ks_i m) f <= count_of (kn_now ks_o m) f) /\
        (tr_clustered tp = true -> forall f, count_of (kn_lead ks2 pr) f <= count_of (kn_now ks_o (tr_mfull tp k_dst r)) f) /\
        (forall q0, own_epoch st_i q0 <= own_epoch st_o q0) /\
        (forall q0, q0 <> pr -> own_epoch st_o q0 = own_epoch st_i q0) /\
        wgmma_q_eq st_o st_i).
    { intros k_dst x st_i ks_i p_i tl_i mbf_i Hkd Hx Hkcase Hii Hksi Enri Ensi Ethi Eufi Esli Embi Ephi
             Ekl Eka Ekd Eke Eki Ekrf Ekf Ekpx Hpi.
      set (at1 := ActMbarTmaIssue pr (tr_mfull tp k_dst r) [tr_slot tp k_dst x]).
      assert (Hrdi : tr_ready tp st_i p_i at1 (set_prog p_i pr tl_i)) by (eapply tr_ready_role; [exact Hpi | reflexivity]).
      destruct (tr_inv_step tp P Hwf Hpok st_i p_i at1 _ Hii Hrdi) as [Hnei Hnexti].
      destruct (non_trywait_step_some st_i at1 I Hnei) as [st_o Hso].
      set (ks_o := tr_teach tp st_i st_o ks_i at1).
      assert (Hkso : ks_ok st_o ks_o) by (exact (tr_ks_ok_step tp st_i at1 st_o ks_i Hso Hksi)).
      specialize (Hnexti st_o Hso).
      assert (Hnmi : tr_needs_met tp st_i ks_i at1 = true).
      { assert (Hcore : needs_met st_i ks_i at1 = true).
        { unfold needs_met, at1; cbn [forallb]; rewrite Bool.andb_true_r, Ekl;
            repeat (apply andb_true_intro; split).
          - eapply knows_mbar_mono with (ks1 := ks2) (k1 := kn_lead ks2 pr); [rewrite Eki, K2i; reflexivity | intro f; lia | exact (Hkm2 k_dst r Hkd Hr)].
          - unfold phase_of; rewrite Embi, Ephi; destruct Hkcase as [-> | [Hcl ->]];
              [rewrite Hkl2_mf | rewrite (Hkl2_mfp Hcl)]; apply Nat.eqb_refl.
          - unfold knows_writer, role_env; rewrite Enri, Hnr, (proj1 (Esli _)), Eke; fold env_r.
            destruct (Hraw k_dst x Hkd Hx) as [Hr0 Hrp]; destruct q as [|p'] eqn:Eq.
            + rewrite (proj1 (Hr0 eq_refl)); reflexivity.
            + destruct (Hrp p' eq_refl) as (e & Ew & Ef); rewrite Ew, Nat.eqb_refl, Ef; unfold knows; apply Nat.leb_le;
                destruct Hkcase as [-> | [Hcl ->]]; [rewrite Hkl2_mf; lia | rewrite (Hkl2_mfp Hcl); lia].
          - unfold knows_readers; rewrite (proj2 (Esli _)); destruct (Hraw k_dst x Hkd Hx) as [Hr0 _];
              destruct q as [|p'] eqn:Eq; [rewrite (proj1 (proj2 (Hr0 eq_refl))); reflexivity|].
            destruct (Hdone p' eq_refl) as (_ & _ & _ & Hrd_l & Hrd_r);
              eapply (knows_readers_mono st); [exact Hkl2_done|];
              destruct Hkcase as [-> | [Hcl ->]]; [exact (proj1 (Hrd_l x Hx)) | exact (proj1 (Hrd_r Hcl x Hx))].
          - unfold knows_store_fence, role_env; rewrite Enri, Hnr, (proj1 (Esli _)); fold env_r;
              destruct (Hraw k_dst x Hkd Hx) as [Hr0 Hrp]; destruct q as [|p'] eqn:Eq;
              [rewrite (proj1 (Hr0 eq_refl)); reflexivity | destruct (Hrp p' eq_refl) as (e & Ew & _); rewrite Ew, Nat.eqb_refl; reflexivity].
          - unfold knows_read_fences; rewrite Ekrf; destruct (Hraw k_dst x Hkd Hx) as [Hr0 _];
              destruct q as [|p'] eqn:Eq; [rewrite (proj2 (proj2 (Hr0 eq_refl))); reflexivity|].
            destruct (Hdone p' eq_refl) as (_ & _ & _ & Hrd_l & Hrd_r);
              eapply knows_read_fences_mono; [exact Hkl2_done|];
              destruct Hkcase as [-> | [Hcl ->]]; [exact (proj2 (Hrd_l x Hx)) | exact (proj2 (Hrd_r Hcl x Hx))]. }
        unfold tr_needs_met, cluster_needs_met, at1 in *; destruct (tr_clustered tp); exact Hcore. }
      assert (Hstep_o :
        es_n_roles st_o = es_n_roles st_i /\ es_n_slots st_o = es_n_slots st_i /\
        es_role_threads st_o = es_role_threads st_i /\ es_unfenced st_o = [] /\
        (forall s0, sl_writer (es_slots st_o s0) = sl_writer (es_slots st_i s0) /\
                    sl_readers (es_slots st_o s0) = sl_readers (es_slots st_i s0)) /\
        (forall s0, s0 <> tr_slot tp k_dst x -> es_slots st_o s0 = es_slots st_i s0) /\
        sl_owner (es_slots st_o (tr_slot tp k_dst x)) = OwnerTma (tr_mfull tp k_dst r) q /\
        (forall m, m <> tr_mfull tp k_dst r -> es_mbars st_o m = es_mbars st_i m) /\
        (exists mbf_o, es_mbars st_o (tr_mfull tp k_dst r) = Some mbf_o /\
          mb_init_arrivals mbf_o = mb_init_arrivals mbf_i /\ mb_phase mbf_o = q /\
          mb_arrived mbf_o = mb_arrived mbf_i /\ mb_pending_tx mbf_o = mb_pending_tx mbf_i /\
          mb_issued_tmas mbf_o = S (mb_issued_tmas mbf_i) /\ mb_completed_tmas mbf_o = mb_completed_tmas mbf_i /\
          (forall s0, In s0 (mb_phase_slots mbf_o) <-> s0 = tr_slot tp k_dst x \/ In s0 (mb_phase_slots mbf_i))) /\
        (forall q0, q0 <> pr -> own_epoch st_o q0 = own_epoch st_i q0) /\
        wgmma_q_eq st_o st_i).
      { unfold epoch_step in Hso; destruct (act_wf st_i at1); [|discriminate]; unfold at1 in Hso; cbn [epoch_step_core] in Hso;
          rewrite Embi in Hso; match type of Hso with (if ?b then _ else _) = _ => destruct b; [|discriminate] end;
          injection Hso as <-;
          cbn [fold_left es_n_roles es_n_slots es_role_threads es_unfenced es_slots es_mbars upd_mbar upd_slot];
          rewrite Eufi; split_and; try reflexivity; try exact (wgmma_q_eq_refl st_i).
        - intro s0; destruct (Nat.eqb_spec s0 (tr_slot tp k_dst x)) as [->|]; cbn [sl_writer sl_readers]; split; reflexivity.
        - intros s0 Hne; rewrite (proj2 (Nat.eqb_neq _ _) Hne); reflexivity.
        - rewrite Nat.eqb_refl; cbn [sl_owner]; rewrite Ephi; reflexivity.
        - intros m Hm; rewrite (proj2 (Nat.eqb_neq _ _) Hm); reflexivity.
        - eexists; rewrite Nat.eqb_refl; split_and; try reflexivity; cbn [mb_init_arrivals mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_slots]; rewrite ?Ephi; try reflexivity.
          intro s0; rewrite in_nat_list_union; cbn [In];
            split; [intros [H | [<- | []]]; [right; exact H | left; reflexivity] | intros [-> | H]; [right; left; reflexivity | left; exact H]]. }
      destruct Hstep_o as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & Owq).
      exists st_o, ks_o; split_and; try assumption.
      - apply tr_ksched_one; assumption.
      - unfold ks_o, at1, tr_teach; destruct (tr_clustered tp); exact Ekl.
      - unfold ks_o, at1, tr_teach; destruct (tr_clustered tp); exact Eka.
      - unfold ks_o, at1, tr_teach; destruct (tr_clustered tp); exact Ekd.
      - unfold ks_o, at1, tr_teach; destruct (tr_clustered tp); exact Eke.
      - unfold ks_o, at1, tr_teach; destruct (tr_clustered tp); exact Eki.
      - unfold ks_o, at1, tr_teach; destruct (tr_clustered tp); exact Ekrf.
      - unfold ks_o, at1, tr_teach; destruct (tr_clustered tp); exact Ekf.
      - unfold ks_o, at1, tr_teach; destruct (tr_clustered tp); exact Ekpx.
      - intros m f; unfold ks_o, at1, tr_teach; destruct (tr_clustered tp);
          [cbn [cluster_teach_mc set_kn kn_now]; unfold upd; destruct (Nat.eqb_spec m (tr_mfull tp k_dst r)) as [->|]; [apply count_of_join_ge_r | lia] | cbn [teach]; lia].
      - intros Hcl f; unfold ks_o, at1, tr_teach; rewrite Hcl; cbn [cluster_teach_mc set_kn kn_now];
          unfold upd; rewrite Nat.eqb_refl, Ekl; apply count_of_join_ge_l.
      - intro q0; exact (epoch_step_own_epoch_mono st_i at1 st_o q0 Hso). }
    (* 5. Execute TMA legs according to tr_clustered tp *)
    assert (HxA : In (tr_rawA_loc tp r) (tr_raw_stage_slots tp r))
      by (unfold tr_raw_stage_slots; destruct (tr_clustered tp); cbn; auto).
    assert (HxB : In (tr_rawB_of_loc tp k r) (tr_raw_stage_slots tp r)).
    { unfold tr_raw_stage_slots, tr_rawB_of_loc; destruct (tr_clustered tp) eqn:Ecl;
        [destruct k as [|[|?]]; cbn; auto; unfold NC, tr_n_ctas in Hk; rewrite Ecl in Hk; lia
        |replace k with 0 by (unfold NC, tr_n_ctas in Hk; rewrite Ecl in Hk; lia); cbn; auto]. }
    assert (Hraw_AB_ne : tr_slot tp k (tr_rawA_loc tp r) <> tr_slot tp k (tr_rawB_of_loc tp k r)).
    { intro Heq; destruct (tr_slot_inj tp P Hwf k (tr_rawA_loc tp r) k (tr_rawB_of_loc tp k r)
        (tr_raw_slot_lt_S tp P r _ Hr HxA) (tr_raw_slot_lt_S tp P r _ Hr HxB) Heq) as [_ Eloc];
        unfold tr_rawA_loc, tr_rawB_of_loc, tr_rawB0_loc, tr_rawB1_loc in Eloc; destruct (k =? 0); lia. }
    set (p4 := set_prog p3 pr tail4).
    assert (Hp4_pr : p4 pr = tr_prod_tma_acts tp k r ++ trp_prod_chunk_post P k g ++ tail)
      by (unfold p4, set_prog, tail4; rewrite Nat.eqb_refl; reflexivity).
    (* Leg 0: rawA *)
    set (tail5 := (if tr_clustered tp
       then [ActMbarTmaIssue pr (tr_mfull tp k r) [tr_slot tp k (tr_rawB_of_loc tp k r)];
             ActMbarTmaIssue pr (tr_mfull tp (1 - k) r) [tr_slot tp (1 - k) (tr_rawB_of_loc tp k r)]]
       else [ActMbarTmaIssue pr (tr_mfull tp k r) [tr_slot tp k (tr_rawB_of_loc tp k r)]]) ++
      trp_prod_chunk_post P k g ++ tail).
    assert (Hp4_leg0 : p4 pr = ActMbarTmaIssue pr (tr_mfull tp k r) [tr_slot tp k (tr_rawA_loc tp r)] :: tail5).
    { rewrite Hp4_pr; unfold tail5, tr_prod_tma_acts, tr_rawB_of_loc; destruct (tr_clustered tp) eqn:Ecl; [reflexivity|];
        unfold pr; replace k with 0 by (unfold NC, tr_n_ctas in Hk; rewrite Ecl in Hk; lia); reflexivity. }
    destruct (Htma_leg k (tr_rawA_loc tp r) st4 ks4 p4 tail5 mbf4 Hk HxA (or_introl eq_refl) Hnext4 Hks4
                ltac:(congruence) ltac:(congruence) ltac:(congruence) ltac:(congruence)
                ltac:(intro s0; rewrite D4, C4, B4, A4; repeat split) Embf4 F4ph K4l K4a K4d K4e K4i K4rf K4f K4px Hp4_leg0)
      as (st5 & ks5 & Hk5 & Hi5 & Hks5 & E5nr & E5ns & E5th & E5uf & E5sl & E5slo & E5ow & E5mbo & (mbf5 & Embf5 & F5ia & F5ph & F5ar & F5tx & F5is & F5cp & F5ps) & K5l & K5a & K5d & K5e & K5i & K5rf & K5f & K5px & K5nm & _ & E5own & E5owno & E5wq).
    (* Leg 1: ownB *)
    set (p5 := set_prog p4 pr tail5).
    set (tail6 := (if tr_clustered tp then [ActMbarTmaIssue pr (tr_mfull tp (1 - k) r) [tr_slot tp (1 - k) (tr_rawB_of_loc tp k r)]] else []) ++ trp_prod_chunk_post P k g ++ tail).
    assert (Hp5_leg1 : p5 pr = ActMbarTmaIssue pr (tr_mfull tp k r) [tr_slot tp k (tr_rawB_of_loc tp k r)] :: tail6)
      by (unfold p5, set_prog, tail5, tail6; rewrite Nat.eqb_refl; destruct (tr_clustered tp); reflexivity).
    destruct (Htma_leg k (tr_rawB_of_loc tp k r) st5 ks5 p5 tail6 mbf5 Hk HxB (or_introl eq_refl) Hi5 Hks5
                ltac:(congruence) ltac:(congruence) ltac:(congruence) E5uf
                ltac:(intro s0; destruct (E5sl s0) as (X1 & X2); rewrite D4, C4, B4, A4 in X1, X2; split; assumption)
                Embf5 F5ph K5l K5a K5d K5e K5i K5rf K5f K5px Hp5_leg1)
      as (st6 & ks6 & Hk6 & Hi6 & Hks6 & E6nr & E6ns & E6th & E6uf & E6sl & E6slo & E6ow & E6mbo & (mbf6 & Embf6 & F6ia & F6ph & F6ar & F6tx & F6is & F6cp & F6ps) & K6l & K6a & K6d & K6e & K6i & K6rf & K6f & K6px & K6nm & _ & E6own & E6owno & E6wq).
    (* Leg 2 (optional if clustered): peerB, then post scalars *)
    set (p6 := set_prog p5 pr tail6).
    assert (Hfin : exists tr7 st7 ks7 p7,
      tr_ksched tp st6 ks6 p6 tr7 st7 ks7 p7 /\
      tr_inv tp P st7 p7 /\ ks_ok st7 ks7 /\
      (forall q0, p7 q0 = set_prog p6 pr (trp_prod_chunk_post P k g ++ tail) q0) /\
      es_n_roles st7 = es_n_roles st6 /\ es_n_slots st7 = es_n_slots st6 /\
      es_role_threads st7 = es_role_threads st6 /\ es_unfenced st7 = [] /\
      (forall s0, sl_writer (es_slots st7 s0) = sl_writer (es_slots st6 s0) /\
                  sl_readers (es_slots st7 s0) = sl_readers (es_slots st6 s0)) /\
      (forall s0, (tr_clustered tp = true -> s0 <> tr_slot tp (1 - k) (tr_rawB_of_loc tp k r)) ->
                  es_slots st7 s0 = es_slots st6 s0) /\
      (tr_clustered tp = true -> sl_owner (es_slots st7 (tr_slot tp (1 - k) (tr_rawB_of_loc tp k r))) = OwnerTma (tr_mfull tp (1 - k) r) q) /\
      (forall m, (tr_clustered tp = true -> m <> tr_mfull tp (1 - k) r) -> es_mbars st7 m = es_mbars st6 m) /\
      (tr_clustered tp = true ->
        (exists mbf_p_new, es_mbars st7 (tr_mfull tp (1 - k) r) = Some mbf_p_new) /\
        forall mbf_old mbf_new, es_mbars st (tr_mfull tp (1 - k) r) = Some mbf_old ->
          es_mbars st7 (tr_mfull tp (1 - k) r) = Some mbf_new ->
          mb_init_arrivals mbf_new = mb_init_arrivals mbf_old /\ mb_phase mbf_new = q /\
          mb_arrived mbf_new = mb_arrived mbf_old /\ mb_pending_tx mbf_new = mb_pending_tx mbf_old /\
          mb_issued_tmas mbf_new = S (mb_issued_tmas mbf_old) /\ mb_completed_tmas mbf_new = mb_completed_tmas mbf_old /\
          (forall s0, In s0 (mb_phase_slots mbf_new) <-> s0 = tr_slot tp (1 - k) (tr_rawB_of_loc tp k r) \/ In s0 (mb_phase_slots mbf_old))) /\
      kn_lead ks7 = kn_lead ks2 /\ kn_all ks7 = kn_all ks /\ kn_done ks7 = kn_done ks /\
      kn_env ks7 = kn_env ks /\ kn_init ks7 = kn_init ks /\ kn_rf ks7 = kn_rf ks /\
      kn_fence ks7 = kn_fence ks /\ kn_px ks7 = kn_px ks /\
      (forall m f, count_of (kn_now ks6 m) f <= count_of (kn_now ks7 m) f) /\
      (tr_clustered tp = true -> forall f, count_of (kn_lead ks2 pr) f <= count_of (kn_now ks7 (tr_mfull tp (1 - k) r)) f) /\
      (forall q0, own_epoch st6 q0 <= own_epoch st7 q0) /\
      (forall q0, q0 <> pr -> own_epoch st7 q0 = own_epoch st6 q0) /\
      wgmma_q_eq st7 st6).
    { destruct (tr_clustered tp) eqn:Hcl.
      - assert (Hk1' : 1 - k < NC) by (unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia).
        assert (Hmf_ne : tr_mfull tp (1 - k) r <> tr_mfull tp k r)
          by (intro Heq; destruct (tr_mfull_inj tp P Hwf (1 - k) r k r Hr Hr Heq) as [E _]; unfold NC, tr_n_ctas in Hk; rewrite Hcl in Hk; lia).
        destruct (Hpeer eq_refl) as (mbf_p & Embf_p & Ephp).
        assert (Embf_p6 : es_mbars st6 (tr_mfull tp (1 - k) r) = Some mbf_p)
          by (rewrite E6mbo, E5mbo, Dmb_o, C5, B5, A5 by exact Hmf_ne; exact Embf_p).
        assert (Hp6_leg2 : p6 pr = ActMbarTmaIssue pr (tr_mfull tp (1 - k) r) [tr_slot tp (1 - k) (tr_rawB_of_loc tp k r)] :: (trp_prod_chunk_post P k g ++ tail))
          by (unfold p6; unfold set_prog; rewrite Nat.eqb_refl; unfold tail6; rewrite ?Hcl; reflexivity).
        destruct (Htma_leg (1 - k) (tr_rawB_of_loc tp k r) st6 ks6 p6 _ mbf_p Hk1' HxB (or_intror (conj eq_refl eq_refl)) Hi6 Hks6
                    ltac:(congruence) ltac:(congruence) ltac:(congruence) E6uf
                    ltac:(intro s0; destruct (E6sl s0) as (X1 & X2); destruct (E5sl s0) as (Y1 & Y2); rewrite D4, C4, B4, A4 in Y1, Y2; split; congruence)
                    Embf_p6 Ephp K6l K6a K6d K6e K6i K6rf K6f K6px Hp6_leg2)
          as (st7 & ks7 & Hk7 & Hi7 & Hks7 & E7nr & E7ns & E7th & E7uf & E7sl & E7slo & E7ow & E7mbo & (mbf7 & Embf7 & F7ia & F7ph & F7ar & F7tx & F7is & F7cp & F7ps) & K7l & K7a & K7d & K7e & K7i & K7rf & K7f & K7px & K7nm & K7pl & E7own & E7owno & E7wq).
        eexists; exists st7, ks7, (set_prog p6 pr (trp_prod_chunk_post P k g ++ tail)); split_and; try eassumption; try reflexivity.
        + intros s0 Hs0; apply E7slo; apply Hs0; reflexivity.
        + intros _; exact E7ow.
        + intros m Hm; apply E7mbo; apply Hm; reflexivity.
        + intros _; split; [exists mbf7; exact Embf7|]; intros mbf_o mbf_n Ho Hn;
            rewrite Embf_p in Ho; injection Ho as <-; rewrite Embf7 in Hn; injection Hn as <-; split_and; assumption.
      - exists [], st6, ks6, p6; split_and; try assumption; try constructor; try reflexivity; try lia; try discriminate; try exact (wgmma_q_eq_refl st6).
        intro q0; unfold p6; unfold set_prog; destruct (Nat.eqb_spec q0 pr) as [->|]; [unfold tail6; rewrite ?Hcl|]; reflexivity. }
    destruct Hfin as (tr7 & st7 & ks7 & p7 & Hk7 & Hi7 & Hks7 & Hp7 & E7nr & E7ns & E7th & E7uf & E7sl & E7slo & E7ow & E7mbo & E7peer & K7l & K7a & K7d & K7e & K7i & K7rf & K7f & K7px & K7nm & K7pl & E7own & E7owno & E7wq).
    (* 6. post scalars *)
    assert (Hp7_pr : p7 pr = trp_prod_chunk_post P k g ++ tail) by (rewrite Hp7; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
    destruct (tr_ksched_sc_list pr _ st7 ks7 p7 tail Hi7 (trp_Hprod_chunk_post tp P Hpok k g Hk Hg) Hp7_pr)
      as (tr8 & st8 & p8 & Hk8 & Hi8 & Hp8 & E8nr & E8ns & E8th & E8sl & E8mb & E8wq & E8uf & E8own).
    assert (Hks8 : ks_ok st8 ks7)
      by (apply (ks_ok_lift_state st7 st8 ks7); [intro x; rewrite E8own; lia | intro m; unfold phase_of; rewrite E8mb; lia | exact E8nr | exact Hks7]).
    exists (tr1 ++ [(atw, tr_act_phase tp st1 atw)] ++ tr3 ++ [(aex, tr_act_phase tp st3 aex)] ++
            [(ActMbarTmaIssue pr (tr_mfull tp k r) [tr_slot tp k (tr_rawA_loc tp r)], tr_act_phase tp st4 (ActMbarTmaIssue pr (tr_mfull tp k r) [tr_slot tp k (tr_rawA_loc tp r)]))] ++
            [(ActMbarTmaIssue pr (tr_mfull tp k r) [tr_slot tp k (tr_rawB_of_loc tp k r)], tr_act_phase tp st5 (ActMbarTmaIssue pr (tr_mfull tp k r) [tr_slot tp k (tr_rawB_of_loc tp k r)]))] ++
            tr7 ++ tr8), st8, ks7, p8.
    split_and; try assumption; try congruence;
      try exact (wgmma_q_eq_trans st st7 st8 E8wq (wgmma_q_eq_trans st st6 st7 E7wq (wgmma_q_eq_trans st st5 st6 E6wq (wgmma_q_eq_trans st st4 st5 E5wq (wgmma_q_eq_trans st st3 st4 Dwq4 (wgmma_q_eq_trans st st2 st3 Cwq3 (wgmma_q_eq_trans st st1 st2 Bwq2 Awq1))))))).
    - eapply tr_ksched_trans; [exact Hk1|]; eapply tr_ksched_trans; [apply tr_ksched_one; [exact Hrd2 | exact Hs2 | exact Hnm2]|];
        eapply tr_ksched_trans; [exact Hk3|]; eapply tr_ksched_trans; [apply tr_ksched_one; [exact Hrd4 | exact Hs4 | exact Hnm4]|];
        eapply tr_ksched_trans; [exact Hk5|]; eapply tr_ksched_trans; [exact Hk6|];
        eapply tr_ksched_trans; [exact Hk7 | exact Hk8].
    - intro q0; rewrite Hp8; unfold set_prog; destruct (Nat.eqb_spec q0 pr) as [->|Hne]; [reflexivity|];
        rewrite Hp7; unfold p6, p5, p4, p2, set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hne), Hp3;
        unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hne); unfold p2, set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hne), Hp1;
        unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hne); reflexivity.
    - intro s0; rewrite E8sl; destruct (E7sl s0) as (Z1 & Z2); destruct (E6sl s0) as (Y1 & Y2); destruct (E5sl s0) as (X1 & X2);
        rewrite D4, C4, B4, A4 in X1, X2; split; congruence.
    - intros s0 HnA HnB HnP; rewrite E8sl, (E7slo s0 HnP), (E6slo s0 HnB), (E5slo s0 HnA), D4, C4, B4, A4; reflexivity.
    - rewrite E8sl, E7slo, E6slo; [exact E5ow | exact Hraw_AB_ne |].
      intro Hcl; intro Heq; destruct (tr_slot_inj tp P Hwf k (tr_rawA_loc tp r) (1 - k) (tr_rawB_of_loc tp k r)
        (tr_raw_slot_lt_S tp P r _ Hr HxA) (tr_raw_slot_lt_S tp P r _ Hr HxB) Heq) as [Ek _];
        unfold NC, tr_n_ctas in Hk; rewrite Hcl in Hk; lia.
    - rewrite E8sl, E7slo; [exact E6ow|].
      intro Hcl; intro Heq; destruct (tr_slot_inj tp P Hwf k (tr_rawB_of_loc tp k r) (1 - k) (tr_rawB_of_loc tp k r)
        (tr_raw_slot_lt_S tp P r _ Hr HxB) (tr_raw_slot_lt_S tp P r _ Hr HxB) Heq) as [Ek _];
        unfold NC, tr_n_ctas in Hk; rewrite Hcl in Hk; lia.
    - intro Hcl; rewrite E8sl; exact (E7ow Hcl).
    - intros m Hn1 Hn2; rewrite E8mb, (E7mbo m Hn2), (E6mbo m Hn1), (E5mbo m Hn1), (Dmb_o m Hn1), C5, B5, A5; reflexivity.
    - intros mbf_o mbf_n Ho Hn; rewrite Embf0 in Ho; injection Ho as <-;
        assert (Hne_p : tr_clustered tp = true -> tr_mfull tp k r <> tr_mfull tp (1 - k) r)
          by (intros Hcl Heq; destruct (tr_mfull_inj tp P Hwf k r (1 - k) r Hr Hr Heq) as [Ek _]; unfold NC, tr_n_ctas in Hk; rewrite Hcl in Hk; lia);
        rewrite E8mb, (E7mbo _ Hne_p), Embf6 in Hn; injection Hn as <-;
        split_and; try assumption; try lia; intro s0; rewrite F6ps, F5ps, F4ps; tauto.
    - assert (Hne_p : tr_clustered tp = true -> tr_mfull tp k r <> tr_mfull tp (1 - k) r)
        by (intros Hcl Heq; destruct (tr_mfull_inj tp P Hwf k r (1 - k) r Hr Hr Heq) as [Ek _]; unfold NC, tr_n_ctas in Hk; rewrite Hcl in Hk; lia);
        exists mbf6; rewrite E8mb, (E7mbo _ Hne_p), Embf6; reflexivity.
    - intro Hcl; rewrite E8mb; exact (E7peer Hcl).
    - intros q0 Hq0; rewrite K7l; exact (K2lo q0 Hq0).
    - intro f; rewrite K7l; exact (Hkl2_mono f).
    - intros m f; eapply Nat.le_trans; [|apply K7nm]; eapply Nat.le_trans; [|apply K6nm]; eapply Nat.le_trans; [|apply K5nm];
        rewrite K4n; unfold upd; destruct (Nat.eqb_spec m (tr_mfull tp k r)) as [->|]; [apply count_of_join_ge_r | lia].
    - eapply Nat.le_trans; [|apply K7nm]; eapply Nat.le_trans; [|apply K6nm]; eapply Nat.le_trans; [|apply K5nm];
        rewrite K4n; unfold upd; rewrite Nat.eqb_refl; eapply Nat.le_trans; [exact Hkl2_me | apply count_of_join_ge_l].
    - intro Hcl; eapply Nat.le_trans; [exact Hkl2_me | exact (K7pl Hcl _)].
    - intro q0; pose proof (epoch_step_own_epoch_mono st1 atw st2 q0 Hs2);
        pose proof (epoch_step_own_epoch_mono st3 aex st4 q0 Hs4);
        pose proof (E5own q0); pose proof (E6own q0); pose proof (E7own q0);
        rewrite E8own, C8, A8 in *; lia.
    - intros q0 Hq0; rewrite E8own, (E7owno q0 Hq0), (E6owno q0 Hq0), (E5owno q0 Hq0), (Down_o q0 Hq0), C8, (Bown_o q0 Hq0), A8; reflexivity.
  Qed.

  (** Helper: complete all [tr_full_tx tp] in-flight TMAs on [tr_mfull tp k r], closing phase [q -> S q]. *)
  Lemma tr_know_chunk_tma_complete : forall k r q st ks p mb,
    k < NC -> r < SR ->
    tr_inv tp P st p ->
    ks_ok st ks ->
    es_n_roles st = NC * tr_n_roles_cta ->
    es_mbars st (tr_mfull tp k r) = Some mb ->
    mb_init_arrivals mb = 1 ->
    mb_phase mb = q ->
    mb_arrived mb = 1 ->
    mb_pending_tx mb = tr_full_tx tp ->
    mb_issued_tmas mb = tr_full_tx tp ->
    mb_completed_tmas mb = 0 ->
    (forall s0, In s0 (mb_phase_slots mb) <-> exists x, In x (tr_raw_stage_slots tp r) /\ s0 = tr_slot tp k x) ->
    (forall x, In x (tr_raw_stage_slots tp r) -> sl_owner (es_slots st (tr_slot tp k x)) = OwnerTma (tr_mfull tp k r) q) ->
    exists tr st' ks',
      tr_ksched tp st ks p tr st' ks' p /\
      tr_inv tp P st' p /\
      ks_ok st' ks' /\
      es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
      es_role_threads st' = es_role_threads st /\ es_unfenced st' = es_unfenced st /\
      wgmma_q_eq st' st /\
      (forall q0, q0 <> env_r -> own_epoch st' q0 = own_epoch st q0) /\
      own_epoch st' env_r = S (own_epoch st env_r) /\
      (forall m, m <> tr_mfull tp k r -> es_mbars st' m = es_mbars st m) /\
      (exists mb', es_mbars st' (tr_mfull tp k r) = Some mb' /\
        mb_init_arrivals mb' = 1 /\ mb_phase mb' = S q /\ mb_arrived mb' = 0 /\
        mb_pending_tx mb' = 0 /\ mb_issued_tmas mb' = 0 /\ mb_completed_tmas mb' = 0 /\
        mb_phase_slots mb' = []) /\
      (forall x, In x (tr_raw_stage_slots tp r) ->
        es_slots st' (tr_slot tp k x) = mk_slot_record (Some (env_r, S (own_epoch st env_r))) [] VisBoth OwnerNone) /\
      (forall s0, (forall x, In x (tr_raw_stage_slots tp r) -> s0 <> tr_slot tp k x) ->
        es_slots st' s0 = es_slots st s0) /\
      kn_all ks' = kn_all ks /\ kn_lead ks' = kn_lead ks /\ kn_init ks' = kn_init ks /\
      kn_rf ks' = kn_rf ks /\ kn_fence ks' = kn_fence ks /\ kn_px ks' = kn_px ks /\
      (forall m, m <> tr_mfull tp k r -> kn_now ks' m = kn_now ks m /\ kn_done ks' m = kn_done ks m) /\
      kn_done ks' (tr_mfull tp k r) = learn (FPhase (tr_mfull tp k r)) (S q) (kn_now ks (tr_mfull tp k r)) /\
      kn_env ks' = (S (own_epoch st env_r), (tr_mfull tp k r, S q)) :: kn_env ks.
  Proof.
    intros k r q st ks p mb Hk Hr Hinv Hks Hnr Emb Fia Fph Far Ftx Fis Fcp Hps How.
    set (m := tr_mfull tp k r) in *.
    set (ac := ActMbarTmaComplete m).
    (* Helper for one non-closing TMA completion step *)
    assert (Hone_open : forall st0 mb0 tx0 cp0,
      tr_inv tp P st0 p -> ks_ok st0 ks ->
      es_mbars st0 m = Some mb0 ->
      mb_init_arrivals mb0 = 1 -> mb_phase mb0 = q -> mb_arrived mb0 = 1 ->
      mb_pending_tx mb0 = S (S tx0) -> mb_issued_tmas mb0 = tr_full_tx tp ->
      mb_completed_tmas mb0 = cp0 -> cp0 < tr_full_tx tp ->
      exists st1 mb1,
        tr_ksched tp st0 ks p [(ac, tr_act_phase tp st0 ac)] st1 ks p /\
        tr_inv tp P st1 p /\ ks_ok st1 ks /\
        es_n_roles st1 = es_n_roles st0 /\ es_n_slots st1 = es_n_slots st0 /\
        es_role_threads st1 = es_role_threads st0 /\ es_slots st1 = es_slots st0 /\
        es_unfenced st1 = es_unfenced st0 /\ es_roles st1 = es_roles st0 /\
        (forall m0, m0 <> m -> es_mbars st1 m0 = es_mbars st0 m0) /\
        es_mbars st1 m = Some mb1 /\
        mb_init_arrivals mb1 = 1 /\ mb_phase mb1 = q /\ mb_arrived mb1 = 1 /\
        mb_pending_tx mb1 = S tx0 /\ mb_issued_tmas mb1 = tr_full_tx tp /\
        mb_completed_tmas mb1 = S cp0 /\ mb_phase_slots mb1 = mb_phase_slots mb0).
    { intros st0 mb0 tx0 cp0 Hi0 Hks0 Em0 M1 M2 M3 M4 M5 M6 Hlt.
      assert (Hrd0 : tr_ready tp st0 p ac p) by (eapply tr_ready_tma; [exact Em0 | lia | lia]).
      destruct (tr_inv_step tp P Hwf Hpok st0 p ac p Hi0 Hrd0) as [Hne0 Hnext0].
      destruct (non_trywait_step_some st0 ac I Hne0) as [st1 Hs1].
      specialize (Hnext0 st1 Hs1).
      assert (Hstep1 :
        es_n_roles st1 = es_n_roles st0 /\ es_n_slots st1 = es_n_slots st0 /\
        es_role_threads st1 = es_role_threads st0 /\ es_slots st1 = es_slots st0 /\
        es_unfenced st1 = es_unfenced st0 /\ es_roles st1 = es_roles st0 /\
        (forall m0, m0 <> m -> es_mbars st1 m0 = es_mbars st0 m0) /\
        exists mb1, es_mbars st1 m = Some mb1 /\
          mb_init_arrivals mb1 = 1 /\ mb_phase mb1 = q /\ mb_arrived mb1 = 1 /\
          mb_pending_tx mb1 = S tx0 /\ mb_issued_tmas mb1 = tr_full_tx tp /\
          mb_completed_tmas mb1 = S cp0 /\ mb_phase_slots mb1 = mb_phase_slots mb0).
      { unfold epoch_step in Hs1; destruct (act_wf st0 ac); [|discriminate]; unfold ac in Hs1; cbn [epoch_step_core] in Hs1;
          rewrite Em0, M4, M5, M6 in Hs1;
          replace (cp0 <? tr_full_tx tp) with true in Hs1 by (symmetry; apply Nat.ltb_lt; lia);
          unfold mbar_maybe_complete in Hs1;
          cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas] in Hs1;
          rewrite M3, M1 in Hs1; cbn [Nat.eqb andb] in Hs1; injection Hs1 as <-;
          cbn [es_n_roles es_n_slots es_role_threads es_slots es_unfenced es_roles es_mbars upd_mbar];
          split_and; try reflexivity.
        - intros m0 Hm0; rewrite (proj2 (Nat.eqb_neq _ _) Hm0); reflexivity.
        - eexists; rewrite Nat.eqb_refl; cbn; split_and; try reflexivity; assumption. }
      destruct Hstep1 as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & (mb1 & Em1 & N1 & N2 & N3 & N4 & N5 & N6 & N7)).
      assert (Htc1 : tr_teach tp st0 st1 ks ac = ks).
      { unfold tr_teach, ac; destruct (tr_clustered tp); cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase;
          unfold phase_of; rewrite Em0, Em1, M2, N2, Nat.eqb_refl; reflexivity. }
      exists st1, mb1; split_and; try assumption.
      - eapply tr_ksched_one_eq; [exact Hrd0 | exact Hs1 | unfold tr_needs_met, ac; destruct (tr_clustered tp); reflexivity | exact Htc1].
      - rewrite <- Htc1; exact (tr_ks_ok_step tp st0 ac st1 ks Hs1 Hks0). }
    (* Helper for the final closing TMA completion step *)
    assert (Hone_close : forall st0 mb0,
      tr_inv tp P st0 p -> ks_ok st0 ks ->
      es_n_roles st0 = NC * tr_n_roles_cta ->
      es_mbars st0 m = Some mb0 ->
      mb_init_arrivals mb0 = 1 -> mb_phase mb0 = q -> mb_arrived mb0 = 1 ->
      mb_pending_tx mb0 = 1 -> mb_issued_tmas mb0 = tr_full_tx tp ->
      mb_completed_tmas mb0 = tr_full_tx tp - 1 ->
      (forall s0, In s0 (mb_phase_slots mb0) <-> exists x, In x (tr_raw_stage_slots tp r) /\ s0 = tr_slot tp k x) ->
      (forall x, In x (tr_raw_stage_slots tp r) -> sl_owner (es_slots st0 (tr_slot tp k x)) = OwnerTma m q) ->
      exists st1 ks1,
        tr_ksched tp st0 ks p [(ac, tr_act_phase tp st0 ac)] st1 ks1 p /\
        tr_inv tp P st1 p /\ ks_ok st1 ks1 /\
        es_n_roles st1 = es_n_roles st0 /\ es_n_slots st1 = es_n_slots st0 /\
        es_role_threads st1 = es_role_threads st0 /\ es_unfenced st1 = es_unfenced st0 /\
        wgmma_q_eq st1 st0 /\
        (forall q0, q0 <> env_r -> own_epoch st1 q0 = own_epoch st0 q0) /\
        own_epoch st1 env_r = S (own_epoch st0 env_r) /\
        (forall m0, m0 <> m -> es_mbars st1 m0 = es_mbars st0 m0) /\
        (exists mb1, es_mbars st1 m = Some mb1 /\
          mb_init_arrivals mb1 = 1 /\ mb_phase mb1 = S q /\ mb_arrived mb1 = 0 /\
          mb_pending_tx mb1 = 0 /\ mb_issued_tmas mb1 = 0 /\ mb_completed_tmas mb1 = 0 /\
          mb_phase_slots mb1 = []) /\
        (forall x, In x (tr_raw_stage_slots tp r) ->
          es_slots st1 (tr_slot tp k x) = mk_slot_record (Some (env_r, S (own_epoch st0 env_r))) [] VisBoth OwnerNone) /\
        (forall s0, (forall x, In x (tr_raw_stage_slots tp r) -> s0 <> tr_slot tp k x) ->
          es_slots st1 s0 = es_slots st0 s0) /\
        kn_all ks1 = kn_all ks /\ kn_lead ks1 = kn_lead ks /\ kn_init ks1 = kn_init ks /\
        kn_rf ks1 = kn_rf ks /\ kn_fence ks1 = kn_fence ks /\ kn_px ks1 = kn_px ks /\
        (forall m0, m0 <> m -> kn_now ks1 m0 = kn_now ks m0 /\ kn_done ks1 m0 = kn_done ks m0) /\
        kn_done ks1 m = learn (FPhase m) (S q) (kn_now ks m) /\
        kn_env ks1 = (S (own_epoch st0 env_r), (m, S q)) :: kn_env ks).
    { intros st0 mb0 Hi0 Hks0 Enr0 Em0 M1 M2 M3 M4 M5 M6 Hps0 How0.
      assert (Hftx_pos : 1 <= tr_full_tx tp) by (unfold tr_full_tx; destruct (tr_clustered tp); lia).
      assert (Hrd0 : tr_ready tp st0 p ac p) by (eapply tr_ready_tma; [exact Em0 | lia | lia]).
      destruct (tr_inv_step tp P Hwf Hpok st0 p ac p Hi0 Hrd0) as [Hne0 Hnext0].
      destruct (non_trywait_step_some st0 ac I Hne0) as [st1 Hs1].
      set (ks1 := tr_teach tp st0 st1 ks ac).
      assert (Hks1 : ks_ok st1 ks1) by (exact (tr_ks_ok_step tp st0 ac st1 ks Hs1 Hks0)).
      specialize (Hnext0 st1 Hs1).
      assert (Hstep1 :
        es_n_roles st1 = es_n_roles st0 /\ es_n_slots st1 = es_n_slots st0 /\
        es_role_threads st1 = es_role_threads st0 /\ es_unfenced st1 = es_unfenced st0 /\
        wgmma_q_eq st1 st0 /\
        (forall q0, q0 <> env_r -> own_epoch st1 q0 = own_epoch st0 q0) /\
        own_epoch st1 env_r = S (own_epoch st0 env_r) /\
        (forall m0, m0 <> m -> es_mbars st1 m0 = es_mbars st0 m0) /\
        (exists mb1, es_mbars st1 m = Some mb1 /\
          mb_init_arrivals mb1 = 1 /\ mb_phase mb1 = S q /\ mb_arrived mb1 = 0 /\
          mb_pending_tx mb1 = 0 /\ mb_issued_tmas mb1 = 0 /\ mb_completed_tmas mb1 = 0 /\
          mb_phase_slots mb1 = []) /\
        (forall x, In x (tr_raw_stage_slots tp r) ->
          es_slots st1 (tr_slot tp k x) = mk_slot_record (Some (env_r, S (own_epoch st0 env_r))) [] VisBoth OwnerNone) /\
        (forall s0, (forall x, In x (tr_raw_stage_slots tp r) -> s0 <> tr_slot tp k x) ->
          es_slots st1 s0 = es_slots st0 s0)).
      { unfold epoch_step in Hs1; destruct (act_wf st0 ac); [|discriminate]; unfold ac in Hs1; cbn [epoch_step_core] in Hs1;
          rewrite Em0, M4, M5, M6 in Hs1;
          replace (tr_full_tx tp - 1 <? tr_full_tx tp) with true in Hs1 by (symmetry; apply Nat.ltb_lt; lia);
          unfold mbar_maybe_complete in Hs1;
          cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas mb_phase mb_phase_slots] in Hs1;
          rewrite M3, M1 in Hs1; replace (S (tr_full_tx tp - 1)) with (tr_full_tx tp) in Hs1 by lia;
          rewrite !Nat.eqb_refl in Hs1; cbn [andb] in Hs1; injection Hs1 as Hst1.
        set (env_ep := S (rs_vc (es_roles st0 env_r) env_r)).
        set (st_mid := upd_mbar (upd_role st0 env_r (set_role_vc (es_roles st0 env_r) (vc_set env_r env_ep (rs_vc (es_roles st0 env_r))))) m (mk_mbar_record 1 (mb_init_role mb0) (mb_init_vc mb0) (mb_fenced_init mb0) (S (mb_phase mb0)) 0 0 0 0 vc_empty [] (fun p' => if p' =? mb_phase mb0 then Some (vc_set env_r env_ep (mb_phase_vc mb0)) else mb_completed_vcs mb0 p'))).
        set (st_f := fold_left (fun acc s => let sl := es_slots acc s in match sl_owner sl with | OwnerTma m' p' => if (m' =? m) && (p' =? mb_phase mb0) then upd_slot acc s (mk_slot_record (Some (env_r, env_ep)) [] VisBoth OwnerNone) else acc | _ => acc end) (mb_phase_slots mb0) st_mid).
        assert (Hst1_eq : st1 = st_f) by (rewrite <- Hst1; unfold st_f, st_mid, env_ep, role_env; rewrite Enr0; reflexivity); rewrite Hst1_eq; clear Hst1_eq Hst1.
        destruct (fold_left_tma_complete_meta env_r env_ep m (mb_phase mb0) (mb_phase_slots mb0) st_mid)
          as (Z1 & Z2 & Z3 & Z4 & Z5 & _ & _ & _ & Z9).
        assert (Hro : es_roles st_f = es_roles st_mid) by exact Z4.
        assert (Hmb : es_mbars st_f = es_mbars st_mid) by exact Z5.
        split_and.
        - etransitivity; [exact Z1 | reflexivity].
        - etransitivity; [exact Z2 | reflexivity].
        - etransitivity; [exact Z3 | reflexivity].
        - etransitivity; [exact Z9 | reflexivity].
        - intro q0; rewrite Hro; unfold st_mid; cbn [es_roles upd_mbar]; destruct (Nat.eqb_spec q0 env_r) as [->|Hq0];
            [rewrite upd_role_same; split; reflexivity | rewrite upd_role_other by exact Hq0; split; reflexivity].
        - intros q0 Hq0; unfold own_epoch; rewrite Hro; unfold st_mid; cbn [es_roles upd_mbar]; rewrite upd_role_other by exact Hq0; reflexivity.
        - unfold own_epoch; rewrite Hro; unfold st_mid; cbn [es_roles upd_mbar]; rewrite upd_role_same; cbn [rs_vc set_role_vc]; unfold vc_set, env_ep; rewrite Nat.eqb_refl; reflexivity.
        - intros m0 Hm0; rewrite Hmb; unfold st_mid; cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq _ _) Hm0); reflexivity.
        - eexists; rewrite Hmb; unfold st_mid; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; cbn; rewrite M2; repeat split.
        - intros x Hx; etransitivity; [exact (fold_left_tma_complete_slots env_r env_ep m (mb_phase mb0) (mb_phase_slots mb0) st_mid (tr_slot tp k x))|];
            unfold st_mid; cbn [es_slots upd_mbar upd_role];
            rewrite (proj2 (nat_in_list_true_iff _ _) (proj2 (Hps0 _) ltac:(exists x; split; [exact Hx | reflexivity]))),
                    (How0 x Hx), M2, !Nat.eqb_refl; reflexivity.
        - intros s0 Hns; etransitivity; [exact (fold_left_tma_complete_slots env_r env_ep m (mb_phase mb0) (mb_phase_slots mb0) st_mid s0)|];
            unfold st_mid; cbn [es_slots upd_mbar upd_role];
            rewrite (proj2 (nat_in_list_false_iff s0 (mb_phase_slots mb0)) ltac:(intro Hin; apply Hps0 in Hin as (x & Hx & ->); exact (Hns x Hx eq_refl))); reflexivity. }
      destruct Hstep1 as (Z1 & Z2 & Z3 & Z4 & Zwq & Z5 & Z6 & Z7 & (mb1 & Em1 & N1 & N2 & N3 & N4 & N5 & N6 & N7) & Zsl1 & Zslo).
      exists st1, ks1; split_and; try assumption; try (exists mb1; split_and; assumption).
      - apply tr_ksched_one; [exact Hrd0 | exact Hs1 | unfold tr_needs_met, ac; destruct (tr_clustered tp); reflexivity].
      - unfold ks1, ac, tr_teach; destruct (tr_clustered tp); cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase;
          unfold phase_of; rewrite Em0, Em1, M2, N2, (proj2 (Nat.eqb_neq q (S q)) ltac:(lia)); reflexivity.
      - unfold ks1, ac, tr_teach; destruct (tr_clustered tp); cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase;
          unfold phase_of; rewrite Em0, Em1, M2, N2, (proj2 (Nat.eqb_neq q (S q)) ltac:(lia)); reflexivity.
      - unfold ks1, ac, tr_teach; destruct (tr_clustered tp); cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase;
          unfold phase_of; rewrite Em0, Em1, M2, N2, (proj2 (Nat.eqb_neq q (S q)) ltac:(lia)); reflexivity.
      - unfold ks1, ac, tr_teach; destruct (tr_clustered tp); cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase;
          unfold phase_of; rewrite Em0, Em1, M2, N2, (proj2 (Nat.eqb_neq q (S q)) ltac:(lia)); reflexivity.
      - unfold ks1, ac, tr_teach; destruct (tr_clustered tp); cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase;
          unfold phase_of; rewrite Em0, Em1, M2, N2, (proj2 (Nat.eqb_neq q (S q)) ltac:(lia)); reflexivity.
      - unfold ks1, ac, tr_teach; destruct (tr_clustered tp); cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase;
          unfold phase_of; rewrite Em0, Em1, M2, N2, (proj2 (Nat.eqb_neq q (S q)) ltac:(lia)); reflexivity.
      - intros m0 Hm0; unfold ks1, ac, tr_teach; destruct (tr_clustered tp); cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase;
          unfold phase_of; rewrite Em0, Em1, M2, N2, (proj2 (Nat.eqb_neq q (S q)) ltac:(lia));
          cbn [kn_now kn_done]; unfold upd; rewrite (proj2 (Nat.eqb_neq m0 m) Hm0); split; reflexivity.
      - unfold ks1, ac, tr_teach; destruct (tr_clustered tp); cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase;
          unfold phase_of; rewrite Em0, Em1, M2, N2, (proj2 (Nat.eqb_neq q (S q)) ltac:(lia));
          cbn [kn_done]; unfold upd; rewrite Nat.eqb_refl; reflexivity.
      - unfold ks1, ac, tr_teach; destruct (tr_clustered tp); cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase;
          unfold phase_of, role_env; rewrite Em0, Em1, M2, N2, (proj2 (Nat.eqb_neq q (S q)) ltac:(lia)), Z1, Enr0; fold env_r;
          cbn [kn_env]; rewrite Z6; reflexivity. }
    (* Execute 2 steps if 1-CTA, 3 steps if 2-CTA *)
    destruct (tr_clustered tp) eqn:Hcl; unfold tr_full_tx in *; rewrite Hcl in *.
    - (* 3 steps *)
      destruct (Hone_open st mb 1 0 Hinv Hks Emb Fia Fph Far Ftx Fis Fcp ltac:(lia))
        as (st1 & mb1 & Hk1 & Hi1 & Hks1 & A1 & A2 & A3 & A4 & A5 & A6 & Amb1 & Em1 & M1 & M2 & M3 & M4 & M5 & M6 & M7).
      destruct (Hone_open st1 mb1 0 1 Hi1 Hks1 Em1 M1 M2 M3 M4 M5 M6 ltac:(lia))
        as (st2 & mb2 & Hk2 & Hi2 & Hks2 & B1 & B2 & B3 & B4 & B5 & B6 & Amb2 & Em2 & N1 & N2 & N3 & N4 & N5 & N6 & N7).
      destruct (Hone_close st2 mb2 Hi2 Hks2 ltac:(congruence) Em2 N1 N2 N3 N4 N5 N6 ltac:(rewrite N7, M7; exact Hps) ltac:(rewrite B4, A4; exact How))
        as (st3 & ks3 & Hk3 & Hi3 & Hks3 & C1 & C2 & C3 & C4 & Cwq & C5 & C6 & Cmb & Cmb1 & Csl1 & Cslo & K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9).
      exists ([(ac, tr_act_phase tp st ac)] ++ [(ac, tr_act_phase tp st1 ac)] ++ [(ac, tr_act_phase tp st2 ac)]), st3, ks3;
        split_and; try assumption; try congruence.
      + eapply tr_ksched_trans; [exact Hk1 | eapply tr_ksched_trans; [exact Hk2 | exact Hk3]].
      + intro q0; destruct (Cwq q0) as [Q1 Q2]; rewrite B6, A6 in Q1, Q2; split; assumption.
      + intros q0 Hq0; rewrite (C5 q0 Hq0); unfold own_epoch; rewrite B6, A6; reflexivity.
      + rewrite C6; unfold own_epoch; rewrite B6, A6; reflexivity.
      + intros m0 Hm0; rewrite (Cmb m0 Hm0), (Amb2 m0 Hm0), (Amb1 m0 Hm0); reflexivity.
      + intros x Hx; rewrite (Csl1 x Hx); unfold own_epoch; rewrite B6, A6; reflexivity.
      + intros s0 Hs0; rewrite (Cslo s0 Hs0), B4, A4; reflexivity.
      + rewrite K9; unfold own_epoch; rewrite B6, A6; reflexivity.
    - (* 2 steps *)
      destruct (Hone_open st mb 0 0 Hinv Hks Emb Fia Fph Far Ftx Fis Fcp ltac:(lia))
        as (st1 & mb1 & Hk1 & Hi1 & Hks1 & A1 & A2 & A3 & A4 & A5 & A6 & Amb1 & Em1 & M1 & M2 & M3 & M4 & M5 & M6 & M7).
      destruct (Hone_close st1 mb1 Hi1 Hks1 ltac:(congruence) Em1 M1 M2 M3 M4 M5 M6 ltac:(rewrite M7; exact Hps) ltac:(rewrite A4; exact How))
        as (st2 & ks2 & Hk2 & Hi2 & Hks2 & C1 & C2 & C3 & C4 & Cwq & C5 & C6 & Cmb & Cmb1 & Csl1 & Cslo & K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9).
      exists ([(ac, tr_act_phase tp st ac)] ++ [(ac, tr_act_phase tp st1 ac)]), st2, ks2;
        split_and; try assumption; try congruence.
      + eapply tr_ksched_trans; [exact Hk1 | exact Hk2].
      + intro q0; destruct (Cwq q0) as [Q1 Q2]; rewrite A6 in Q1, Q2; split; assumption.
      + intros q0 Hq0; rewrite (C5 q0 Hq0); unfold own_epoch; rewrite A6; reflexivity.
      + rewrite C6; unfold own_epoch; rewrite A6; reflexivity.
      + intros m0 Hm0; rewrite (Cmb m0 Hm0), (Amb1 m0 Hm0); reflexivity.
      + intros x Hx; rewrite (Csl1 x Hx); unfold own_epoch; rewrite A6; reflexivity.
      + intros s0 Hs0; rewrite (Cslo s0 Hs0), A4; reflexivity.
      + rewrite K9; unfold own_epoch; rewrite A6; reflexivity.
  Qed.

  (** Helper: run a single consumer [(k, c)]'s [pre] + [ActWgmmaWait 1] (and optional [tr_bar1 k] across CTA [k]). *)
  Lemma tr_know_chunk_cons_pre_cta : forall k t ck st ks p tail0 tail1,
    k < NC -> t < T -> ck < C ->
    tr_inv tp P st p ->
    ks_ok st ks ->
    es_n_roles st = NC * tr_n_roles_cta ->
    es_n_slots st = NC * S_ ->
    es_role_threads st = tr_threads ->
    (forall c, c < 2 ->
      rs_wgmma_pending_smem (es_roles st (tr_role k c)) = [] /\
      Forall2 (fun grp stg =>
        Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp))
        (rs_wgmma_queue (es_roles st (tr_role k c))) (tr_expected_wq t ck)) ->
    p (tr_role k 0) = trp_cons_chunk_pre P k 0 t ck ++ [ActWgmmaWait (tr_role k 0) 1] ++
      (if negb (tr_split tp) then [tr_bar1 k] else []) ++ tail0 ->
    p (tr_role k 1) = trp_cons_chunk_pre P k 1 t ck ++ [ActWgmmaWait (tr_role k 1) 1] ++
      (if negb (tr_split tp) then [tr_bar1 k] else []) ++ tail1 ->
    exists tr st' ks' p',
      tr_ksched tp st ks p tr st' ks' p' /\
      tr_inv tp P st' p' /\
      ks_ok st' ks' /\
      p' (tr_role k 0) = tail0 /\
      p' (tr_role k 1) = tail1 /\
      (forall q, q <> tr_role k 0 -> q <> tr_role k 1 -> p' q = p q) /\
      es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
      es_role_threads st' = es_role_threads st /\ es_mbars st' = es_mbars st /\
      es_unfenced st' = es_unfenced st /\
      (forall s0, sl_writer (es_slots st' s0) = sl_writer (es_slots st s0) /\
                  sl_proxy (es_slots st' s0) = sl_proxy (es_slots st s0)) /\
      (forall s0, (forall c stg x, c < 2 ->
                     In stg (firstn (length (tr_expected_wq t ck) - 1) (tr_expected_wq t ck)) ->
                     In x (tr_op_wgmma_slots tp c stg) -> s0 <> tr_slot tp k x) ->
                  es_slots st' s0 = es_slots st s0) /\
      (forall s0 rr re, In (rr, re) (sl_readers (es_slots st' s0)) ->
        In (rr, re) (sl_readers (es_slots st s0)) \/
        (exists c stg x, c < 2 /\
          In stg (firstn (length (tr_expected_wq t ck) - 1) (tr_expected_wq t ck)) /\
          s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg) /\
          rr = tr_role k c /\ re <= own_epoch st' rr /\
          (tr_split tp = false -> forall c2, c2 < 2 -> re <= count_of (kn_all ks' (tr_role k c2)) (FAcc rr)))) /\
      (forall c, c < 2 ->
        rs_wgmma_pending_smem (es_roles st' (tr_role k c)) = [] /\
        Forall2 (fun grp stg =>
          Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp))
          (rs_wgmma_queue (es_roles st' (tr_role k c)))
          (if (ck =? 0) || tr_do_promo tp C (ck - 1) then [] else [(t * C + ck - 1) mod OP])) /\
      (forall q0, q0 <> tr_role k 0 -> q0 <> tr_role k 1 ->
        rs_wgmma_queue (es_roles st' q0) = rs_wgmma_queue (es_roles st q0) /\
        rs_wgmma_pending_smem (es_roles st' q0) = rs_wgmma_pending_smem (es_roles st q0)) /\
      (forall q0 f, count_of (kn_all ks q0) f <= count_of (kn_all ks' q0) f) /\
      (forall q0 f, count_of (kn_lead ks q0) f <= count_of (kn_lead ks' q0) f) /\
      kn_done ks' = kn_done ks /\ kn_now ks' = kn_now ks /\ kn_env ks' = kn_env ks /\
      kn_init ks' = kn_init ks /\ kn_rf ks' = kn_rf ks /\ kn_fence ks' = kn_fence ks /\ kn_px ks' = kn_px ks /\
      (forall q0, own_epoch st q0 <= own_epoch st' q0) /\
      (forall q0, q0 <> tr_role k 0 -> q0 <> tr_role k 1 -> own_epoch st' q0 = own_epoch st q0).
  Proof.
    intros k t ck st ks p tail0 tail1 Hk Ht Hck Hinv Hks Hnr Hns Hth Hwq_in Hp0 Hp1.
    assert (Hr01_ne : tr_role k 0 <> tr_role k 1) by (unfold tr_role, tr_n_roles_cta; lia).
    assert (Hskip_wq : skipn (length (tr_expected_wq t ck) - 1) (tr_expected_wq t ck) =
      (if (ck =? 0) || tr_do_promo tp C (ck - 1) then [] else [(t * C + ck - 1) mod OP])).
    { unfold tr_expected_wq; destruct ((ck =? 0) || tr_do_promo tp C (ck - 1)); [reflexivity|];
        destruct ((ck =? 1) || tr_do_promo tp C (ck - 2)); reflexivity. }
    (* Helper for one consumer pre + ActWgmmaWait 1 *)
    assert (Hone : forall c st0 p0 tl, c < 2 ->
      tr_inv tp P st0 p0 -> ks_ok st0 ks ->
      rs_wgmma_pending_smem (es_roles st0 (tr_role k c)) = [] ->
      Forall2 (fun grp stg =>
        Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp))
        (rs_wgmma_queue (es_roles st0 (tr_role k c))) (tr_expected_wq t ck) ->
      p0 (tr_role k c) = trp_cons_chunk_pre P k c t ck ++ ActWgmmaWait (tr_role k c) 1 :: tl ->
      exists tr1 st1 p1,
        tr_ksched tp st0 ks p0 tr1 st1 ks p1 /\
        tr_inv tp P st1 p1 /\ ks_ok st1 ks /\
        (forall q, p1 q = set_prog p0 (tr_role k c) tl q) /\
        es_n_roles st1 = es_n_roles st0 /\ es_n_slots st1 = es_n_slots st0 /\
        es_role_threads st1 = es_role_threads st0 /\ es_mbars st1 = es_mbars st0 /\
        es_unfenced st1 = es_unfenced st0 /\
        (forall s0, sl_writer (es_slots st1 s0) = sl_writer (es_slots st0 s0) /\
                    sl_proxy (es_slots st1 s0) = sl_proxy (es_slots st0 s0)) /\
        (forall s0, (forall stg x, In stg (firstn (length (tr_expected_wq t ck) - 1) (tr_expected_wq t ck)) ->
                       In x (tr_op_wgmma_slots tp c stg) -> s0 <> tr_slot tp k x) ->
                    es_slots st1 s0 = es_slots st0 s0) /\
        (forall s0 rr re, In (rr, re) (sl_readers (es_slots st1 s0)) ->
          In (rr, re) (sl_readers (es_slots st0 s0)) \/
          (exists stg x, In stg (firstn (length (tr_expected_wq t ck) - 1) (tr_expected_wq t ck)) /\
            s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg) /\
            rr = tr_role k c /\ re = own_epoch st1 (tr_role k c))) /\
        rs_wgmma_pending_smem (es_roles st1 (tr_role k c)) = [] /\
        Forall2 (fun grp stg =>
          Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp))
          (rs_wgmma_queue (es_roles st1 (tr_role k c)))
          (if (ck =? 0) || tr_do_promo tp C (ck - 1) then [] else [(t * C + ck - 1) mod OP]) /\
        (forall q0, q0 <> tr_role k c ->
          rs_wgmma_queue (es_roles st1 q0) = rs_wgmma_queue (es_roles st0 q0) /\
          rs_wgmma_pending_smem (es_roles st1 q0) = rs_wgmma_pending_smem (es_roles st0 q0)) /\
        (forall q0, own_epoch st0 q0 <= own_epoch st1 q0) /\
        (forall q0, q0 <> tr_role k c -> own_epoch st1 q0 = own_epoch st0 q0)).
    { intros c st0 p0 tl Hc Hi0 Hks0 Hpend0 Hwq0 Hpc0.
      destruct (tr_ksched_scx_list (tr_role k c) _ st0 ks p0 _ Hi0 (trp_Hcons_chunk_pre tp P Hpok k c t ck Hk Hc Ht Hck) Hpc0)
        as (tr_a & st_a & p_a & Hka & Hia & Hpa & A1 & A2 & A3 & A4 & A5 & Awqa & A7 & A8).
      assert (Hksa : ks_ok st_a ks)
        by (apply (ks_ok_lift_state st0 st_a ks); [intro x; rewrite A8; lia | intro m; unfold phase_of; rewrite A5; lia | exact A1 | exact Hks0]).
      set (aw := ActWgmmaWait (tr_role k c) 1).
      assert (Hpa_c : p_a (tr_role k c) = aw :: tl) by (rewrite Hpa; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
      assert (Hrdw : tr_ready tp st_a p_a aw (set_prog p_a (tr_role k c) tl)) by (eapply tr_ready_role; [exact Hpa_c | reflexivity]).
      destruct (tr_inv_step tp P Hwf Hpok st_a p_a aw _ Hia Hrdw) as [Hnew Hnextw].
      destruct (non_trywait_step_some st_a aw I Hnew) as [st_b Hsb].
      specialize (Hnextw st_b Hsb).
      assert (Htcw : tr_teach tp st_a st_b ks aw = ks) by (unfold tr_teach, aw; destruct (tr_clustered tp); reflexivity).
      assert (Hksb : ks_ok st_b ks) by (pose proof (tr_ks_ok_step tp st_a aw st_b ks Hsb Hksa) as H; rewrite Htcw in H; exact H).
      assert (Hwqa : Forall2 (fun grp stg =>
        Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp))
        (rs_wgmma_queue (es_roles st_a (tr_role k c))) (tr_expected_wq t ck))
        by (rewrite (proj1 (Awqa (tr_role k c))); exact Hwq0).
      assert (Hlen_a : length (rs_wgmma_queue (es_roles st_a (tr_role k c))) = length (tr_expected_wq t ck))
        by (exact (Forall2_length _ _ _ Hwqa)).
      assert (Hstep_w :
        es_n_roles st_b = es_n_roles st_a /\ es_n_slots st_b = es_n_slots st_a /\
        es_role_threads st_b = es_role_threads st_a /\ es_mbars st_b = es_mbars st_a /\
        es_unfenced st_b = es_unfenced st_a /\
        (forall s0, sl_writer (es_slots st_b s0) = sl_writer (es_slots st_a s0) /\
                    sl_proxy (es_slots st_b s0) = sl_proxy (es_slots st_a s0)) /\
        (forall s0, (forall stg x, In stg (firstn (length (tr_expected_wq t ck) - 1) (tr_expected_wq t ck)) ->
                       In x (tr_op_wgmma_slots tp c stg) -> s0 <> tr_slot tp k x) ->
                    es_slots st_b s0 = es_slots st_a s0) /\
        (forall s0 rr re, In (rr, re) (sl_readers (es_slots st_b s0)) ->
          In (rr, re) (sl_readers (es_slots st_a s0)) \/
          (exists stg x, In stg (firstn (length (tr_expected_wq t ck) - 1) (tr_expected_wq t ck)) /\
            s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg) /\
            rr = tr_role k c /\ re = own_epoch st_b (tr_role k c))) /\
        rs_wgmma_pending_smem (es_roles st_b (tr_role k c)) = [] /\
        Forall2 (fun grp stg =>
          Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp))
          (rs_wgmma_queue (es_roles st_b (tr_role k c)))
          (if (ck =? 0) || tr_do_promo tp C (ck - 1) then [] else [(t * C + ck - 1) mod OP]) /\
        (forall q0, q0 <> tr_role k c ->
          rs_wgmma_queue (es_roles st_b q0) = rs_wgmma_queue (es_roles st_a q0) /\
          rs_wgmma_pending_smem (es_roles st_b q0) = rs_wgmma_pending_smem (es_roles st_a q0)) /\
        (forall q0, q0 <> tr_role k c -> own_epoch st_b q0 = own_epoch st_a q0)).
      { unfold epoch_step in Hsb; destruct (act_wf st_a aw); [|discriminate]; unfold aw in Hsb; cbn [epoch_step_core] in Hsb;
          injection Hsb as Hsb_eq.
        set (rid := tr_role k c) in *.
        set (rs := es_roles st_a rid).
        set (vc' := vc_inc rid (rs_vc rs)).
        set (ret_l := concat (map wg_smem_slots (firstn (length (rs_wgmma_queue rs) - 1) (rs_wgmma_queue rs)))).
        set (st_mid := upd_role st_a rid (mk_role_state vc' (rs_cp_queue rs) (rs_cp_pending rs) (skipn (length (rs_wgmma_queue rs) - 1) (rs_wgmma_queue rs)) (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs) (rs_bulk_queue rs) (rs_bulk_pending rs))).
        destruct (fold_left_wgmma_wait rid (vc' rid) ret_l st_mid) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
        match type of F6 with es_roles ?sf = _ => set (st_f := sf) in *; assert (Hst_eq : st_b = st_f) by (rewrite <- Hsb_eq; reflexivity); rewrite Hst_eq; clear Hst_eq Hsb_eq end.
        assert (Hret_in : forall s0, In s0 ret_l ->
          exists stg x, In stg (firstn (length (tr_expected_wq t ck) - 1) (tr_expected_wq t ck)) /\
            s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)).
        { intros s0 Hin; unfold ret_l, rs in Hin; rewrite Hlen_a in Hin;
            destruct (Forall2_concat_in wg_smem_slots _ _ _ s0 (Forall2_firstn _ _ _ (length (tr_expected_wq t ck) - 1) Hwqa) Hin) as (stg & Hstg & x & -> & Hx);
            exists stg, x; split_and; [exact Hstg | reflexivity | exact Hx]. }
        split_and; try exact F1; try exact F2; try exact F3; try exact F4; try exact F5; try exact F7.
        - intros s0 Hns0; apply F8; intro Hin; destruct (Hret_in s0 Hin) as (stg & x & Hstg & Heq & Hx); exact (Hns0 stg x Hstg Hx Heq).
        - intros s0 rr re Hin; destruct (F9 s0 rr re Hin) as [Hin0 | (Hrr & Hre & Hin_r)]; [left; exact Hin0|].
          destruct (Hret_in s0 Hin_r) as (stg & x & Hstg & -> & Hx); right; exists stg, x; split_and; try assumption; try reflexivity.
          unfold own_epoch; rewrite F6; unfold st_mid; rewrite upd_role_same; exact Hre.
        - rewrite F6; unfold st_mid; rewrite upd_role_same; cbn [rs_wgmma_pending_smem]; unfold rs; rewrite (proj2 (Awqa rid)); exact Hpend0.
        - rewrite F6; unfold st_mid; rewrite upd_role_same; cbn [rs_wgmma_queue]; unfold rs; rewrite Hlen_a, <- Hskip_wq; apply Forall2_skipn; exact Hwqa.
        - intros q0 Hq0; rewrite F6; unfold st_mid; rewrite upd_role_other by exact Hq0; split; reflexivity.
        - intros q0 Hq0; unfold own_epoch; rewrite F6; unfold st_mid; rewrite upd_role_other by exact Hq0; reflexivity. }
      destruct Hstep_w as (B1 & B2 & B3 & B4 & B5 & B6 & Bslo & Brd & Bpend & Bwq & Bwqo & B7).
      exists (tr_a ++ [(aw, tr_act_phase tp st_a aw)]), st_b, (set_prog p_a (tr_role k c) tl); split_and; try assumption; try congruence.
      - eapply tr_ksched_trans; [exact Hka | eapply tr_ksched_one_eq; [exact Hrdw | exact Hsb | unfold tr_needs_met, aw; destruct (tr_clustered tp); reflexivity | exact Htcw]].
      - intro q; unfold set_prog; destruct (Nat.eqb_spec q (tr_role k c)) as [->|Hne]; [reflexivity | rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hne); reflexivity].
      - intro s0; rewrite <- A4; exact (B6 s0).
      - intros s0 Hns0; rewrite (Bslo s0 Hns0), A4; reflexivity.
      - intros s0 rr re Hin; rewrite <- A4; exact (Brd s0 rr re Hin).
      - intros q0 Hq0; destruct (Bwqo q0 Hq0) as [X1 X2]; destruct (Awqa q0) as [Y1 Y2]; split; congruence.
      - intro q0; pose proof (epoch_step_own_epoch_mono st_a aw st_b q0 Hsb); rewrite A8 in H; exact H.
      - intros q0 Hq0; rewrite (B7 q0 Hq0), A8; reflexivity. }
    (* Run c = 0, then c = 1 *)
    rewrite <- ?app_assoc in Hp0, Hp1; cbn [app] in Hp0, Hp1.
    destruct (Hone 0 st p _ ltac:(lia) Hinv Hks (proj1 (Hwq_in 0 ltac:(lia))) (proj2 (Hwq_in 0 ltac:(lia))) Hp0)
      as (tr1 & st1 & p1 & Hk1 & Hi1 & Hks1 & Hp1' & A1 & A2 & A3 & A4 & A5 & A6 & Aslo & Ard & Apend0 & Awq0 & Awqo0 & A7 & A8).
    assert (Hp1_1 : p1 (tr_role k 1) = trp_cons_chunk_pre P k 1 t ck ++ ActWgmmaWait (tr_role k 1) 1 :: (if negb (tr_split tp) then [tr_bar1 k] else []) ++ tail1)
      by (rewrite Hp1'; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); exact Hp1).
    destruct (Awqo0 (tr_role k 1) (fun H => Hr01_ne (eq_sym H))) as [Hq1_eq Hp1_eq].
    destruct (Hone 1 st1 p1 _ ltac:(lia) Hi1 Hks1 ltac:(rewrite Hp1_eq; exact (proj1 (Hwq_in 1 ltac:(lia)))) ltac:(rewrite Hq1_eq; exact (proj2 (Hwq_in 1 ltac:(lia)))) Hp1_1)
      as (tr2 & st2 & p2 & Hk2 & Hi2 & Hks2 & Hp2' & B1 & B2 & B3 & B4 & B5 & B6 & Bslo & Brd & Bpend1 & Bwq1 & Bwqo1 & B7 & B8).
    (* Optional tr_bar1 k when negb (tr_split tp) *)
    destruct (tr_split tp) eqn:Hsp; cbn [negb app] in *.
    - exists (tr1 ++ tr2), st2, ks, p2; split_and; try assumption; try congruence; try reflexivity; try lia.
      + eapply tr_ksched_trans; [exact Hk1 | exact Hk2].
      + rewrite Hp2'; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hr01_ne), Hp1'; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
      + rewrite Hp2'; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
      + intros q Hq0 Hq1; rewrite Hp2'; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hq1), Hp1'; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hq0); reflexivity.
      + intro s0; destruct (B6 s0) as (X1 & X3); destruct (A6 s0) as (Y1 & Y3); split; congruence.
      + intros s0 Hns0; rewrite (Bslo s0 (fun stg x => Hns0 1 stg x ltac:(lia))), (Aslo s0 (fun stg x => Hns0 0 stg x ltac:(lia))); reflexivity.
      + intros s0 rr re Hin; destruct (Brd s0 rr re Hin) as [Hin1 | (stg & x & Hstg & -> & Hx & -> & ->)].
        * destruct (Ard s0 rr re Hin1) as [Hin0 | (stg & x & Hstg & -> & Hx & -> & ->)]; [left; exact Hin0|].
          right; exists 0, stg, x; split_and; try assumption; try lia; try reflexivity; try exact (B7 (tr_role k 0)); try discriminate.
        * right; exists 1, stg, x; split_and; try assumption; try lia; try reflexivity; try discriminate.
      + intros c Hc; destruct c as [|[|?]]; try lia;
          [destruct (Bwqo1 (tr_role k 0) Hr01_ne) as [X1 X2]; rewrite X1, X2; split; assumption
          |split; assumption].
      + intros q0 Hq0 Hq1; destruct (Bwqo1 q0 Hq1) as [X1 X2]; destruct (Awqo0 q0 Hq0) as [Y1 Y2]; split; congruence.
      + intro q0; pose proof (A7 q0); pose proof (B7 q0); lia.
      + intros q0 Hq0 Hq1; rewrite (B8 q0 Hq1), (A8 q0 Hq0); reflexivity.
    - assert (Hp2_0 : p2 (tr_role k 0) = tr_bar1 k :: tail0)
        by (rewrite Hp2'; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hr01_ne), Hp1'; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
      assert (Hp2_1 : p2 (tr_role k 1) = tr_bar1 k :: tail1)
        by (rewrite Hp2'; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
      assert (Hrd_b : tr_ready tp st2 p2 (tr_bar1 k) (pass_barrier p2 (tr_cons_roles k))).
      { unfold tr_bar1; apply tr_ready_bar; [unfold tr_cons_roles; discriminate|].
        intros q Hin; unfold tr_cons_roles in Hin; destruct Hin as [<- | [<- | []]]; [exists tail0; exact Hp2_0 | exists tail1; exact Hp2_1]. }
      destruct (tr_inv_step tp P Hwf Hpok st2 p2 (tr_bar1 k) _ Hi2 Hrd_b) as [Hne_b Hnext_b].
      destruct (non_trywait_step_some st2 (tr_bar1 k) I Hne_b) as [st3 Hs3].
      set (ks3 := tr_teach tp st2 st3 ks (tr_bar1 k)).
      assert (Hks3 : ks_ok st3 ks3) by (exact (tr_ks_ok_step tp st2 (tr_bar1 k) st3 ks Hs3 Hks2)).
      specialize (Hnext_b st3 Hs3).
      destruct (tr_kn_all_lead_step_mono tp st2 (tr_bar1 k) st3 ks Hs3 Hks2) as [Hka3 Hkl3].
      assert (Hbar1_acc : forall c1 c2, c1 < 2 -> c2 < 2 ->
        own_epoch st2 (tr_role k c1) <= count_of (kn_all ks3 (tr_role k c2)) (FAcc (tr_role k c1))).
      { intros c1 c2 Hc1 Hc2;
          assert (Hin1 : In (tr_role k c1) (tr_cons_roles k)) by (unfold tr_cons_roles; destruct c1 as [|[|?]]; cbn; auto; lia);
          assert (Hin2 : In (tr_role k c2) (tr_cons_roles k)) by (unfold tr_cons_roles; destruct c2 as [|[|?]]; cbn; auto; lia);
          unfold ks3, tr_bar1, tr_teach; destruct (tr_clustered tp);
            (cbn [cluster_teach_mc cluster_teach teach set_kn kn_all];
             rewrite (proj2 (nat_in_list_true_iff _ _) Hin2);
             eapply Nat.le_trans; [apply count_of_role_gives_acc | apply (count_of_fold_join_ge_in _ _ _ (tr_role k c1) _ Hin1)]). }
      assert (Hb_meta : es_n_roles st3 = es_n_roles st2 /\ es_n_slots st3 = es_n_slots st2 /\
                        es_role_threads st3 = es_role_threads st2 /\ es_slots st3 = es_slots st2 /\
                        es_mbars st3 = es_mbars st2 /\ es_unfenced st3 = es_unfenced st2 /\
                        wgmma_q_eq st3 st2 /\
                        (forall q0, q0 <> tr_role k 0 -> q0 <> tr_role k 1 -> own_epoch st3 q0 = own_epoch st2 q0)).
      { unfold epoch_step in Hs3; destruct (act_wf st2 (tr_bar1 k)); [|discriminate]; unfold tr_bar1 in Hs3; cbn [epoch_step_core] in Hs3;
          destruct (bar_ok st2 _ _ _); [|discriminate]; injection Hs3 as <-.
        destruct (bar_sync_keeps_queues (bar_bind st2 (tr_bar1_id k) (tr_cons_roles k) 256) (tr_cons_roles k) 0)
          as (_ & _ & _ & Msl & Mmb & _ & _ & Muf & Mnr & Mns & Mth).
        split_and; try (unfold bar_bind in *; destruct (es_bars st2 (tr_bar1_id k)); cbn in *; assumption).
        - intro q0; destruct (bar_sync_keeps_queues (bar_bind st2 (tr_bar1_id k) (tr_cons_roles k) 256) (tr_cons_roles k) q0) as [Hq1 [Hq2 _]];
            unfold bar_bind in *; destruct (es_bars st2 (tr_bar1_id k)); cbn in *; split; assumption.
        - intros q0 Hq0 Hq1; unfold own_epoch;
            rewrite bar_sync_vc_outside by (unfold tr_cons_roles; intros [H|[H|[]]]; [exact (Hq0 (eq_sym H)) | exact (Hq1 (eq_sym H))]);
            unfold bar_bind; destruct (es_bars st2 (tr_bar1_id k)); reflexivity. }
      destruct Hb_meta as (C1 & C2 & C3 & C4 & C5 & C6 & Cwq & C7).
      exists (tr1 ++ tr2 ++ [(tr_bar1 k, tr_act_phase tp st2 (tr_bar1 k))]), st3, ks3, (pass_barrier p2 (tr_cons_roles k));
        split_and; try assumption; try congruence;
        try (unfold ks3, tr_bar1, tr_teach; destruct (tr_clustered tp); reflexivity).
      + eapply tr_ksched_trans; [exact Hk1 | eapply tr_ksched_trans; [exact Hk2 | apply tr_ksched_one; [exact Hrd_b | exact Hs3 | unfold tr_needs_met, tr_bar1; destruct (tr_clustered tp); reflexivity]]].
      + unfold pass_barrier, tr_cons_roles, nat_in_list; cbn [existsb]; rewrite Nat.eqb_refl, Hp2_0; reflexivity.
      + unfold pass_barrier, tr_cons_roles, nat_in_list; cbn [existsb]; rewrite Nat.eqb_refl, Bool.orb_true_r, Hp2_1; reflexivity.
      + intros q Hq0 Hq1; unfold pass_barrier, tr_cons_roles, nat_in_list; cbn [existsb];
          rewrite (proj2 (Nat.eqb_neq _ _) Hq0), (proj2 (Nat.eqb_neq _ _) Hq1); cbn [orb];
          rewrite Hp2'; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hq1), Hp1'; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hq0); reflexivity.
      + intro s0; rewrite C4; destruct (B6 s0) as (X1 & X3); destruct (A6 s0) as (Y1 & Y3); split; congruence.
      + intros s0 Hns0; rewrite C4, (Bslo s0 (fun stg x => Hns0 1 stg x ltac:(lia))), (Aslo s0 (fun stg x => Hns0 0 stg x ltac:(lia))); reflexivity.
      + intros s0 rr re Hin; rewrite C4 in Hin; destruct (Brd s0 rr re Hin) as [Hin1 | (stg & x & Hstg & -> & Hx & -> & ->)].
        * destruct (Ard s0 rr re Hin1) as [Hin0 | (stg & x & Hstg & -> & Hx & -> & ->)]; [left; exact Hin0|].
          right; exists 0, stg, x; split_and; try assumption; try lia; try reflexivity.
          -- pose proof (B7 (tr_role k 0)); pose proof (epoch_step_own_epoch_mono st2 (tr_bar1 k) st3 (tr_role k 0) Hs3); lia.
          -- intros _ c2 Hc2; eapply Nat.le_trans; [exact (B7 (tr_role k 0)) | exact (Hbar1_acc 0 c2 ltac:(lia) Hc2)].
        * right; exists 1, stg, x; split_and; try assumption; try lia; try reflexivity.
          -- exact (epoch_step_own_epoch_mono st2 (tr_bar1 k) st3 (tr_role k 1) Hs3).
          -- intros _ c2 Hc2; exact (Hbar1_acc 1 c2 ltac:(lia) Hc2).
      + intros c Hc; destruct (Cwq (tr_role k c)) as [Z1 Z2]; rewrite Z1, Z2; destruct c as [|[|?]]; try lia;
          [destruct (Bwqo1 (tr_role k 0) Hr01_ne) as [X1 X2]; rewrite X1, X2; split; assumption
          |split; assumption].
      + intros q0 Hq0 Hq1; destruct (Cwq q0) as [Z1 Z2]; destruct (Bwqo1 q0 Hq1) as [X1 X2]; destruct (Awqo0 q0 Hq0) as [Y1 Y2]; split; congruence.
      + intro q0; pose proof (A7 q0); pose proof (B7 q0); pose proof (epoch_step_own_epoch_mono st2 (tr_bar1 k) st3 q0 Hs3); lia.
      + intros q0 Hq0 Hq1; rewrite (C7 q0 Hq0 Hq1), (B8 q0 Hq1), (A8 q0 Hq0); reflexivity.
  Qed.

  (** Helper: single mbarrier arrival ([ActMbarArrive] local = 128 or [ActMbarArriveWarps] remote = 4). *)
  Lemma tr_know_mempty_arrive : forall r_id m delta is_remote q st ks p tail mbe,
    (is_remote = false -> delta = 128) ->
    (is_remote = true -> delta = 4 /\ tr_clustered tp = true) ->
    let a := if is_remote then ActMbarArriveWarps r_id m else ActMbarArrive r_id m 1 false in
    tr_inv tp P st p ->
    ks_ok st ks ->
    es_n_roles st = NC * tr_n_roles_cta ->
    es_role_threads st = tr_threads ->
    knows_mbar ks (kn_all ks r_id) m = true ->
    count_of (kn_all ks r_id) (FPhase m) = q ->
    es_mbars st m = Some mbe ->
    mb_init_arrivals mbe = tr_empty_arrivals tp ->
    mb_phase mbe = q ->
    mb_pending_tx mbe = 0 ->
    mb_issued_tmas mbe = 0 ->
    mb_completed_tmas mbe = 0 ->
    mb_phase_slots mbe = [] ->
    mb_arrived mbe + delta <= tr_empty_arrivals tp ->
    (forall e v, In (e, v) (kn_env ks) -> e <= own_epoch st env_r) ->
    p r_id = a :: tail ->
    exists st' ks',
      tr_ksched tp st ks p [(a, tr_act_phase tp st a)] st' ks' (set_prog p r_id tail) /\
      tr_inv tp P st' (set_prog p r_id tail) /\
      ks_ok st' ks' /\
      es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
      es_role_threads st' = es_role_threads st /\ es_slots st' = es_slots st /\
      es_unfenced st' = es_unfenced st /\
      wgmma_q_eq st' st /\
      (forall q0, own_epoch st q0 <= own_epoch st' q0) /\
      (forall q0, q0 <> r_id -> q0 <> env_r -> own_epoch st' q0 = own_epoch st q0) /\
      (forall m0, m0 <> m -> es_mbars st' m0 = es_mbars st m0) /\
      kn_all ks' = kn_all ks /\ kn_lead ks' = kn_lead ks /\ kn_init ks' = kn_init ks /\
      kn_rf ks' = kn_rf ks /\ kn_fence ks' = kn_fence ks /\ kn_px ks' = kn_px ks /\
      (forall m0, m0 <> m -> kn_now ks' m0 = kn_now ks m0 /\ kn_done ks' m0 = kn_done ks m0) /\
      (forall e v, In (e, v) (kn_env ks') -> e <= own_epoch st' env_r) /\
      (forall e v, find (fun z => fst z =? e) (kn_env ks) = Some (e, v) ->
                   find (fun z => fst z =? e) (kn_env ks') = Some (e, v)) /\
      (mb_arrived mbe + delta < tr_empty_arrivals tp ->
        (exists mbe', es_mbars st' m = Some mbe' /\
          mb_init_arrivals mbe' = tr_empty_arrivals tp /\ mb_phase mbe' = q /\
          mb_arrived mbe' = mb_arrived mbe + delta /\ mb_pending_tx mbe' = 0 /\
          mb_issued_tmas mbe' = 0 /\ mb_completed_tmas mbe' = 0 /\ mb_phase_slots mbe' = []) /\
        kn_now ks' m = know_join (role_gives st ks r_id) (kn_now ks m) /\
        kn_done ks' m = kn_done ks m) /\
      (mb_arrived mbe + delta = tr_empty_arrivals tp ->
        (exists mbe', es_mbars st' m = Some mbe' /\
          mb_init_arrivals mbe' = tr_empty_arrivals tp /\ mb_phase mbe' = S q /\
          mb_arrived mbe' = 0 /\ mb_pending_tx mbe' = 0 /\
          mb_issued_tmas mbe' = 0 /\ mb_completed_tmas mbe' = 0 /\ mb_phase_slots mbe' = []) /\
        kn_now ks' m = [] /\
        kn_done ks' m = learn (FPhase m) (S q) (know_join (role_gives st ks r_id) (kn_now ks m))).
  Proof.
    intros r_id m delta is_remote q st ks p tail mbe Hdl Hdr a Hinv Hks Hnr Hth Hkm Hph
           Embe Mia Mph Mtx Mis Mcp Mps Hle Henvb Hpr.
    assert (Hact : act_role a = Some r_id) by (unfold a; destruct is_remote; reflexivity).
    assert (Hntw : match a with ActMbarTryWait _ _ _ _ => False | _ => True end) by (unfold a; destruct is_remote; exact I).
    assert (Hrd : tr_ready tp st p a (set_prog p r_id tail)) by (eapply tr_ready_role; [exact Hpr | exact Hact]).
    destruct (tr_inv_step tp P Hwf Hpok st p a _ Hinv Hrd) as [Hne Hnext].
    destruct (non_trywait_step_some st a Hntw Hne) as [st1 Hs1].
    set (ks1 := tr_teach tp st st1 ks a).
    assert (Hks1 : ks_ok st1 ks1) by (exact (tr_ks_ok_step tp st a st1 ks Hs1 Hks)).
    specialize (Hnext st1 Hs1).
    assert (Hnm : tr_needs_met tp st ks a = true).
    { unfold tr_needs_met, a; destruct is_remote.
      - destruct (Hdr eq_refl) as [_ Hcl]; rewrite Hcl; cbn [cluster_needs_met];
          apply andb_true_intro; split; [exact Hkm | unfold phase_of; rewrite Embe, Mph, Hph; apply Nat.eqb_refl].
      - destruct (tr_clustered tp); cbn [cluster_needs_met needs_met];
          apply andb_true_intro; split; [exact Hkm | unfold phase_of; rewrite Embe, Mph, Hph; apply Nat.eqb_refl
                                        |exact Hkm | unfold phase_of; rewrite Embe, Mph, Hph; apply Nat.eqb_refl]. }
    assert (Hmb_core : exists mbe_pre,
      st1 = mbar_maybe_complete st m mbe_pre /\
      mb_init_arrivals mbe_pre = tr_empty_arrivals tp /\
      mb_phase mbe_pre = q /\
      mb_arrived mbe_pre = mb_arrived mbe + delta /\
      mb_pending_tx mbe_pre = 0 /\ mb_issued_tmas mbe_pre = 0 /\
      mb_completed_tmas mbe_pre = 0 /\ mb_phase_slots mbe_pre = []).
    { unfold epoch_step in Hs1; destruct (act_wf st a); [|discriminate]; unfold a in Hs1; destruct is_remote;
        (cbn [epoch_step_core] in Hs1; rewrite Embe, Hth in Hs1; unfold tr_threads in Hs1;
         try change (128 / 32) with 4 in Hs1; cbn [Nat.mul] in Hs1;
         match type of Hs1 with (if ?b then _ else _) = _ => destruct b; [|discriminate] end;
         injection Hs1 as <-; eexists; split; [reflexivity|]; cbn);
        [destruct (Hdr eq_refl) as [-> _]; split_and; try assumption; lia
        |rewrite (Hdl eq_refl); split_and; try assumption; lia]. }
    destruct Hmb_core as (mbe_pre & Est1 & P1 & P2 & P3 & P4 & P5 & P6 & P7).
    destruct (Nat.eq_dec (mb_arrived mbe + delta) (tr_empty_arrivals tp)) as [Hclose | Hopen].
    - (* Closing arrival: phase q -> S q *)
      assert (Est1_cl : st1 = upd_mbar (upd_role st env_r (set_role_vc (es_roles st env_r) (vc_set env_r (S (own_epoch st env_r)) (rs_vc (es_roles st env_r)))))
                                       m (mk_mbar_record (mb_init_arrivals mbe_pre) (mb_init_role mbe_pre) (mb_init_vc mbe_pre) (mb_fenced_init mbe_pre)
                                            (S q) 0 0 0 0 vc_empty [] (fun p0 => if p0 =? q then Some (vc_set env_r (S (own_epoch st env_r)) (mb_phase_vc mbe_pre)) else mb_completed_vcs mbe_pre p0))).
      { rewrite Est1; unfold mbar_maybe_complete; rewrite P1, P2, P3, P4, P5, P6, P7, Hclose, !Nat.eqb_refl; cbn [andb fold_left];
          unfold role_env; rewrite Hnr; fold env_r; reflexivity. }
      assert (Hown1_env : own_epoch st1 env_r = S (own_epoch st env_r)).
      { rewrite Est1_cl; unfold own_epoch; cbn [es_roles upd_mbar]; rewrite upd_role_same; cbn [rs_vc set_role_vc];
          unfold vc_set; rewrite Nat.eqb_refl; reflexivity. }
      assert (Emb1_m : exists mbe', es_mbars st1 m = Some mbe' /\
        mb_init_arrivals mbe' = tr_empty_arrivals tp /\ mb_phase mbe' = S q /\
        mb_arrived mbe' = 0 /\ mb_pending_tx mbe' = 0 /\ mb_issued_tmas mbe' = 0 /\
        mb_completed_tmas mbe' = 0 /\ mb_phase_slots mbe' = []).
      { rewrite Est1_cl; eexists; split_and; [cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; reflexivity | exact P1 | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity]. }
      destruct Emb1_m as (mbe1 & Embe1 & N1 & N2 & N3 & N4 & N5 & N6 & N7).
      assert (Hks1_cl :
        kn_all ks1 = kn_all ks /\ kn_lead ks1 = kn_lead ks /\ kn_init ks1 = kn_init ks /\
        kn_rf ks1 = kn_rf ks /\ kn_fence ks1 = kn_fence ks /\ kn_px ks1 = kn_px ks /\
        (forall m0, m0 <> m -> kn_now ks1 m0 = kn_now ks m0 /\ kn_done ks1 m0 = kn_done ks m0) /\
        kn_now ks1 m = [] /\
        kn_done ks1 m = learn (FPhase m) (S q) (know_join (role_gives st ks r_id) (kn_now ks m)) /\
        kn_env ks1 = (S (own_epoch st env_r), (m, S q)) :: kn_env ks).
      { assert (Hnr1 : es_n_roles st1 = env_r) by (rewrite Est1_cl; exact Hnr).
        unfold ks1, a, tr_teach; destruct is_remote.
        - destruct (Hdr eq_refl) as [_ Hcl]; rewrite Hcl; cbn [cluster_teach_mc cluster_teach]; unfold close_phase;
            unfold phase_of, role_env; rewrite Embe, Embe1, Mph, N2, (proj2 (Nat.eqb_neq q (S q)) ltac:(lia)), Hnr1, Hown1_env;
            cbn [set_kn kn_all kn_lead kn_init kn_rf kn_fence kn_px kn_now kn_done kn_env]; unfold upd;
            rewrite !Nat.eqb_refl; split_and; try reflexivity;
            intros m0 Hm0; rewrite (proj2 (Nat.eqb_neq m0 m) Hm0); split; reflexivity.
        - destruct (tr_clustered tp); cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase;
            unfold phase_of, role_env; rewrite Embe, Embe1, Mph, N2, (proj2 (Nat.eqb_neq q (S q)) ltac:(lia)), Hnr1, Hown1_env;
            cbn [set_kn kn_all kn_lead kn_init kn_rf kn_fence kn_px kn_now kn_done kn_env]; unfold upd;
            rewrite !Nat.eqb_refl; split_and; try reflexivity;
            intros m0 Hm0; rewrite (proj2 (Nat.eqb_neq m0 m) Hm0); split; reflexivity. }
      destruct Hks1_cl as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10).
      exists st1, ks1; split_and; try assumption;
        try (rewrite Est1_cl; reflexivity).
      + apply tr_ksched_one; assumption.
      + intro q0; rewrite Est1_cl; cbn [es_roles upd_mbar];
          destruct (Nat.eqb_spec q0 env_r) as [->|Hq2]; [rewrite upd_role_same; split; reflexivity | rewrite upd_role_other by exact Hq2; split; reflexivity].
      + intro q0; exact (epoch_step_own_epoch_mono st a st1 q0 Hs1).
      + intros q0 _ Hq2; rewrite Est1_cl; unfold own_epoch; cbn [es_roles upd_mbar];
          rewrite upd_role_other by exact Hq2; reflexivity.
      + intros m0 Hm0; rewrite Est1_cl; cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq m0 m) Hm0); reflexivity.
      + intros e v Hin; rewrite K10 in Hin; rewrite Hown1_env;
          destruct Hin as [Heq | Hin]; [injection Heq as <- _; lia | pose proof (Henvb e v Hin); lia].
      + intros e v Hf; rewrite K10; apply find_env_cons_old; [intros e0 v0 Hin; pose proof (Henvb e0 v0 Hin); lia | exact Hf].
      + intro Hlt; lia.
      + intros _; split_and; [exists mbe1; split_and; assumption | exact K8 | exact K9].
    - (* Non-closing arrival: phase stays q *)
      assert (Est1_op : st1 = upd_mbar st m mbe_pre).
      { rewrite Est1; unfold mbar_maybe_complete; rewrite P1, P3, (proj2 (Nat.eqb_neq _ _) Hopen); reflexivity. }
      assert (Emb1_m : es_mbars st1 m = Some mbe_pre) by (rewrite Est1_op; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; reflexivity).
      assert (Hks1_op :
        kn_all ks1 = kn_all ks /\ kn_lead ks1 = kn_lead ks /\ kn_init ks1 = kn_init ks /\
        kn_rf ks1 = kn_rf ks /\ kn_fence ks1 = kn_fence ks /\ kn_px ks1 = kn_px ks /\
        kn_done ks1 = kn_done ks /\ kn_env ks1 = kn_env ks /\
        (forall m0, m0 <> m -> kn_now ks1 m0 = kn_now ks m0) /\
        kn_now ks1 m = know_join (role_gives st ks r_id) (kn_now ks m)).
      { unfold ks1, a, tr_teach; destruct is_remote.
        - destruct (Hdr eq_refl) as [_ Hcl]; rewrite Hcl; cbn [cluster_teach_mc cluster_teach]; unfold close_phase;
            unfold phase_of; rewrite Embe, Emb1_m, Mph, P2, Nat.eqb_refl;
            cbn [set_kn kn_all kn_lead kn_init kn_rf kn_fence kn_px kn_now kn_done kn_env]; unfold upd;
            rewrite Nat.eqb_refl; split_and; try reflexivity;
            intros m0 Hm0; rewrite (proj2 (Nat.eqb_neq m0 m) Hm0); reflexivity.
        - destruct (tr_clustered tp); cbn [cluster_teach_mc cluster_teach teach]; unfold close_phase;
            unfold phase_of; rewrite Embe, Emb1_m, Mph, P2, Nat.eqb_refl;
            cbn [set_kn kn_all kn_lead kn_init kn_rf kn_fence kn_px kn_now kn_done kn_env]; unfold upd;
            rewrite Nat.eqb_refl; split_and; try reflexivity;
            intros m0 Hm0; rewrite (proj2 (Nat.eqb_neq m0 m) Hm0); reflexivity. }
      destruct Hks1_op as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10).
      exists st1, ks1; split_and; try assumption;
        try (rewrite Est1_op; reflexivity).
      + apply tr_ksched_one; assumption.
      + intro q0; rewrite Est1_op; split; reflexivity.
      + intros m0 Hm0; rewrite Est1_op; cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq m0 m) Hm0); reflexivity.
      + intros m0 Hm0; rewrite K7, (K9 m0 Hm0); split; reflexivity.
      + intros e v Hin; rewrite K8 in Hin; pose proof (epoch_step_own_epoch_mono st a st1 env_r Hs1); pose proof (Henvb e v Hin); lia.
      + intros e v Hf; rewrite K8; exact Hf.
      + intros _; split_and; [exists mbe_pre; split_and; assumption | exact K10 | rewrite K7; reflexivity].
      + intro Heq; contradiction.
  Qed.

  (** Helper: run ONE consumer [(k, c)] from [after_w1] through [ActMbarArrive] (+ [ActMbarArriveWarps]). *)
  Lemma tr_know_chunk_cons_round_one : forall k c t ck st ks p tail,
    k < NC -> c < 2 -> t < T -> ck < C ->
    let g := t * C + ck in
    let r := g mod SR in
    let s := g mod OP in
    let q := g / SR in
    let rid := tr_role k c in
    let opA := tr_slot tp k (tr_opA_loc tp c s) in
    let opB := tr_slot tp k (tr_opB_loc tp c s) in
    tr_inv tp P st p ->
    ks_ok st ks ->
    es_n_roles st = NC * tr_n_roles_cta ->
    es_n_slots st = NC * S_ ->
    es_role_threads st = tr_threads ->
    es_unfenced st = [] ->
    (forall e v, In (e, v) (kn_env ks) -> e <= own_epoch st env_r) ->
    (forall k0 r0, k0 < NC -> r0 < SR ->
      knows_mbar ks (kn_all ks rid) (tr_mfull tp k0 r0) = true /\
      knows_mbar ks (kn_all ks rid) (tr_mempty tp k0 r0) = true) ->
    q <= count_of (kn_all ks rid) (FPhase (tr_mfull tp k r)) ->
    (exists mbf, es_mbars st (tr_mfull tp k r) = Some mbf /\ mb_phase mbf = S q) ->
    count_of (kn_done ks (tr_mfull tp k r)) (FPhase (tr_mfull tp k r)) = S q ->
    q <= count_of (kn_done ks (tr_mfull tp k r)) (FPhase (tr_mempty tp k r)) ->
    (tr_clustered tp = true -> q <= count_of (kn_done ks (tr_mfull tp k r)) (FPhase (tr_mempty tp (1 - k) r))) ->
    (exists mbe, es_mbars st (tr_mempty tp k r) = Some mbe /\
      mb_init_arrivals mbe = tr_empty_arrivals tp /\ mb_phase mbe = q /\
      mb_pending_tx mbe = 0 /\ mb_issued_tmas mbe = 0 /\ mb_completed_tmas mbe = 0 /\
      mb_phase_slots mbe = [] /\ mb_arrived mbe + 128 <= tr_empty_arrivals tp) ->
    (tr_clustered tp = true -> exists mbe_p, es_mbars st (tr_mempty tp (1 - k) r) = Some mbe_p /\
      mb_init_arrivals mbe_p = tr_empty_arrivals tp /\ mb_phase mbe_p = q /\
      mb_pending_tx mbe_p = 0 /\ mb_issued_tmas mbe_p = 0 /\ mb_completed_tmas mbe_p = 0 /\
      mb_phase_slots mbe_p = [] /\ mb_arrived mbe_p + 4 <= tr_empty_arrivals tp) ->
    (forall x, In x (tr_raw_stage_slots tp r) ->
      exists e, sl_writer (es_slots st (tr_slot tp k x)) = Some (env_r, e) /\
        find (fun z => fst z =? e) (kn_env ks) = Some (e, (tr_mfull tp k r, S q))) ->
    knows_writer st ks (kn_all ks rid) opA = true ->
    knows_readers st (kn_all ks rid) opA = true ->
    knows_writer st ks (kn_all ks rid) opB = true ->
    knows_readers st (kn_all ks rid) opB = true ->
    (forall s0, sl_proxy (es_slots st s0) = VisGeneric -> sl_writer (es_slots st s0) = Some (rid, own_epoch st rid) -> False) ->
    (forall s0, s0 <> opA -> s0 <> opB ->
      sl_proxy (es_slots st s0) = VisGeneric ->
      match sl_writer (es_slots st s0) with Some (wr, _) => wr <> rid | None => True end) ->
    p rid =
      trp_cons_chunk_after_w1 P k c t ck ++
      [ActMbarTryWait rid (tr_mfull tp k r) (Nat.odd q) false] ++
      trp_cons_rd_pre P k c t ck ++ [ActGenericWrite rid opA] ++
      trp_cons_rd_mid P k c t ck ++ [ActGenericWrite rid opB] ++
      trp_cons_rd_post P k c t ck ++
      [ActFenceProxyAsync rid false; ActMbarArrive rid (tr_mempty tp k r) 1 false] ++
      (if tr_clustered tp then [ActMbarArriveWarps rid (tr_mempty tp (1 - k) r)] else []) ++ tail ->
    exists tr st' ks' p' ep_arr fn_arr,
      tr_ksched tp st ks p tr st' ks' p' /\
      tr_inv tp P st' p' /\
      ks_ok st' ks' /\
      (forall q0, p' q0 = set_prog p rid tail q0) /\
      es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
      es_role_threads st' = es_role_threads st /\ es_unfenced st' = [] /\
      wgmma_q_eq st' st /\
      (forall q0, own_epoch st q0 <= own_epoch st' q0) /\
      (forall q0, q0 <> rid -> q0 <> env_r -> own_epoch st' q0 = own_epoch st q0) /\
      ep_arr <= own_epoch st' rid /\
      kn_fence ks rid <= fn_arr /\
      fn_arr = kn_fence ks' rid /\
      (forall q0, q0 <> rid -> kn_fence ks' q0 = kn_fence ks q0) /\
      (* opA and opB written & fenced *)
      (exists weA, sl_writer (es_slots st' opA) = Some (rid, weA) /\ weA <= ep_arr) /\
      sl_readers (es_slots st' opA) = [] /\ sl_proxy (es_slots st' opA) = VisBoth /\
      kn_px ks' opA = Some (rid, fn_arr) /\
      (exists weB, sl_writer (es_slots st' opB) = Some (rid, weB) /\ weB <= ep_arr) /\
      sl_readers (es_slots st' opB) = [] /\ sl_proxy (es_slots st' opB) = VisBoth /\
      kn_px ks' opB = Some (rid, fn_arr) /\
      (forall s0, s0 <> opA -> s0 <> opB -> kn_px ks' s0 = kn_px ks s0) /\
      (* raw slots of CTA k stage r: writer/proxy preserved, readers & kn_rf bounded by (ep_arr, fn_arr) *)
      (forall x, In x (tr_raw_stage_slots tp r) ->
        sl_writer (es_slots st' (tr_slot tp k x)) = sl_writer (es_slots st (tr_slot tp k x)) /\
        sl_proxy (es_slots st' (tr_slot tp k x)) = sl_proxy (es_slots st (tr_slot tp k x)) /\
        (forall rr re, In (rr, re) (sl_readers (es_slots st' (tr_slot tp k x))) ->
          In (rr, re) (sl_readers (es_slots st (tr_slot tp k x))) \/ (rr = rid /\ re <= ep_arr)) /\
        (forall f0 n0, In (f0, n0) (kn_rf ks' (tr_slot tp k x)) ->
          In (f0, n0) (kn_rf ks (tr_slot tp k x)) \/ (f0 = FFence rid /\ n0 <= fn_arr))) /\
      (* all other slots completely untouched *)
      (forall s0, s0 <> opA -> s0 <> opB ->
        (forall x, In x (tr_raw_stage_slots tp r) -> s0 <> tr_slot tp k x) ->
        es_slots st' s0 = es_slots st s0 /\ kn_rf ks' s0 = kn_rf ks s0) /\
      (* knowledge monotonicity & post-trywait knowledge *)
      kn_init ks' = kn_init ks /\
      (forall q0, q0 <> rid -> kn_all ks' q0 = kn_all ks q0 /\ kn_lead ks' q0 = kn_lead ks q0) /\
      (forall f, count_of (kn_all ks rid) f <= count_of (kn_all ks' rid) f) /\
      (forall f, count_of (kn_lead ks rid) f <= count_of (kn_lead ks' rid) f) /\
      S q <= count_of (kn_all ks' rid) (FPhase (tr_mfull tp k r)) /\
      (forall e v, In (e, v) (kn_env ks') -> e <= own_epoch st' env_r) /\
      (forall e v, find (fun z => fst z =? e) (kn_env ks) = Some (e, v) ->
                   find (fun z => fst z =? e) (kn_env ks') = Some (e, v)) /\
      (* mbarriers other than mempty k r (and mempty (1-k) r if clustered) untouched *)
      (forall m, m <> tr_mempty tp k r -> (tr_clustered tp = true -> m <> tr_mempty tp (1 - k) r) ->
        es_mbars st' m = es_mbars st m /\ kn_now ks' m = kn_now ks m /\ kn_done ks' m = kn_done ks m) /\
      (* mempty k r arrival effect *)
      (forall mbe_old, es_mbars st (tr_mempty tp k r) = Some mbe_old ->
        (mb_arrived mbe_old + 128 < tr_empty_arrivals tp ->
          (exists mbe', es_mbars st' (tr_mempty tp k r) = Some mbe' /\
            mb_init_arrivals mbe' = tr_empty_arrivals tp /\ mb_phase mbe' = q /\
            mb_arrived mbe' = mb_arrived mbe_old + 128 /\ mb_pending_tx mbe' = 0 /\
            mb_issued_tmas mbe' = 0 /\ mb_completed_tmas mbe' = 0 /\ mb_phase_slots mbe' = []) /\
          kn_done ks' (tr_mempty tp k r) = kn_done ks (tr_mempty tp k r) /\
          (forall f, count_of (kn_now ks (tr_mempty tp k r)) f <= count_of (kn_now ks' (tr_mempty tp k r)) f) /\
          ep_arr <= count_of (kn_now ks' (tr_mempty tp k r)) (FAcc rid) /\
          fn_arr <= count_of (kn_now ks' (tr_mempty tp k r)) (FFence rid) /\
          S q <= count_of (kn_now ks' (tr_mempty tp k r)) (FPhase (tr_mfull tp k r))) /\
        (mb_arrived mbe_old + 128 = tr_empty_arrivals tp ->
          (exists mbe', es_mbars st' (tr_mempty tp k r) = Some mbe' /\
            mb_init_arrivals mbe' = tr_empty_arrivals tp /\ mb_phase mbe' = S q /\
            mb_arrived mbe' = 0 /\ mb_pending_tx mbe' = 0 /\
            mb_issued_tmas mbe' = 0 /\ mb_completed_tmas mbe' = 0 /\ mb_phase_slots mbe' = []) /\
          kn_now ks' (tr_mempty tp k r) = [] /\
          (forall f, count_of (kn_now ks (tr_mempty tp k r)) f <= count_of (kn_done ks' (tr_mempty tp k r)) f) /\
          S q <= count_of (kn_done ks' (tr_mempty tp k r)) (FPhase (tr_mempty tp k r)) /\
          ep_arr <= count_of (kn_done ks' (tr_mempty tp k r)) (FAcc rid) /\
          fn_arr <= count_of (kn_done ks' (tr_mempty tp k r)) (FFence rid) /\
          S q <= count_of (kn_done ks' (tr_mempty tp k r)) (FPhase (tr_mfull tp k r)))) /\
      (* mempty (1-k) r remote arrival effect when clustered *)
      (tr_clustered tp = true -> forall mbe_old, es_mbars st (tr_mempty tp (1 - k) r) = Some mbe_old ->
        (mb_arrived mbe_old + 4 < tr_empty_arrivals tp ->
          (exists mbe', es_mbars st' (tr_mempty tp (1 - k) r) = Some mbe' /\
            mb_init_arrivals mbe' = tr_empty_arrivals tp /\ mb_phase mbe' = q /\
            mb_arrived mbe' = mb_arrived mbe_old + 4 /\ mb_pending_tx mbe' = 0 /\
            mb_issued_tmas mbe' = 0 /\ mb_completed_tmas mbe' = 0 /\ mb_phase_slots mbe' = []) /\
          kn_done ks' (tr_mempty tp (1 - k) r) = kn_done ks (tr_mempty tp (1 - k) r) /\
          (forall f, count_of (kn_now ks (tr_mempty tp (1 - k) r)) f <= count_of (kn_now ks' (tr_mempty tp (1 - k) r)) f) /\
          ep_arr <= count_of (kn_now ks' (tr_mempty tp (1 - k) r)) (FAcc rid) /\
          fn_arr <= count_of (kn_now ks' (tr_mempty tp (1 - k) r)) (FFence rid) /\
          S q <= count_of (kn_now ks' (tr_mempty tp (1 - k) r)) (FPhase (tr_mfull tp k r))) /\
        (mb_arrived mbe_old + 4 = tr_empty_arrivals tp ->
          (exists mbe', es_mbars st' (tr_mempty tp (1 - k) r) = Some mbe' /\
            mb_init_arrivals mbe' = tr_empty_arrivals tp /\ mb_phase mbe' = S q /\
            mb_arrived mbe' = 0 /\ mb_pending_tx mbe' = 0 /\
            mb_issued_tmas mbe' = 0 /\ mb_completed_tmas mbe' = 0 /\ mb_phase_slots mbe' = []) /\
          kn_now ks' (tr_mempty tp (1 - k) r) = [] /\
          (forall f, count_of (kn_now ks (tr_mempty tp (1 - k) r)) f <= count_of (kn_done ks' (tr_mempty tp (1 - k) r)) f) /\
          S q <= count_of (kn_done ks' (tr_mempty tp (1 - k) r)) (FPhase (tr_mempty tp (1 - k) r)) /\
          ep_arr <= count_of (kn_done ks' (tr_mempty tp (1 - k) r)) (FAcc rid) /\
          fn_arr <= count_of (kn_done ks' (tr_mempty tp (1 - k) r)) (FFence rid) /\
          S q <= count_of (kn_done ks' (tr_mempty tp (1 - k) r)) (FPhase (tr_mfull tp k r)))).
  Proof.
    intros k c t ck st ks p tail Hk Hc Ht Hck g r s q rid opA opB Hinv Hks Hnr Hns Hth Hunf Henvb
           Hkm Hck_f (mbf & Embf & Ephf) Hdf Hde Hdep (mbe & Embe & Eia & Ephe & Etx & Eis & Ecp & Eps & Ele)
           Hmbep Hraw HkwA HkrA HkwB HkrB _ Hpx_other Hpr.
    pose proof tr_HSR_pos as HSR; pose proof tr_HOP_b as HOP.
    assert (Hr : r < SR) by (unfold r; apply Nat.mod_upper_bound; lia).
    assert (Hs : s < OP) by (unfold s; apply Nat.mod_upper_bound; lia).
    assert (HopA_ne_B : opA <> opB).
    { intro Heq; unfold opA, opB in Heq.
      destruct (tr_slot_inj tp P Hwf k (tr_opA_loc tp c s) k (tr_opB_loc tp c s)
        (tr_op_slot_lt_S tp P c s false Hc Hs) (tr_op_slot_lt_S tp P c s true Hc Hs) Heq) as [_ Eloc];
        unfold tr_opA_loc, tr_opB_loc, tr_opA0_loc, tr_opA1_loc, tr_opB0_loc, tr_opB1_loc, tr_op_base in Eloc;
        destruct (c =? 0); lia. }
    assert (Hraw_ne_opA : forall x, In x (tr_raw_stage_slots tp r) -> tr_slot tp k x <> opA).
    { intros x Hx Heq; unfold opA in Heq;
        destruct (tr_slot_inj tp P Hwf k x k (tr_opA_loc tp c s) (tr_raw_slot_lt_S tp P r x Hr Hx) (tr_op_slot_lt_S tp P c s false Hc Hs) Heq) as [_ Eloc];
        pose proof (tr_raw_slot_bounds tp P r x Hr Hx); pose proof (tr_op_slot_bounds tp P c s false Hc Hs); cbn zeta in *; lia. }
    assert (Hraw_ne_opB : forall x, In x (tr_raw_stage_slots tp r) -> tr_slot tp k x <> opB).
    { intros x Hx Heq; unfold opB in Heq;
        destruct (tr_slot_inj tp P Hwf k x k (tr_opB_loc tp c s) (tr_raw_slot_lt_S tp P r x Hr Hx) (tr_op_slot_lt_S tp P c s true Hc Hs) Heq) as [_ Eloc];
        pose proof (tr_raw_slot_bounds tp P r x Hr Hx); pose proof (tr_op_slot_bounds tp P c s true Hc Hs); cbn zeta in *; lia. }
    rewrite <- ?app_assoc in Hpr; cbn [app] in Hpr.
    (* 1. after_w1 scalars *)
    destruct (tr_ksched_scx_list rid _ st ks p _ Hinv (trp_Hcons_chunk_after_w1 tp P Hpok k c t ck Hk Hc Ht Hck) Hpr)
      as (tr1 & st1 & p1 & Hk1 & Hi1 & Hp1 & A1 & A2 & A3 & A4 & A5 & Awq1 & A7 & A8).
    assert (Hks1 : ks_ok st1 ks)
      by (apply (ks_ok_lift_state st st1 ks); [intro x; rewrite A8; lia | intro m; unfold phase_of; rewrite A5; lia | exact A1 | exact Hks]).
    (* 2. ActMbarTryWait rid (tr_mfull tp k r) (Nat.odd q) false *)
    set (atw := ActMbarTryWait rid (tr_mfull tp k r) (Nat.odd q) false).
    set (tail2 := trp_cons_rd_pre P k c t ck ++ ActGenericWrite rid opA :: trp_cons_rd_mid P k c t ck ++
                  ActGenericWrite rid opB :: trp_cons_rd_post P k c t ck ++
                  ActFenceProxyAsync rid false :: ActMbarArrive rid (tr_mempty tp k r) 1 false ::
                  (if tr_clustered tp then [ActMbarArriveWarps rid (tr_mempty tp (1 - k) r)] else []) ++ tail).
    assert (Hp1_r : p1 rid = atw :: tail2) by (rewrite Hp1; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
    assert (Hrd2 : tr_ready tp st1 p1 atw (set_prog p1 rid tail2)) by (eapply tr_ready_role; [exact Hp1_r | reflexivity]).
    destruct (tr_inv_step tp P Hwf Hpok st1 p1 atw _ Hi1 Hrd2) as [Hne2 Hnext2].
    assert (Hpar_ne : Nat.odd (mb_phase mbf) <> Nat.odd q)
      by (rewrite Ephf, Nat.odd_succ, <- Nat.negb_odd; destruct (Nat.odd q); discriminate).
    destruct (trywait_step_some st1 rid (tr_mfull tp k r) (Nat.odd q) false mbf ltac:(rewrite A5; exact Embf) Hpar_ne Hne2) as [st2 Hs2].
    set (ks2 := tr_teach tp st1 st2 ks atw).
    assert (Hks2 : ks_ok st2 ks2) by (exact (tr_ks_ok_step tp st1 atw st2 ks Hs2 Hks1)).
    specialize (Hnext2 st2 Hs2).
    assert (Hnm2 : tr_needs_met tp st1 ks atw = true).
    { unfold tr_needs_met, cluster_needs_met, needs_met, atw; destruct (tr_clustered tp);
        apply andb_true_intro; split; [exact (proj1 (Hkm k r Hk Hr)) | unfold phase_of; rewrite A5, Embf, Ephf; apply Nat.leb_le; lia
                                      |exact (proj1 (Hkm k r Hk Hr)) | unfold phase_of; rewrite A5, Embf, Ephf; apply Nat.leb_le; lia]. }
    assert (Hst2_meta : es_n_roles st2 = es_n_roles st1 /\ es_n_slots st2 = es_n_slots st1 /\
                        es_role_threads st2 = es_role_threads st1 /\ es_slots st2 = es_slots st1 /\
                        es_mbars st2 = es_mbars st1 /\ es_unfenced st2 = es_unfenced st1 /\
                        wgmma_q_eq st2 st1 /\
                        (forall q0, q0 <> rid -> own_epoch st2 q0 = own_epoch st1 q0)).
    { unfold epoch_step in Hs2; destruct (act_wf st1 _); [|discriminate]; cbn [epoch_step_core] in Hs2;
        rewrite A5, Embf in Hs2;
        destruct (mbar_visible_to _ _ _); [|discriminate];
        destruct (Bool.eqb _ _) eqn:Epar; [discriminate|];
        rewrite Ephf in Hs2; destruct (mb_completed_vcs mbf q); [|discriminate];
        injection Hs2 as <-; split_and; try reflexivity;
        [intro q0; cbn [es_roles]; destruct (Nat.eqb_spec q0 rid) as [->|Hne];
           [rewrite upd_role_same; split; reflexivity | rewrite upd_role_other by exact Hne; split; reflexivity]
        |intros q0 Hq0; unfold own_epoch; cbn [es_roles]; rewrite upd_role_other by exact Hq0; reflexivity]. }
    destruct Hst2_meta as (B1 & B2 & B3 & B4 & B5 & B6 & Bwq2 & Bown_o).
    assert (Hks2_eq : kn_done ks2 = kn_done ks /\ kn_now ks2 = kn_now ks /\ kn_env ks2 = kn_env ks /\
                      kn_init ks2 = kn_init ks /\ kn_rf ks2 = kn_rf ks /\ kn_fence ks2 = kn_fence ks /\ kn_px ks2 = kn_px ks /\
                      kn_all ks2 rid = know_join (kn_done ks (tr_mfull tp k r)) (kn_all ks rid) /\
                      kn_lead ks2 rid = know_join (kn_done ks (tr_mfull tp k r)) (kn_lead ks rid) /\
                      forall q0, q0 <> rid -> kn_all ks2 q0 = kn_all ks q0 /\ kn_lead ks2 q0 = kn_lead ks q0).
    { unfold ks2, atw, tr_teach; destruct (tr_clustered tp); cbn [cluster_teach_mc cluster_teach teach set_kn kn_all kn_lead kn_now kn_done kn_env kn_init kn_rf kn_fence kn_px];
        unfold upd; split_and; try rewrite Nat.eqb_refl; try reflexivity;
        intros q0 Hq0; rewrite (proj2 (Nat.eqb_neq _ _) Hq0); split; reflexivity. }
    destruct Hks2_eq as (K2d & K2n & K2e & K2i & K2rf & K2f & K2px & K2ar & K2lr & K2o).
    assert (Hka2_mono : forall f, count_of (kn_all ks rid) f <= count_of (kn_all ks2 rid) f)
      by (intro f; rewrite K2ar; apply count_of_join_ge_r).
    assert (Hkl2_mono : forall f, count_of (kn_lead ks rid) f <= count_of (kn_lead ks2 rid) f)
      by (intro f; rewrite K2lr; apply count_of_join_ge_r).
    assert (Hka2_done : forall f, count_of (kn_done ks (tr_mfull tp k r)) f <= count_of (kn_all ks2 rid) f)
      by (intro f; rewrite K2ar; apply count_of_join_ge_l).
    assert (Hka2_mf : S q <= count_of (kn_all ks2 rid) (FPhase (tr_mfull tp k r)))
      by (pose proof (Hka2_done (FPhase (tr_mfull tp k r))); lia).
    assert (Hka2_me : count_of (kn_all ks2 rid) (FPhase (tr_mempty tp k r)) = q).
    { destruct Hks2 as (Hle2 & _); pose proof (know_le_count _ _ (FPhase (tr_mempty tp k r)) (Hle2 rid)) as Hub;
        cbn [cur_bound] in Hub; unfold phase_of in Hub; rewrite B5, A5, Embe, Ephe in Hub;
        pose proof (Hka2_done (FPhase (tr_mempty tp k r))); lia. }
    assert (Hka2_mep : tr_clustered tp = true -> count_of (kn_all ks2 rid) (FPhase (tr_mempty tp (1 - k) r)) = q).
    { intro Hcl; destruct (Hmbep Hcl) as (mbe_p & Embep & _ & Ephp & _).
      destruct Hks2 as (Hle2 & _); pose proof (know_le_count _ _ (FPhase (tr_mempty tp (1 - k) r)) (Hle2 rid)) as Hub;
        cbn [cur_bound] in Hub; unfold phase_of in Hub; rewrite B5, A5, Embep, Ephp in Hub;
        pose proof (Hka2_done (FPhase (tr_mempty tp (1 - k) r))); pose proof (Hdep Hcl); lia. }
    assert (Hkw_raw2 : forall x, In x (tr_raw_stage_slots tp r) -> knows_writer st2 ks2 (kn_all ks2 rid) (tr_slot tp k x) = true).
    { intros x Hx; unfold knows_writer, role_env; rewrite B1, A1, Hnr, B4, A4, K2e; fold env_r;
        destruct (Hraw x Hx) as (e & Ew & Ef); rewrite Ew, Nat.eqb_refl, Ef; unfold knows; apply Nat.leb_le; exact Hka2_mf. }
    (* 3. rd_pre *)
    set (p2 := set_prog p1 rid tail2).
    assert (Hp2_r : p2 rid = trp_cons_rd_pre P k c t ck ++ (ActGenericWrite rid opA :: trp_cons_rd_mid P k c t ck ++ ActGenericWrite rid opB :: trp_cons_rd_post P k c t ck ++ ActFenceProxyAsync rid false :: ActMbarArrive rid (tr_mempty tp k r) 1 false :: (if tr_clustered tp then [ActMbarArriveWarps rid (tr_mempty tp (1 - k) r)] else []) ++ tail))
      by (unfold p2, set_prog, tail2; rewrite Nat.eqb_refl; reflexivity).
    destruct (tr_ksched_round_rd_list k c r _ st2 ks2 p2 _ Hk Hc Hr Hnext2 Hks2 ltac:(congruence) ltac:(congruence) ltac:(congruence)
                Hkw_raw2 ltac:(rewrite B6, A7, Hunf; intros ? ? []) (trp_Hcons_rd_pre tp P Hpok k c t ck Hk Hc Ht Hck) Hp2_r)
      as (tr3 & st3 & p3 & Hk3 & Hi3 & Hks3 & Hp3 & C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & Cwq3).
    (* 4. ActGenericWrite rid opA *)
    set (awA := ActGenericWrite rid opA).
    set (tail4 := trp_cons_rd_mid P k c t ck ++ ActGenericWrite rid opB :: trp_cons_rd_post P k c t ck ++
                  ActFenceProxyAsync rid false :: ActMbarArrive rid (tr_mempty tp k r) 1 false ::
                  (if tr_clustered tp then [ActMbarArriveWarps rid (tr_mempty tp (1 - k) r)] else []) ++ tail).
    assert (Hp3_r : p3 rid = awA :: tail4) by (rewrite Hp3; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
    assert (Hrd4 : tr_ready tp st3 p3 awA (set_prog p3 rid tail4)) by (eapply tr_ready_role; [exact Hp3_r | reflexivity]).
    destruct (tr_inv_step tp P Hwf Hpok st3 p3 awA _ Hi3 Hrd4) as [Hne4 Hnext4].
    destruct (non_trywait_step_some st3 awA I Hne4) as [st4 Hs4].
    specialize (Hnext4 st4 Hs4).
    assert (Hnm4 : tr_needs_met tp st3 ks2 awA = true).
    { assert (HslA3 : es_slots st3 opA = es_slots st opA)
        by (rewrite C6 by (intros x Hx Heq; exact (Hraw_ne_opA x Hx (eq_sym Heq))); rewrite B4, A4; reflexivity).
      assert (HwA : knows_writer st3 ks2 (kn_all ks2 rid) opA = true).
      { unfold knows_writer, role_env in *; rewrite C1, B1, A1, HslA3, K2e;
          destruct (sl_writer (es_slots st opA)) as [[q0 e0]|]; [|reflexivity];
          destruct (q0 =? es_n_roles st); [destruct (find _ _) as [[? [? ?]]|]; [|discriminate] |]; (eapply knows_mono; [exact (Hka2_mono _) | exact HkwA]). }
      assert (HrA : knows_readers st3 (kn_all ks2 rid) opA = true)
        by (unfold knows_readers; rewrite HslA3; eapply (knows_readers_mono st); [exact Hka2_mono | exact HkrA]).
      unfold tr_needs_met, cluster_needs_met, needs_met, awA; destruct (tr_clustered tp); rewrite HwA, HrA; reflexivity. }
    assert (Htc4 : tr_teach tp st3 st4 ks2 awA = ks2) by (unfold tr_teach, awA; destruct (tr_clustered tp); reflexivity).
    assert (Hks4 : ks_ok st4 ks2) by (pose proof (tr_ks_ok_step tp st3 awA st4 ks2 Hs4 Hks3) as H; rewrite Htc4 in H; exact H).
    assert (Hst4_step :
      es_n_roles st4 = es_n_roles st3 /\ es_n_slots st4 = es_n_slots st3 /\
      es_role_threads st4 = es_role_threads st3 /\ es_mbars st4 = es_mbars st3 /\
      es_unfenced st4 = es_unfenced st3 /\
      es_slots st4 opA = mk_slot_record (Some (rid, S (own_epoch st3 rid))) [] VisGeneric OwnerNone /\
      (forall s0, s0 <> opA -> es_slots st4 s0 = es_slots st3 s0) /\
      own_epoch st4 rid = S (own_epoch st3 rid) /\
      (forall q0, q0 <> rid -> own_epoch st4 q0 = own_epoch st3 q0) /\
      wgmma_q_eq st4 st3).
    { unfold epoch_step in Hs4; destruct (act_wf st3 awA); [|discriminate]; unfold awA in Hs4; cbn [epoch_step_core] in Hs4;
        destruct (slot_writable_by _ _); [|discriminate]; injection Hs4 as <-;
        cbn [es_n_roles es_n_slots es_role_threads es_mbars es_unfenced es_slots upd_slot upd_role];
        split_and; try reflexivity.
      - rewrite Nat.eqb_refl; unfold vc_inc, own_epoch; rewrite Nat.eqb_refl; reflexivity.
      - intros s0 Hs0; rewrite (proj2 (Nat.eqb_neq _ _) Hs0); reflexivity.
      - unfold own_epoch; cbn [es_roles upd_slot]; rewrite upd_role_same; cbn [rs_vc set_role_vc]; unfold vc_inc; rewrite Nat.eqb_refl; reflexivity.
      - intros q0 Hq0; unfold own_epoch; cbn [es_roles upd_slot]; rewrite upd_role_other by exact Hq0; reflexivity.
      - intro q0; cbn [es_roles upd_slot]; destruct (Nat.eqb_spec q0 rid) as [->|Hq0];
          [rewrite upd_role_same; split; reflexivity | rewrite upd_role_other by exact Hq0; split; reflexivity]. }
    destruct Hst4_step as (D1 & D2 & D3 & D4 & D5 & DslA & Dslo & Down_r & Down_o & Dwq4).
    (* 5. rd_mid *)
    set (p4 := set_prog p3 rid tail4).
    assert (Hp4_r : p4 rid = trp_cons_rd_mid P k c t ck ++ (ActGenericWrite rid opB :: trp_cons_rd_post P k c t ck ++ ActFenceProxyAsync rid false :: ActMbarArrive rid (tr_mempty tp k r) 1 false :: (if tr_clustered tp then [ActMbarArriveWarps rid (tr_mempty tp (1 - k) r)] else []) ++ tail))
      by (unfold p4, set_prog, tail4; rewrite Nat.eqb_refl; reflexivity).
    assert (Hkw_raw4 : forall x, In x (tr_raw_stage_slots tp r) -> knows_writer st4 ks2 (kn_all ks2 rid) (tr_slot tp k x) = true)
      by (intros x Hx; unfold knows_writer, role_env in *; rewrite D1, C1, (Dslo _ (Hraw_ne_opA x Hx)), (proj1 (C5 _)); exact (Hkw_raw2 x Hx)).
    destruct (tr_ksched_round_rd_list k c r _ st4 ks2 p4 _ Hk Hc Hr Hnext4 Hks4 ltac:(congruence) ltac:(congruence) ltac:(congruence)
                Hkw_raw4 ltac:(rewrite D5; exact C8) (trp_Hcons_rd_mid tp P Hpok k c t ck Hk Hc Ht Hck) Hp4_r)
      as (tr5 & st5 & p5 & Hk5 & Hi5 & Hks5 & Hp5 & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & Ewq5).
    (* 6. ActGenericWrite rid opB *)
    set (awB := ActGenericWrite rid opB).
    set (tail6 := trp_cons_rd_post P k c t ck ++ ActFenceProxyAsync rid false :: ActMbarArrive rid (tr_mempty tp k r) 1 false ::
                  (if tr_clustered tp then [ActMbarArriveWarps rid (tr_mempty tp (1 - k) r)] else []) ++ tail).
    assert (Hp5_r : p5 rid = awB :: tail6) by (rewrite Hp5; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
    assert (Hrd6 : tr_ready tp st5 p5 awB (set_prog p5 rid tail6)) by (eapply tr_ready_role; [exact Hp5_r | reflexivity]).
    destruct (tr_inv_step tp P Hwf Hpok st5 p5 awB _ Hi5 Hrd6) as [Hne6 Hnext6].
    destruct (non_trywait_step_some st5 awB I Hne6) as [st6 Hs6].
    specialize (Hnext6 st6 Hs6).
    assert (Hnm6 : tr_needs_met tp st5 ks2 awB = true).
    { assert (HslB5 : es_slots st5 opB = es_slots st opB)
        by (rewrite E6 by (intros x Hx Heq; exact (Hraw_ne_opB x Hx (eq_sym Heq))); rewrite Dslo by (intro Heq; exact (HopA_ne_B (eq_sym Heq)));
            rewrite C6 by (intros x Hx Heq; exact (Hraw_ne_opB x Hx (eq_sym Heq))); rewrite B4, A4; reflexivity).
      assert (HwB : knows_writer st5 ks2 (kn_all ks2 rid) opB = true).
      { unfold knows_writer, role_env in *; rewrite E1, D1, C1, B1, A1, HslB5, K2e;
          destruct (sl_writer (es_slots st opB)) as [[q0 e0]|]; [|reflexivity];
          destruct (q0 =? es_n_roles st); [destruct (find _ _) as [[? [? ?]]|]; [|discriminate] |]; (eapply knows_mono; [exact (Hka2_mono _) | exact HkwB]). }
      assert (HrB : knows_readers st5 (kn_all ks2 rid) opB = true)
        by (unfold knows_readers; rewrite HslB5; eapply (knows_readers_mono st); [exact Hka2_mono | exact HkrB]).
      unfold tr_needs_met, cluster_needs_met, needs_met, awB; destruct (tr_clustered tp); rewrite HwB, HrB; reflexivity. }
    assert (Htc6 : tr_teach tp st5 st6 ks2 awB = ks2) by (unfold tr_teach, awB; destruct (tr_clustered tp); reflexivity).
    assert (Hks6 : ks_ok st6 ks2) by (pose proof (tr_ks_ok_step tp st5 awB st6 ks2 Hs6 Hks5) as H; rewrite Htc6 in H; exact H).
    assert (Hst6_step :
      es_n_roles st6 = es_n_roles st5 /\ es_n_slots st6 = es_n_slots st5 /\
      es_role_threads st6 = es_role_threads st5 /\ es_mbars st6 = es_mbars st5 /\
      es_unfenced st6 = es_unfenced st5 /\
      es_slots st6 opB = mk_slot_record (Some (rid, S (own_epoch st5 rid))) [] VisGeneric OwnerNone /\
      (forall s0, s0 <> opB -> es_slots st6 s0 = es_slots st5 s0) /\
      own_epoch st6 rid = S (own_epoch st5 rid) /\
      (forall q0, q0 <> rid -> own_epoch st6 q0 = own_epoch st5 q0) /\
      wgmma_q_eq st6 st5).
    { unfold epoch_step in Hs6; destruct (act_wf st5 awB); [|discriminate]; unfold awB in Hs6; cbn [epoch_step_core] in Hs6;
        destruct (slot_writable_by _ _); [|discriminate]; injection Hs6 as <-;
        cbn [es_n_roles es_n_slots es_role_threads es_mbars es_unfenced es_slots upd_slot upd_role];
        split_and; try reflexivity.
      - rewrite Nat.eqb_refl; unfold vc_inc, own_epoch; rewrite Nat.eqb_refl; reflexivity.
      - intros s0 Hs0; rewrite (proj2 (Nat.eqb_neq _ _) Hs0); reflexivity.
      - unfold own_epoch; cbn [es_roles upd_slot]; rewrite upd_role_same; cbn [rs_vc set_role_vc]; unfold vc_inc; rewrite Nat.eqb_refl; reflexivity.
      - intros q0 Hq0; unfold own_epoch; cbn [es_roles upd_slot]; rewrite upd_role_other by exact Hq0; reflexivity.
      - intro q0; cbn [es_roles upd_slot]; destruct (Nat.eqb_spec q0 rid) as [->|Hq0];
          [rewrite upd_role_same; split; reflexivity | rewrite upd_role_other by exact Hq0; split; reflexivity]. }
    destruct Hst6_step as (F1 & F2 & F3 & F4 & F5 & FslB & Fslo & Fown_r & Fown_o & Fwq6).
    (* 7. rd_post *)
    set (p6 := set_prog p5 rid tail6).
    assert (Hp6_r : p6 rid = trp_cons_rd_post P k c t ck ++ (ActFenceProxyAsync rid false :: ActMbarArrive rid (tr_mempty tp k r) 1 false :: (if tr_clustered tp then [ActMbarArriveWarps rid (tr_mempty tp (1 - k) r)] else []) ++ tail))
      by (unfold p6, set_prog, tail6; rewrite Nat.eqb_refl; reflexivity).
    assert (Hkw_raw6 : forall x, In x (tr_raw_stage_slots tp r) -> knows_writer st6 ks2 (kn_all ks2 rid) (tr_slot tp k x) = true)
      by (intros x Hx; unfold knows_writer, role_env in *; rewrite F1, E1, D1, C1, (Fslo _ (Hraw_ne_opB x Hx)), (proj1 (E5 _)), (Dslo _ (Hraw_ne_opA x Hx)), (proj1 (C5 _)); exact (Hkw_raw2 x Hx)).
    destruct (tr_ksched_round_rd_list k c r _ st6 ks2 p6 _ Hk Hc Hr Hnext6 Hks6 ltac:(congruence) ltac:(congruence) ltac:(congruence)
                Hkw_raw6 ltac:(rewrite F5; exact E8) (trp_Hcons_rd_post tp P Hpok k c t ck Hk Hc Ht Hck) Hp6_r)
      as (tr7 & st7 & p7 & Hk7 & Hi7 & Hks7 & Hp7 & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & Gwq7).
    (* 8. ActFenceProxyAsync rid false *)
    set (afp := ActFenceProxyAsync rid false).
    set (tail8 := ActMbarArrive rid (tr_mempty tp k r) 1 false :: (if tr_clustered tp then [ActMbarArriveWarps rid (tr_mempty tp (1 - k) r)] else []) ++ tail).
    assert (Hp7_r : p7 rid = afp :: tail8) by (rewrite Hp7; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
    assert (Hrd8 : tr_ready tp st7 p7 afp (set_prog p7 rid tail8)) by (eapply tr_ready_role; [exact Hp7_r | reflexivity]).
    destruct (tr_inv_step tp P Hwf Hpok st7 p7 afp _ Hi7 Hrd8) as [Hne8 Hnext8].
    destruct (non_trywait_step_some st7 afp I Hne8) as [st8 Hs8].
    set (ks8 := tr_teach tp st7 st8 ks2 afp).
    assert (Hks8 : ks_ok st8 ks8) by (exact (tr_ks_ok_step tp st7 afp st8 ks2 Hs8 Hks7)).
    specialize (Hnext8 st8 Hs8).
    assert (HopA7 : es_slots st7 opA = mk_slot_record (Some (rid, S (own_epoch st3 rid))) [] VisGeneric OwnerNone)
      by (rewrite G6 by (intros x Hx Heq; exact (Hraw_ne_opA x Hx (eq_sym Heq))); rewrite Fslo by exact HopA_ne_B;
          rewrite E6 by (intros x Hx Heq; exact (Hraw_ne_opA x Hx (eq_sym Heq))); exact DslA).
    assert (HopB7 : es_slots st7 opB = mk_slot_record (Some (rid, S (own_epoch st5 rid))) [] VisGeneric OwnerNone)
      by (rewrite G6 by (intros x Hx Heq; exact (Hraw_ne_opB x Hx (eq_sym Heq))); exact FslB).
    assert (HweA_le : S (own_epoch st3 rid) <= own_epoch st7 rid)
      by (pose proof (G9 rid); pose proof (E9 rid); lia).
    assert (HweB_le : S (own_epoch st5 rid) <= own_epoch st7 rid)
      by (pose proof (G9 rid); lia).
    assert (HopA_lt : opA < NC * S_) by (unfold opA, tr_slot; pose proof (tr_op_slot_lt_S tp P c s false Hc Hs); fold S_; nia).
    assert (HopB_lt : opB < NC * S_) by (unfold opB, tr_slot; pose proof (tr_op_slot_lt_S tp P c s true Hc Hs); fold S_; nia).
    assert (Hst8_step :
      es_n_roles st8 = es_n_roles st7 /\ es_n_slots st8 = es_n_slots st7 /\
      es_role_threads st8 = es_role_threads st7 /\ es_mbars st8 = es_mbars st7 /\
      es_roles st8 = es_roles st7 /\ es_unfenced st8 = [] /\
      es_slots st8 opA = mk_slot_record (Some (rid, S (own_epoch st3 rid))) [] VisBoth OwnerNone /\
      es_slots st8 opB = mk_slot_record (Some (rid, S (own_epoch st5 rid))) [] VisBoth OwnerNone /\
      (forall s0, s0 <> opA -> s0 <> opB -> es_slots st8 s0 = es_slots st7 s0)).
    { unfold epoch_step in Hs8; destruct (act_wf st7 afp); [|discriminate]; unfold afp in Hs8; cbn [epoch_step_core] in Hs8;
        injection Hs8 as Hs8_eq.
      set (vc7 := rs_vc (es_roles st7 rid)).
      assert (Hfl_meta : forall sl_l s_init,
        let sf := fold_left (fun acc s0 => let sl := es_slots acc s0 in
          match sl_proxy sl, sl_writer sl with
          | VisGeneric, Some (wr, we) => if (wr =? rid) && vc_happens_after vc7 wr we then upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl)) else acc
          | _, _ => acc end) sl_l s_init in
        es_n_roles sf = es_n_roles s_init /\ es_n_slots sf = es_n_slots s_init /\
        es_role_threads sf = es_role_threads s_init /\ es_mbars sf = es_mbars s_init /\
        es_roles sf = es_roles s_init /\ es_unfenced sf = es_unfenced s_init).
      { induction sl_l as [|y ys IHl]; intro s_init; cbn [fold_left]; [repeat split|].
        destruct (sl_proxy (es_slots s_init y)); try apply IHl;
          destruct (sl_writer (es_slots s_init y)) as [[wr we]|]; try apply IHl;
          destruct ((wr =? rid) && vc_happens_after vc7 wr we); exact (IHl _). }
      assert (Hfl_slot : forall sl_l s_init s0, NoDup sl_l ->
        es_slots (fold_left (fun acc y => let sl := es_slots acc y in
          match sl_proxy sl, sl_writer sl with
          | VisGeneric, Some (wr, we) => if (wr =? rid) && vc_happens_after vc7 wr we then upd_slot acc y (mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl)) else acc
          | _, _ => acc end) sl_l s_init) s0 =
        if nat_in_list s0 sl_l then
          match sl_proxy (es_slots s_init s0), sl_writer (es_slots s_init s0) with
          | VisGeneric, Some (wr, we) => if (wr =? rid) && vc_happens_after vc7 wr we then mk_slot_record (sl_writer (es_slots s_init s0)) (sl_readers (es_slots s_init s0)) VisBoth (sl_owner (es_slots s_init s0)) else es_slots s_init s0
          | _, _ => es_slots s_init s0 end
        else es_slots s_init s0).
      { induction sl_l as [|y ys IHl]; intros s_init s0 Hnd; cbn [fold_left nat_in_list existsb]; [reflexivity|].
        inversion Hnd as [|? ? Hni Hntl]; subst; rewrite IHl by exact Hntl.
        destruct (Nat.eqb_spec s0 y) as [->|Hne]; cbn [orb];
          [rewrite (proj2 (nat_in_list_false_iff _ _) Hni); destruct (sl_proxy (es_slots s_init y)); try reflexivity;
           destruct (sl_writer (es_slots s_init y)) as [[wr we]|]; try reflexivity;
           destruct ((wr =? rid) && vc_happens_after vc7 wr we); [cbn [es_slots upd_slot]; rewrite Nat.eqb_refl; reflexivity | reflexivity]
          |fold (nat_in_list s0 ys); destruct (sl_proxy (es_slots s_init y)); try reflexivity;
           destruct (sl_writer (es_slots s_init y)) as [[wr we]|]; try reflexivity;
           destruct ((wr =? rid) && vc_happens_after vc7 wr we); try reflexivity;
           destruct (nat_in_list s0 ys); cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq s0 y) Hne); reflexivity]. }
      destruct (Hfl_meta (seq 0 (es_n_slots st7)) st7) as (Z1 & Z2 & Z3 & Z4 & Z5 & _).
      rewrite <- Hs8_eq; cbn [es_n_roles es_n_slots es_role_threads es_mbars es_roles es_unfenced es_slots set_unfenced].
      split_and; try exact Z1; try exact Z2; try exact Z3; try exact Z4; try exact Z5.
      - unfold unfenced_clear; revert G8; generalize (es_unfenced st7); intro ul; induction ul as [|[q0 s0] tl IHf]; intro Hg; [reflexivity|];
          cbn [filter fst]; destruct (Hg q0 s0 (or_introl eq_refl)) as [-> _]; rewrite Nat.eqb_refl; cbn [negb];
          apply IHf; intros q1 s1 Hin; exact (Hg q1 s1 (or_intror Hin)).
      - etransitivity; [exact (Hfl_slot (seq 0 (es_n_slots st7)) st7 opA (seq_NoDup _ _))|];
          rewrite (proj2 (nat_in_list_true_iff opA (seq 0 (es_n_slots st7))) ltac:(apply in_seq; rewrite G2, F2, E2, D2, C2, B2, A2, Hns; lia));
          rewrite HopA7; cbn [sl_proxy sl_writer sl_readers sl_owner];
          rewrite Nat.eqb_refl; replace (vc_happens_after vc7 rid (S (own_epoch st3 rid))) with true by (symmetry; unfold vc_happens_after, vc7; apply Nat.leb_le; exact HweA_le); reflexivity.
      - etransitivity; [exact (Hfl_slot (seq 0 (es_n_slots st7)) st7 opB (seq_NoDup _ _))|];
          rewrite (proj2 (nat_in_list_true_iff opB (seq 0 (es_n_slots st7))) ltac:(apply in_seq; rewrite G2, F2, E2, D2, C2, B2, A2, Hns; lia));
          rewrite HopB7; cbn [sl_proxy sl_writer sl_readers sl_owner];
          rewrite Nat.eqb_refl; replace (vc_happens_after vc7 rid (S (own_epoch st5 rid))) with true by (symmetry; unfold vc_happens_after, vc7; apply Nat.leb_le; exact HweB_le); reflexivity.
      - intros s0 HnA HnB; etransitivity; [exact (Hfl_slot (seq 0 (es_n_slots st7)) st7 s0 (seq_NoDup _ _))|];
          destruct (nat_in_list s0 (seq 0 (es_n_slots st7))); [|reflexivity].
        destruct (sl_proxy (es_slots st7 s0)) eqn:Epx; try reflexivity.
        destruct (sl_writer (es_slots st7 s0)) as [[wr we]|] eqn:Ewr; [|reflexivity].
        assert (Horig : sl_proxy (es_slots st s0) = VisGeneric /\ sl_writer (es_slots st s0) = Some (wr, we)).
        { destruct (G5 s0) as [Gw Gp]; destruct (E5 s0) as [Ew Ep]; destruct (C5 s0) as [Cw Cp];
            rewrite (Fslo s0 HnB) in Gw, Gp; rewrite (Dslo s0 HnA) in Ew, Ep; rewrite B4, A4 in Cw, Cp; split; congruence. }
        pose proof (Hpx_other s0 HnA HnB (proj1 Horig)) as Hne_wr; rewrite (proj2 Horig) in Hne_wr;
          rewrite (proj2 (Nat.eqb_neq wr rid) Hne_wr); reflexivity. }
    destruct Hst8_step as (H8nr & H8ns & H8th & H8mb & H8ro & H8uf & H8slA & H8slB & H8slo).
    assert (Hks8_eq :
      kn_all ks8 = kn_all ks2 /\ kn_lead ks8 = kn_lead ks2 /\ kn_done ks8 = kn_done ks /\
      kn_now ks8 = kn_now ks /\ kn_env ks8 = kn_env ks /\ kn_init ks8 = kn_init ks /\
      kn_fence ks8 rid = S (kn_fence ks rid) /\
      (forall q0, q0 <> rid -> kn_fence ks8 q0 = kn_fence ks q0) /\
      kn_px ks8 opA = Some (rid, S (kn_fence ks rid)) /\
      kn_px ks8 opB = Some (rid, S (kn_fence ks rid)) /\
      (forall s0, s0 <> opA -> s0 <> opB -> kn_px ks8 s0 = kn_px ks s0) /\
      (forall s0, (forall x, In x (tr_raw_stage_slots tp r) -> s0 <> tr_slot tp k x) -> kn_rf ks8 s0 = kn_rf ks s0) /\
      (forall x f0 n0, In x (tr_raw_stage_slots tp r) ->
        In (f0, n0) (kn_rf ks8 (tr_slot tp k x)) ->
        In (f0, n0) (kn_rf ks (tr_slot tp k x)) \/ (f0 = FFence rid /\ n0 <= S (kn_fence ks rid)))).
    { assert (Hin_learn : forall f1 m1 l f2 n2, In (f2, n2) (learn f1 m1 l) -> In (f2, n2) l \/ (f2 = f1 /\ n2 <= m1)).
      { intros f1 m1 l; induction l as [|[g1 x1] tl IHl]; intros f2 n2 Hin; cbn [learn] in Hin;
          [destruct Hin as [Heq | []]; injection Heq as <- <-; right; split; [reflexivity | lia]|].
        destruct (fact_eqb g1 f1) eqn:Eg;
          [destruct Hin as [Heq | Hin]; [injection Heq as <- <-; apply fact_eqb_eq in Eg; subst g1; destruct (Nat.le_ge_cases x1 m1); [right; split; [reflexivity | lia] | left; left; f_equal; lia] | left; right; exact Hin]
          |destruct Hin as [Heq | Hin]; [left; left; exact Heq | destruct (IHl f2 n2 Hin) as [H | H]; [left; right; exact H | right; exact H]]]. }
      unfold ks8, afp, tr_teach; destruct (tr_clustered tp);
        cbn [cluster_teach_mc cluster_teach teach set_fence fence_reads kn_all kn_lead kn_done kn_now kn_env kn_init kn_fence kn_px kn_rf];
        rewrite K2d, K2n, K2e, K2i, K2f, K2px, K2rf; unfold upd; split_and; try reflexivity;
        try (rewrite Nat.eqb_refl; reflexivity);
        try (intros q0 Hq0; rewrite (proj2 (Nat.eqb_neq _ _) Hq0); reflexivity);
        try (rewrite HopA7, H8slA; reflexivity);
        try (rewrite HopB7, H8slB; reflexivity);
        try (intros s0 HnA HnB; rewrite (H8slo s0 HnA HnB); destruct (sl_proxy (es_slots st7 s0)); reflexivity);
        try (intros s0 Hns0; replace (existsb (fun e => (fst e =? rid) && (snd e =? s0)) (es_unfenced st7)) with false; [reflexivity|];
             symmetry; destruct (existsb _ _) eqn:Eex; [|reflexivity]; apply existsb_exists in Eex as ([q0 s1] & Hin & Hb);
             cbn [fst snd] in Hb; apply andb_prop in Hb as [_ Hs1]; apply Nat.eqb_eq in Hs1; subst s1;
             destruct (G8 q0 s0 Hin) as [_ (x & Hx & Heq)]; exfalso; exact (Hns0 x Hx Heq));
        (intros x f0 n0 Hx Hin; destruct (existsb _ _); [exact (Hin_learn _ _ _ _ _ Hin) | left; exact Hin]). }
    destruct Hks8_eq as (K8a & K8l & K8d & K8n & K8e & K8i & K8fr & K8fo & K8pxA & K8pxB & K8pxo & K8rfo & K8rfr).
    (* 9. ActMbarArrive rid (tr_mempty tp k r) 1 false *)
    set (p8 := set_prog p7 rid tail8).
    set (tail9 := (if tr_clustered tp then [ActMbarArriveWarps rid (tr_mempty tp (1 - k) r)] else []) ++ tail).
    assert (Hp8_r : p8 rid = ActMbarArrive rid (tr_mempty tp k r) 1 false :: tail9)
      by (unfold p8, set_prog, tail8, tail9; rewrite Nat.eqb_refl; reflexivity).
    assert (Hkm8 : forall k0 r0, k0 < NC -> r0 < SR -> knows_mbar ks8 (kn_all ks8 rid) (tr_mempty tp k0 r0) = true)
      by (intros k0 r0 Hk0 Hr0; eapply knows_mbar_mono; [rewrite K8i; reflexivity | rewrite K8a; exact Hka2_mono | exact (proj2 (Hkm k0 r0 Hk0 Hr0))]).
    assert (Henvb8 : forall e v, In (e, v) (kn_env ks8) -> e <= own_epoch st8 env_r).
    { intros e v Hin; rewrite K8e in Hin; pose proof (Henvb e v Hin).
      assert (Henv_ne : env_r <> rid) by (unfold env_r, rid, tr_role, tr_n_roles_cta; lia).
      unfold own_epoch in *; rewrite H8ro, (G10 env_r Henv_ne), (Fown_o env_r Henv_ne), (E10 env_r Henv_ne), (Down_o env_r Henv_ne), (C10 env_r Henv_ne), (Bown_o env_r Henv_ne), A8; exact H. }
    assert (Embe8 : es_mbars st8 (tr_mempty tp k r) = Some mbe)
      by (rewrite H8mb, G4, F4, E4, D4, C4, B5, A5; exact Embe).
    destruct (tr_know_mempty_arrive rid (tr_mempty tp k r) 128 false q st8 ks8 p8 tail9 mbe
                (fun _ => eq_refl) (fun H => match eq_sym H with end) Hnext8 Hks8 ltac:(congruence) ltac:(congruence)
                (Hkm8 k r Hk Hr) ltac:(rewrite K8a; exact Hka2_me) Embe8 Eia Ephe Etx Eis Ecp Eps Ele Henvb8 Hp8_r)
      as (st9 & ks9 & Hk9 & Hi9 & Hks9 & I1 & I2 & I3 & I4 & I5 & Iwq9 & Iown & Iowno & Imbo & K9a & K9l & K9i & K9rf & K9f & K9px & K9mo & Ienvb & Ienvf & Iopen & Iclose).
    assert (Hrg8_acc : own_epoch st7 rid <= count_of (role_gives st8 ks8 rid) (FAcc rid))
      by (unfold own_epoch; rewrite <- H8ro; apply count_of_role_gives_acc).
    assert (Hrg8_fn : S (kn_fence ks rid) <= count_of (role_gives st8 ks8 rid) (FFence rid))
      by (rewrite <- K8fr; apply count_of_role_gives_fence).
    assert (Hrg8_mf : S q <= count_of (role_gives st8 ks8 rid) (FPhase (tr_mfull tp k r))).
    { eapply Nat.le_trans; [|apply count_of_role_gives_ge_lead]; destruct Hks8 as (_ & _ & _ & _ & Hal8 & _);
        eapply Nat.le_trans; [|apply Hal8]; rewrite K8a; exact Hka2_mf. }
    (* 10. Optional ActMbarArriveWarps rid (tr_mempty tp (1 - k) r) when clustered *)
    set (p9 := set_prog p8 rid tail9).
    assert (Hstep10 : exists tr10 st10 ks10 p10,
      tr_ksched tp st9 ks9 p9 tr10 st10 ks10 p10 /\
      tr_inv tp P st10 p10 /\ ks_ok st10 ks10 /\
      (forall q0, p10 q0 = set_prog p9 rid tail q0) /\
      es_n_roles st10 = es_n_roles st9 /\ es_n_slots st10 = es_n_slots st9 /\
      es_role_threads st10 = es_role_threads st9 /\ es_slots st10 = es_slots st9 /\
      es_unfenced st10 = es_unfenced st9 /\ wgmma_q_eq st10 st9 /\
      (forall q0, own_epoch st9 q0 <= own_epoch st10 q0) /\
      (forall q0, q0 <> rid -> q0 <> env_r -> own_epoch st10 q0 = own_epoch st9 q0) /\
      (forall m, (tr_clustered tp = true -> m <> tr_mempty tp (1 - k) r) -> es_mbars st10 m = es_mbars st9 m /\ kn_now ks10 m = kn_now ks9 m /\ kn_done ks10 m = kn_done ks9 m) /\
      kn_all ks10 = kn_all ks9 /\ kn_lead ks10 = kn_lead ks9 /\ kn_init ks10 = kn_init ks9 /\
      kn_rf ks10 = kn_rf ks9 /\ kn_fence ks10 = kn_fence ks9 /\ kn_px ks10 = kn_px ks9 /\
      (forall e v, In (e, v) (kn_env ks10) -> e <= own_epoch st10 env_r) /\
      (forall e v, find (fun z => fst z =? e) (kn_env ks9) = Some (e, v) -> find (fun z => fst z =? e) (kn_env ks10) = Some (e, v)) /\
      (tr_clustered tp = true -> forall mbe_old, es_mbars st (tr_mempty tp (1 - k) r) = Some mbe_old ->
        (mb_arrived mbe_old + 4 < tr_empty_arrivals tp ->
          (exists mbe', es_mbars st10 (tr_mempty tp (1 - k) r) = Some mbe' /\
            mb_init_arrivals mbe' = tr_empty_arrivals tp /\ mb_phase mbe' = q /\
            mb_arrived mbe' = mb_arrived mbe_old + 4 /\ mb_pending_tx mbe' = 0 /\
            mb_issued_tmas mbe' = 0 /\ mb_completed_tmas mbe' = 0 /\ mb_phase_slots mbe' = []) /\
          kn_done ks10 (tr_mempty tp (1 - k) r) = kn_done ks (tr_mempty tp (1 - k) r) /\
          (forall f, count_of (kn_now ks (tr_mempty tp (1 - k) r)) f <= count_of (kn_now ks10 (tr_mempty tp (1 - k) r)) f) /\
          own_epoch st7 rid <= count_of (kn_now ks10 (tr_mempty tp (1 - k) r)) (FAcc rid) /\
          S (kn_fence ks rid) <= count_of (kn_now ks10 (tr_mempty tp (1 - k) r)) (FFence rid) /\
          S q <= count_of (kn_now ks10 (tr_mempty tp (1 - k) r)) (FPhase (tr_mfull tp k r))) /\
        (mb_arrived mbe_old + 4 = tr_empty_arrivals tp ->
          (exists mbe', es_mbars st10 (tr_mempty tp (1 - k) r) = Some mbe' /\
            mb_init_arrivals mbe' = tr_empty_arrivals tp /\ mb_phase mbe' = S q /\
            mb_arrived mbe' = 0 /\ mb_pending_tx mbe' = 0 /\
            mb_issued_tmas mbe' = 0 /\ mb_completed_tmas mbe' = 0 /\ mb_phase_slots mbe' = []) /\
          kn_now ks10 (tr_mempty tp (1 - k) r) = [] /\
          (forall f, count_of (kn_now ks (tr_mempty tp (1 - k) r)) f <= count_of (kn_done ks10 (tr_mempty tp (1 - k) r)) f) /\
          S q <= count_of (kn_done ks10 (tr_mempty tp (1 - k) r)) (FPhase (tr_mempty tp (1 - k) r)) /\
          own_epoch st7 rid <= count_of (kn_done ks10 (tr_mempty tp (1 - k) r)) (FAcc rid) /\
          S (kn_fence ks rid) <= count_of (kn_done ks10 (tr_mempty tp (1 - k) r)) (FFence rid) /\
          S q <= count_of (kn_done ks10 (tr_mempty tp (1 - k) r)) (FPhase (tr_mfull tp k r))))).
    { destruct (tr_clustered tp) eqn:Hcl.
      - assert (Hk1' : 1 - k < NC) by (unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia).
        assert (Hme_ne : tr_mempty tp (1 - k) r <> tr_mempty tp k r)
          by (intro Heq; destruct (tr_mempty_inj tp P Hwf (1 - k) r k r Hr Hr Heq) as [Ek _]; unfold NC, tr_n_ctas in Hk; rewrite Hcl in Hk; lia).
        destruct (Hmbep eq_refl) as (mbe_p & Embep & P1 & P2 & P3 & P4 & P5 & P6 & P7).
        assert (Embep9 : es_mbars st9 (tr_mempty tp (1 - k) r) = Some mbe_p)
          by (rewrite Imbo, H8mb, G4, F4, E4, D4, C4, B5, A5 by exact Hme_ne; exact Embep).
        assert (Hp9_r : p9 rid = ActMbarArriveWarps rid (tr_mempty tp (1 - k) r) :: tail)
          by (unfold p9; unfold set_prog; rewrite Nat.eqb_refl; unfold tail9; rewrite ?Hcl; reflexivity).
        destruct (tr_know_mempty_arrive rid (tr_mempty tp (1 - k) r) 4 true q st9 ks9 p9 tail mbe_p
                    (fun H => match H with end) (fun _ => conj eq_refl Hcl) Hi9 Hks9 ltac:(congruence) ltac:(congruence)
                    ltac:(unfold knows_mbar; rewrite K9i, K9a; exact (Hkm8 (1 - k) r Hk1' Hr))
                    ltac:(rewrite K9a, K8a; exact (Hka2_mep eq_refl)) Embep9 P1 P2 P3 P4 P5 P6 P7 Ienvb Hp9_r)
          as (st10 & ks10 & Hk10 & Hi10 & Hks10 & J1 & J2 & J3 & J4 & J5 & Jwq10 & Jown & Jowno & Jmbo & K10a & K10l & K10i & K10rf & K10f & K10px & K10mo & Jenvb & Jenvf & Jopen & Jclose).
        assert (Hrg9_acc : own_epoch st7 rid <= count_of (role_gives st9 ks9 rid) (FAcc rid))
          by (eapply Nat.le_trans; [pose proof (Iown rid); unfold own_epoch in *; rewrite H8ro in H; exact H | apply count_of_role_gives_acc]).
        assert (Hrg9_fn : S (kn_fence ks rid) <= count_of (role_gives st9 ks9 rid) (FFence rid))
          by (rewrite <- K8fr, <- K9f; apply count_of_role_gives_fence).
        assert (Hrg9_mf : S q <= count_of (role_gives st9 ks9 rid) (FPhase (tr_mfull tp k r))).
        { eapply Nat.le_trans; [|apply count_of_role_gives_ge_lead]; destruct Hks9 as (_ & _ & _ & _ & Hal9 & _);
            eapply Nat.le_trans; [|apply Hal9]; rewrite K9a, K8a; exact Hka2_mf. }
        eexists; exists st10, ks10, (set_prog p9 rid tail); split_and; try eassumption; try reflexivity.
        + intros m Hm; rewrite (Jmbo m (Hm eq_refl)); destruct (K10mo m (Hm eq_refl)) as [-> ->]; repeat split.
        + intros _ mbe_o Ho; rewrite Embep in Ho; injection Ho as <-;
            destruct (K9mo (tr_mempty tp (1 - k) r) Hme_ne) as [Kn9 Kd9]; rewrite K8n in Kn9; rewrite K8d in Kd9; split.
          * intro Hlt; destruct (Jopen Hlt) as (Hm & Hn & Hd); split_and; try exact Hm; try congruence;
              rewrite Hn, Kn9; [intro f; apply count_of_join_ge_r | eapply Nat.le_trans; [exact Hrg9_acc | apply count_of_join_ge_l] | eapply Nat.le_trans; [exact Hrg9_fn | apply count_of_join_ge_l] | eapply Nat.le_trans; [exact Hrg9_mf | apply count_of_join_ge_l]].
          * intro Heq; destruct (Jclose Heq) as (Hm & Hn & Hd); split_and; try exact Hm; try exact Hn;
              rewrite Hd, Kn9;
              [intro f; eapply Nat.le_trans; [apply count_of_join_ge_r | apply count_of_learn_ge]
              |rewrite count_of_learn_same; lia
              |eapply Nat.le_trans; [exact Hrg9_acc | eapply Nat.le_trans; [apply count_of_join_ge_l | apply count_of_learn_ge]]
              |eapply Nat.le_trans; [exact Hrg9_fn | eapply Nat.le_trans; [apply count_of_join_ge_l | apply count_of_learn_ge]]
              |eapply Nat.le_trans; [exact Hrg9_mf | eapply Nat.le_trans; [apply count_of_join_ge_l | apply count_of_learn_ge]]].
      - exists [], st9, ks9, p9; split_and; try assumption; try exact (TrKsNil _ _ _ _); try (intros; reflexivity); try (intros; lia); try (intros; discriminate); try exact (wgmma_q_eq_refl st9);
          try (intros m _; repeat split; reflexivity); try (intros ? ? H; exact H).
        intro q0; unfold p9; unfold set_prog; destruct (Nat.eqb_spec q0 rid) as [->|]; [unfold tail9; rewrite ?Hcl|]; reflexivity. }
    destruct Hstep10 as (tr10 & st10 & ks10 & p10 & Hk10 & Hi10 & Hks10 & Hp10 & J1 & J2 & J3 & J4 & J5 & Jwq10 & Jown & Jowno & Jmo & K10a & K10l & K10i & K10rf & K10f & K10px & Jenvb & Jenvf & Jpeer).
    exists (tr1 ++ [(atw, tr_act_phase tp st1 atw)] ++ tr3 ++ [(awA, tr_act_phase tp st3 awA)] ++
            tr5 ++ [(awB, tr_act_phase tp st5 awB)] ++ tr7 ++ [(afp, tr_act_phase tp st7 afp)] ++
            [(ActMbarArrive rid (tr_mempty tp k r) 1 false, tr_act_phase tp st8 (ActMbarArrive rid (tr_mempty tp k r) 1 false))] ++ tr10),
           st10, ks10, p10, (own_epoch st7 rid), (S (kn_fence ks rid)).
    split_and; try assumption; try congruence;
      try exact (wgmma_q_eq_trans st st9 st10 Jwq10 (wgmma_q_eq_trans st st8 st9 Iwq9 (wgmma_q_eq_trans st st7 st8 ltac:(intro q0; rewrite H8ro; split; reflexivity) (wgmma_q_eq_trans st st6 st7 Gwq7 (wgmma_q_eq_trans st st5 st6 Fwq6 (wgmma_q_eq_trans st st4 st5 Ewq5 (wgmma_q_eq_trans st st3 st4 Dwq4 (wgmma_q_eq_trans st st2 st3 Cwq3 (wgmma_q_eq_trans st st1 st2 Bwq2 Awq1))))))))).
    - eapply tr_ksched_trans; [exact Hk1|]; eapply tr_ksched_trans; [apply tr_ksched_one; [exact Hrd2 | exact Hs2 | exact Hnm2]|];
        eapply tr_ksched_trans; [exact Hk3|]; eapply tr_ksched_trans; [eapply tr_ksched_one_eq; [exact Hrd4 | exact Hs4 | exact Hnm4 | exact Htc4]|];
        eapply tr_ksched_trans; [exact Hk5|]; eapply tr_ksched_trans; [eapply tr_ksched_one_eq; [exact Hrd6 | exact Hs6 | exact Hnm6 | exact Htc6]|];
        eapply tr_ksched_trans; [exact Hk7|]; eapply tr_ksched_trans; [apply tr_ksched_one; [exact Hrd8 | exact Hs8 | unfold tr_needs_met, afp; destruct (tr_clustered tp); reflexivity]|];
        eapply tr_ksched_trans; [exact Hk9 | exact Hk10].
    - intro q0; rewrite Hp10; unfold set_prog; destruct (Nat.eqb_spec q0 rid) as [->|Hne]; [reflexivity|];
        unfold p9, p8, set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hne), Hp7; unfold p6, set_prog; fold rid;
        rewrite !(proj2 (Nat.eqb_neq _ _) Hne), Hp5; unfold p4, set_prog; fold rid;
        rewrite !(proj2 (Nat.eqb_neq _ _) Hne), Hp3; unfold p2, set_prog; fold rid;
        rewrite !(proj2 (Nat.eqb_neq _ _) Hne), Hp1; unfold set_prog; fold rid; rewrite !(proj2 (Nat.eqb_neq _ _) Hne); reflexivity.
    - intro q0; pose proof (A8 q0); pose proof (epoch_step_own_epoch_mono st1 atw st2 q0 Hs2);
        pose proof (C9 q0); pose proof (E9 q0); pose proof (G9 q0); pose proof (Iown q0); pose proof (Jown q0);
        unfold own_epoch in *; rewrite H8ro in *;
        destruct (Nat.eqb_spec q0 rid) as [->|Hne]; [lia | rewrite (Fown_o q0 Hne), (Down_o q0 Hne) in *; lia].
    - intros q0 Hq1 Hq2; rewrite (Jowno q0 Hq1 Hq2), (Iowno q0 Hq1 Hq2); unfold own_epoch; rewrite H8ro;
        change (rs_vc (es_roles st7 q0) q0) with (own_epoch st7 q0);
        rewrite (G10 q0 Hq1), (Fown_o q0 Hq1), (E10 q0 Hq1), (Down_o q0 Hq1), (C10 q0 Hq1), (Bown_o q0 Hq1), A8; reflexivity.
    - pose proof (Iown rid); pose proof (Jown rid); unfold own_epoch in *; rewrite H8ro in *; lia.
    - lia.
    - intros q0 Hq0; rewrite K10f, K9f; exact (K8fo q0 Hq0).
    - exists (S (own_epoch st3 rid)); rewrite J4, I4, H8slA; split; [reflexivity | exact HweA_le].
    - rewrite J4, I4, H8slA; reflexivity.
    - rewrite J4, I4, H8slA; reflexivity.
    - exists (S (own_epoch st5 rid)); rewrite J4, I4, H8slB; split; [reflexivity | exact HweB_le].
    - rewrite J4, I4, H8slB; reflexivity.
    - rewrite J4, I4, H8slB; reflexivity.
    - intros s0 HnA HnB; rewrite K10px, K9px; exact (K8pxo s0 HnA HnB).
    - intros x Hx; rewrite J4, I4, (H8slo _ (Hraw_ne_opA x Hx) (Hraw_ne_opB x Hx)), K10rf, K9rf; split_and.
      + rewrite (proj1 (G5 _)), (Fslo _ (Hraw_ne_opB x Hx)), (proj1 (E5 _)), (Dslo _ (Hraw_ne_opA x Hx)), (proj1 (C5 _)), B4, A4; reflexivity.
      + rewrite (proj2 (G5 _)), (Fslo _ (Hraw_ne_opB x Hx)), (proj2 (E5 _)), (Dslo _ (Hraw_ne_opA x Hx)), (proj2 (C5 _)), B4, A4; reflexivity.
      + intros rr re Hin; destruct (G7 x rr re Hx Hin) as [Hin6 | Hnew]; [|right; exact Hnew].
        rewrite (Fslo _ (Hraw_ne_opB x Hx)) in Hin6; destruct (E7 x rr re Hx Hin6) as [Hin4 | [-> Hle4]];
          [|right; split; [reflexivity | pose proof (G9 rid); unfold rid in *; lia]].
        rewrite (Dslo _ (Hraw_ne_opA x Hx)) in Hin4; destruct (C7 x rr re Hx Hin4) as [Hin2 | [-> Hle2]];
          [|right; split; [reflexivity | pose proof (E9 rid); pose proof (G9 rid); unfold rid in *; lia]].
        rewrite B4, A4 in Hin2; left; exact Hin2.
      + intros f0 n0 Hin; exact (K8rfr x f0 n0 Hx Hin).
    - intros s0 HnA HnB Hns0; rewrite J4, I4, (H8slo s0 HnA HnB), (G6 s0 Hns0), (Fslo s0 HnB), (E6 s0 Hns0), (Dslo s0 HnA), (C6 s0 Hns0), B4, A4, K10rf, K9rf, (K8rfo s0 Hns0); split; reflexivity.
    - intros q0 Hq0; rewrite K10a, K9a, K8a, K10l, K9l, K8l; exact (K2o q0 Hq0).
    - intro f; rewrite K10a, K9a, K8a; exact (Hka2_mono f).
    - intro f; rewrite K10l, K9l, K8l; exact (Hkl2_mono f).
    - intros e v Hf; apply Jenvf, Ienvf; rewrite K8e; exact Hf.
    - intros m Hm1 Hm2; destruct (Jmo m Hm2) as (X1 & X2 & X3); rewrite X1, X2, X3, (Imbo m Hm1);
        destruct (K9mo m Hm1) as [-> ->]; rewrite H8mb, G4, F4, E4, D4, C4, B5, A5, K8n, K8d; repeat split.
    - intros mbe_o Ho; rewrite Embe in Ho; injection Ho as <-;
        assert (Hne_p : tr_clustered tp = true -> tr_mempty tp k r <> tr_mempty tp (1 - k) r)
          by (intros Hcl Heq; destruct (tr_mempty_inj tp P Hwf k r (1 - k) r Hr Hr Heq) as [Ek _]; unfold NC, tr_n_ctas in Hk; rewrite Hcl in Hk; lia);
        destruct (Jmo (tr_mempty tp k r) Hne_p) as (X1 & X2 & X3); rewrite X1, X2, X3; split.
      + intro Hlt; destruct (Iopen Hlt) as (Hm & Hn & Hd); split_and; try exact Hm; try congruence;
          rewrite Hn, K8n; [intro f; apply count_of_join_ge_r | eapply Nat.le_trans; [exact Hrg8_acc | apply count_of_join_ge_l] | eapply Nat.le_trans; [exact Hrg8_fn | apply count_of_join_ge_l] | eapply Nat.le_trans; [exact Hrg8_mf | apply count_of_join_ge_l]].
      + intro Heq; destruct (Iclose Heq) as (Hm & Hn & Hd); split_and; try exact Hm; try exact Hn;
          rewrite Hd, K8n;
          [intro f; eapply Nat.le_trans; [apply count_of_join_ge_r | apply count_of_learn_ge]
          |rewrite count_of_learn_same; lia
          |eapply Nat.le_trans; [exact Hrg8_acc | eapply Nat.le_trans; [apply count_of_join_ge_l | apply count_of_learn_ge]]
          |eapply Nat.le_trans; [exact Hrg8_fn | eapply Nat.le_trans; [apply count_of_join_ge_l | apply count_of_learn_ge]]
          |eapply Nat.le_trans; [exact Hrg8_mf | eapply Nat.le_trans; [apply count_of_join_ge_l | apply count_of_learn_ge]]].
  Qed.


  (** Helper: run CTA [k]'s post-round [tr_bar1 k] + both consumers' WGMMA issue/commit/promo tail. *)
  Lemma tr_know_chunk_cons_wg_cta : forall k t ck st ks p tail0 tail1,
    k < NC -> t < T -> ck < C ->
    let g := t * C + ck in
    let s := g mod OP in
    let prev_q := if (ck =? 0) || tr_do_promo tp C (ck - 1) then [] else [(g - 1) mod OP] in
    tr_inv tp P st p ->
    ks_ok st ks ->
    es_n_roles st = NC * tr_n_roles_cta ->
    es_n_slots st = NC * S_ ->
    es_role_threads st = tr_threads ->
    (forall c, c < 2 ->
      rs_wgmma_pending_smem (es_roles st (tr_role k c)) = [] /\
      Forall2 (fun grp stg =>
        Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp))
        (rs_wgmma_queue (es_roles st (tr_role k c))) prev_q) ->
    (forall c (isB : bool), c < 2 ->
      let ls := if isB then tr_opB_loc tp c s else tr_opA_loc tp c s in
      (exists we, sl_writer (es_slots st (tr_slot tp k ls)) = Some (tr_role k c, we) /\
                  we <= own_epoch st (tr_role k c)) /\
      (exists fn, kn_px ks (tr_slot tp k ls) = Some (tr_role k c, fn) /\
                  fn <= kn_fence ks (tr_role k c))) ->
    p (tr_role k 0) = [tr_bar1 k] ++ trp_cons_chunk_pre_wg P k 0 t ck ++ [ActWgmmaFence (tr_role k 0)] ++
      trp_cons_chunk_iss P k 0 t ck ++ [ActWgmmaCommit (tr_role k 0)] ++ trp_cons_chunk_post_wg P k 0 t ck ++
      (if tr_do_promo tp C ck then [ActWgmmaWait (tr_role k 0) 0] ++ trp_cons_chunk_promo P k 0 t ck else []) ++ tail0 ->
    p (tr_role k 1) = [tr_bar1 k] ++ trp_cons_chunk_pre_wg P k 1 t ck ++ [ActWgmmaFence (tr_role k 1)] ++
      trp_cons_chunk_iss P k 1 t ck ++ [ActWgmmaCommit (tr_role k 1)] ++ trp_cons_chunk_post_wg P k 1 t ck ++
      (if tr_do_promo tp C ck then [ActWgmmaWait (tr_role k 1) 0] ++ trp_cons_chunk_promo P k 1 t ck else []) ++ tail1 ->
    exists tr st' ks' p',
      tr_ksched tp st ks p tr st' ks' p' /\
      tr_inv tp P st' p' /\
      ks_ok st' ks' /\
      p' (tr_role k 0) = tail0 /\
      p' (tr_role k 1) = tail1 /\
      (forall q, q <> tr_role k 0 -> q <> tr_role k 1 -> p' q = p q) /\
      es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
      es_role_threads st' = es_role_threads st /\ es_mbars st' = es_mbars st /\
      es_unfenced st' = es_unfenced st /\
      (forall s0, sl_writer (es_slots st' s0) = sl_writer (es_slots st s0) /\
                  sl_proxy (es_slots st' s0) = sl_proxy (es_slots st s0)) /\
      (forall s0, (forall c0 stg x, c0 < 2 -> tr_do_promo tp C ck = true ->
                     In stg (prev_q ++ [s]) -> In x (tr_op_wgmma_slots tp c0 stg) -> s0 <> tr_slot tp k x) ->
                  sl_readers (es_slots st' s0) = sl_readers (es_slots st s0)) /\
      (forall s0 rr re, In (rr, re) (sl_readers (es_slots st' s0)) ->
        In (rr, re) (sl_readers (es_slots st s0)) \/
        (tr_do_promo tp C ck = true /\
         exists c1 stg x, c1 < 2 /\ In stg (prev_q ++ [s]) /\
           s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c1 stg) /\
           rr = tr_role k c1 /\ re <= own_epoch st' rr)) /\
      (forall c, c < 2 ->
        rs_wgmma_pending_smem (es_roles st' (tr_role k c)) = [] /\
        Forall2 (fun grp stg =>
          Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp))
          (rs_wgmma_queue (es_roles st' (tr_role k c))) (tr_expected_wq t (S ck))) /\
      (forall q0, q0 <> tr_role k 0 -> q0 <> tr_role k 1 ->
        rs_wgmma_queue (es_roles st' q0) = rs_wgmma_queue (es_roles st q0) /\
        rs_wgmma_pending_smem (es_roles st' q0) = rs_wgmma_pending_smem (es_roles st q0)) /\
      (forall q0 f, count_of (kn_all ks q0) f <= count_of (kn_all ks' q0) f) /\
      (forall q0 f, count_of (kn_lead ks q0) f <= count_of (kn_lead ks' q0) f) /\
      (forall c1 c2, c1 < 2 -> c2 < 2 ->
        own_epoch st (tr_role k c1) <= count_of (kn_all ks' (tr_role k c2)) (FAcc (tr_role k c1))) /\
      kn_done ks' = kn_done ks /\ kn_now ks' = kn_now ks /\ kn_env ks' = kn_env ks /\
      kn_init ks' = kn_init ks /\ kn_rf ks' = kn_rf ks /\ kn_fence ks' = kn_fence ks /\ kn_px ks' = kn_px ks /\
      (forall q0, own_epoch st q0 <= own_epoch st' q0) /\
      (forall q0, q0 <> tr_role k 0 -> q0 <> tr_role k 1 -> own_epoch st' q0 = own_epoch st q0).
  Proof.
    intros k t ck st ks p tail0 tail1 Hk Ht Hck g s prev_q Hinv Hks Hnr Hns Hth Hwq_in Hop_ready Hp0 Hp1.
    pose proof tr_HOP_b as HOP.
    assert (Hs : s < OP) by (unfold s; apply Nat.mod_upper_bound; lia).
    assert (Hr01_ne : tr_role k 0 <> tr_role k 1) by (unfold tr_role, tr_n_roles_cta; lia).
    assert (Hwq_S_promo : tr_do_promo tp C ck = true -> tr_expected_wq t (S ck) = []).
    { intro Hpr; unfold tr_expected_wq; replace (S ck - 1) with ck by lia; rewrite Hpr; cbn [Nat.eqb orb]; reflexivity. }
    assert (Hwq_S_nopromo : tr_do_promo tp C ck = false -> tr_expected_wq t (S ck) = prev_q ++ [s]).
    { intro Hpr; unfold tr_expected_wq, prev_q, s, g; replace (S ck - 1) with ck by lia; rewrite Hpr; cbn [Nat.eqb orb].
      destruct ck as [|ck']; cbn [Nat.eqb orb app];
        [replace (t * C + 1 - 1) with (t * C + 0) by lia; reflexivity|].
      replace (S (S ck') - 2) with ck' by lia; replace (S ck' - 1) with ck' by lia;
        replace (t * C + S (S ck') - 1) with (t * C + S ck') by lia;
        replace (t * C + S (S ck') - 2) with (t * C + S ck' - 1) by lia;
        destruct (tr_do_promo tp C ck'); reflexivity. }
    rewrite <- ?app_assoc in Hp0, Hp1; cbn [app] in Hp0, Hp1.
    (* 1. tr_bar1 k *)
    assert (Hrd_b : tr_ready tp st p (tr_bar1 k) (pass_barrier p (tr_cons_roles k))).
    { unfold tr_bar1; apply tr_ready_bar; [unfold tr_cons_roles; discriminate|].
      intros q Hin; unfold tr_cons_roles in Hin; destruct Hin as [<- | [<- | []]]; [eexists; exact Hp0 | eexists; exact Hp1]. }
    destruct (tr_inv_step tp P Hwf Hpok st p (tr_bar1 k) _ Hinv Hrd_b) as [Hne_b Hnext_b].
    destruct (non_trywait_step_some st (tr_bar1 k) I Hne_b) as [st1 Hs1].
    set (ks1 := tr_teach tp st st1 ks (tr_bar1 k)).
    assert (Hks1 : ks_ok st1 ks1) by (exact (tr_ks_ok_step tp st (tr_bar1 k) st1 ks Hs1 Hks)).
    specialize (Hnext_b st1 Hs1).
    destruct (tr_kn_all_lead_step_mono tp st (tr_bar1 k) st1 ks Hs1 Hks) as [Hka1 Hkl1].
    assert (Hb_meta : es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
                      es_role_threads st1 = es_role_threads st /\ es_slots st1 = es_slots st /\
                      es_mbars st1 = es_mbars st /\ es_unfenced st1 = es_unfenced st /\
                      wgmma_q_eq st1 st /\
                      (forall q0, q0 <> tr_role k 0 -> q0 <> tr_role k 1 -> own_epoch st1 q0 = own_epoch st q0)).
    { unfold epoch_step in Hs1; destruct (act_wf st (tr_bar1 k)); [|discriminate]; unfold tr_bar1 in Hs1; cbn [epoch_step_core] in Hs1;
        destruct (bar_ok st _ _ _); [|discriminate]; injection Hs1 as <-.
      destruct (bar_sync_keeps_queues (bar_bind st (tr_bar1_id k) (tr_cons_roles k) 256) (tr_cons_roles k) 0)
        as (_ & _ & _ & Msl & Mmb & _ & _ & Muf & Mnr & Mns & Mth).
      split_and; try (unfold bar_bind in *; destruct (es_bars st (tr_bar1_id k)); cbn in *; assumption).
      - intro q0; destruct (bar_sync_keeps_queues (bar_bind st (tr_bar1_id k) (tr_cons_roles k) 256) (tr_cons_roles k) q0) as [Hq1 [Hq2 _]];
          unfold bar_bind in *; destruct (es_bars st (tr_bar1_id k)); cbn in *; split; assumption.
      - intros q0 Hq0 Hq1; unfold own_epoch;
          rewrite bar_sync_vc_outside by (unfold tr_cons_roles; intros [H|[H|[]]]; [exact (Hq0 (eq_sym H)) | exact (Hq1 (eq_sym H))]);
          unfold bar_bind; destruct (es_bars st (tr_bar1_id k)); reflexivity. }
    destruct Hb_meta as (A1 & A2 & A3 & A4 & A5 & A6 & Awq1 & A7).
    assert (Hbar1_acc : forall c1 c2, c1 < 2 -> c2 < 2 ->
      own_epoch st (tr_role k c1) <= count_of (kn_all ks1 (tr_role k c2)) (FAcc (tr_role k c1)) /\
      kn_fence ks (tr_role k c1) <= count_of (kn_all ks1 (tr_role k c2)) (FFence (tr_role k c1))).
    { intros c1 c2 Hc1 Hc2;
        assert (Hin1 : In (tr_role k c1) (tr_cons_roles k)) by (unfold tr_cons_roles; destruct c1 as [|[|?]]; cbn; auto; lia);
        assert (Hin2 : In (tr_role k c2) (tr_cons_roles k)) by (unfold tr_cons_roles; destruct c2 as [|[|?]]; cbn; auto; lia);
        unfold ks1, tr_bar1, tr_teach; destruct (tr_clustered tp);
          (cbn [cluster_teach_mc cluster_teach teach set_kn kn_all];
           rewrite (proj2 (nat_in_list_true_iff _ _) Hin2); split;
           [eapply Nat.le_trans; [apply count_of_role_gives_acc | apply (count_of_fold_join_ge_in _ _ _ (tr_role k c1) _ Hin1)]
           |eapply Nat.le_trans; [apply count_of_role_gives_fence | apply (count_of_fold_join_ge_in _ _ _ (tr_role k c1) _ Hin1)]]). }
    assert (Hks1_eq : kn_done ks1 = kn_done ks /\ kn_now ks1 = kn_now ks /\ kn_env ks1 = kn_env ks /\
                      kn_init ks1 = kn_init ks /\ kn_rf ks1 = kn_rf ks /\ kn_fence ks1 = kn_fence ks /\ kn_px ks1 = kn_px ks)
      by (unfold ks1, tr_bar1, tr_teach; destruct (tr_clustered tp); repeat split).
    destruct Hks1_eq as (K1d & K1n & K1e & K1i & K1rf & K1f & K1px).
    assert (Hkw1 : forall c x, c < 2 -> In x (tr_op_wgmma_slots tp c s) ->
      knows_writer st1 ks1 (kn_all ks1 (tr_role k c)) (tr_slot tp k x) = true /\
      knows_fence st1 ks1 (kn_all ks1 (tr_role k c)) (tr_slot tp k x) = true).
    { intros c x Hc Hx; unfold tr_op_wgmma_slots in Hx; cbn [In] in Hx.
      assert (Hcase : exists c_ow (isB : bool), c_ow < 2 /\ x = if isB then tr_opB_loc tp c_ow s else tr_opA_loc tp c_ow s).
      { destruct Hx as [<- | [<- | [<- | []]]]; [exists c, false; auto | exists 0, true; split; [lia | reflexivity] | exists 1, true; split; [lia | reflexivity]]. }
      destruct Hcase as (c_ow & isB & Hcow & ->).
      destruct (Hop_ready c_ow isB Hcow) as [(we & Ew & Hle_w) (fn & Efn & Hle_f)];
        destruct (Hbar1_acc c_ow c Hcow Hc) as [Hba Hbf].
      assert (Hne_env : tr_role k c_ow <> role_env st1) by (unfold role_env; rewrite A1, Hnr; unfold tr_role, tr_n_roles_cta; lia).
      split.
      - unfold knows_writer; rewrite A4, Ew, (proj2 (Nat.eqb_neq _ _) Hne_env); unfold knows; apply Nat.leb_le; lia.
      - unfold knows_fence; rewrite A4, Ew, K1px, Efn, (proj2 (Nat.eqb_neq _ _) Hne_env); cbn [orb]; unfold knows; apply Nat.leb_le; lia. }
    (* Helper for ONE consumer c running pre_wg + WgmmaFence + iss + WgmmaCommit + post_wg + optional promo *)
    assert (Hone_wg : forall c st_i p_i tl, c < 2 ->
      tr_inv tp P st_i p_i -> ks_ok st_i ks1 ->
      es_n_roles st_i = es_n_roles st1 -> es_n_slots st_i = es_n_slots st1 ->
      es_role_threads st_i = es_role_threads st1 -> es_mbars st_i = es_mbars st1 ->
      es_unfenced st_i = es_unfenced st1 ->
      (forall s0, sl_writer (es_slots st_i s0) = sl_writer (es_slots st1 s0) /\
                  sl_proxy (es_slots st_i s0) = sl_proxy (es_slots st1 s0)) ->
      rs_wgmma_pending_smem (es_roles st_i (tr_role k c)) = [] ->
      Forall2 (fun grp stg =>
        Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp))
        (rs_wgmma_queue (es_roles st_i (tr_role k c))) prev_q ->
      p_i (tr_role k c) =
        trp_cons_chunk_pre_wg P k c t ck ++ ActWgmmaFence (tr_role k c) ::
        trp_cons_chunk_iss P k c t ck ++ ActWgmmaCommit (tr_role k c) ::
        trp_cons_chunk_post_wg P k c t ck ++
        (if tr_do_promo tp C ck then ActWgmmaWait (tr_role k c) 0 :: trp_cons_chunk_promo P k c t ck else []) ++ tl ->
      exists tr_o st_o p_o,
        tr_ksched tp st_i ks1 p_i tr_o st_o ks1 p_o /\
        tr_inv tp P st_o p_o /\ ks_ok st_o ks1 /\
        (forall q, p_o q = set_prog p_i (tr_role k c) tl q) /\
        es_n_roles st_o = es_n_roles st_i /\ es_n_slots st_o = es_n_slots st_i /\
        es_role_threads st_o = es_role_threads st_i /\ es_mbars st_o = es_mbars st_i /\
        es_unfenced st_o = es_unfenced st_i /\
        (forall s0, sl_writer (es_slots st_o s0) = sl_writer (es_slots st_i s0) /\
                    sl_proxy (es_slots st_o s0) = sl_proxy (es_slots st_i s0)) /\
        (forall s0, (forall stg x, tr_do_promo tp C ck = true ->
                       In stg (prev_q ++ [s]) -> In x (tr_op_wgmma_slots tp c stg) -> s0 <> tr_slot tp k x) ->
                    sl_readers (es_slots st_o s0) = sl_readers (es_slots st_i s0)) /\
        (forall s0 rr re,
          In (rr, re) (sl_readers (es_slots st_o s0)) ->
          In (rr, re) (sl_readers (es_slots st_i s0)) \/
          (tr_do_promo tp C ck = true /\
           exists stg x, In stg (prev_q ++ [s]) /\
             s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg) /\
             rr = tr_role k c /\ re <= own_epoch st_o (tr_role k c))) /\
        rs_wgmma_pending_smem (es_roles st_o (tr_role k c)) = [] /\
        Forall2 (fun grp stg =>
          Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp))
          (rs_wgmma_queue (es_roles st_o (tr_role k c))) (tr_expected_wq t (S ck)) /\
        (forall q0, q0 <> tr_role k c ->
          rs_wgmma_queue (es_roles st_o q0) = rs_wgmma_queue (es_roles st_i q0) /\
          rs_wgmma_pending_smem (es_roles st_o q0) = rs_wgmma_pending_smem (es_roles st_i q0)) /\
        (forall q0, own_epoch st_i q0 <= own_epoch st_o q0) /\
        (forall q0, q0 <> tr_role k c -> own_epoch st_o q0 = own_epoch st_i q0)).
    { intros c st_i p_i tl Hc Hii Hksi Enri Ensi Ethi Embi Eufi Esli Hpend_i Hwq_i Hpi.
      set (rid := tr_role k c).
      (* pre_wg *)
      destruct (tr_ksched_scx_list rid _ st_i ks1 p_i _ Hii (trp_Hcons_chunk_pre_wg tp P Hpok k c t ck Hk Hc Ht Hck) Hpi)
        as (tr_a & st_a & p_a & Hka & Hia & Hpa & B1 & B2 & B3 & B4 & B5 & Bwqa & B7 & B8).
      assert (Hksa : ks_ok st_a ks1)
        by (apply (ks_ok_lift_state st_i st_a ks1); [intro x; rewrite B8; lia | intro m; unfold phase_of; rewrite B5; lia | exact B1 | exact Hksi]).
      (* ActWgmmaFence rid *)
      set (af := ActWgmmaFence rid).
      set (tl_b := trp_cons_chunk_iss P k c t ck ++ ActWgmmaCommit rid :: trp_cons_chunk_post_wg P k c t ck ++ (if tr_do_promo tp C ck then ActWgmmaWait rid 0 :: trp_cons_chunk_promo P k c t ck else []) ++ tl).
      assert (Hpa_r : p_a rid = af :: tl_b) by (rewrite Hpa; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
      assert (Hrdb : tr_ready tp st_a p_a af (set_prog p_a rid tl_b)) by (eapply tr_ready_role; [exact Hpa_r | reflexivity]).
      destruct (tr_inv_step tp P Hwf Hpok st_a p_a af _ Hia Hrdb) as [Hneb Hnextb].
      destruct (non_trywait_step_some st_a af I Hneb) as [st_b Hsb].
      specialize (Hnextb st_b Hsb).
      assert (Htcb : tr_teach tp st_a st_b ks1 af = ks1) by (unfold tr_teach, af; destruct (tr_clustered tp); reflexivity).
      assert (Hksb : ks_ok st_b ks1) by (pose proof (tr_ks_ok_step tp st_a af st_b ks1 Hsb Hksa) as H; rewrite Htcb in H; exact H).
      assert (Hstep_b : es_n_roles st_b = es_n_roles st_a /\ es_n_slots st_b = es_n_slots st_a /\
                        es_role_threads st_b = es_role_threads st_a /\ es_slots st_b = es_slots st_a /\
                        es_mbars st_b = es_mbars st_a /\ es_unfenced st_b = es_unfenced st_a /\
                        wgmma_q_eq st_b st_a /\
                        (forall q0, own_epoch st_b q0 = own_epoch st_a q0)).
      { unfold epoch_step in Hsb; destruct (act_wf st_a af); [|discriminate]; unfold af in Hsb; cbn [epoch_step_core] in Hsb;
          injection Hsb as <-; split_and; try reflexivity;
          [intro q0; cbn [es_roles]; destruct (Nat.eqb_spec q0 rid) as [->|Hne];
             [rewrite upd_role_same; split; reflexivity | rewrite upd_role_other by exact Hne; split; reflexivity]
          |intro q0; unfold own_epoch; cbn [es_roles];
             destruct (Nat.eqb_spec q0 rid) as [->|Hne]; [rewrite upd_role_same; reflexivity | rewrite upd_role_other by exact Hne; reflexivity]]. }
      destruct Hstep_b as (C1 & C2 & C3 & C4 & C5 & C6 & Cwqb & C7).
      (* trp_cons_chunk_iss *)
      set (p_b := set_prog p_a rid tl_b).
      assert (Hpb_r : p_b rid = trp_cons_chunk_iss P k c t ck ++ (ActWgmmaCommit rid :: trp_cons_chunk_post_wg P k c t ck ++ (if tr_do_promo tp C ck then ActWgmmaWait rid 0 :: trp_cons_chunk_promo P k c t ck else []) ++ tl))
        by (unfold p_b, set_prog, tl_b; rewrite Nat.eqb_refl; reflexivity).
      assert (Hkwb : forall x, In x (tr_op_wgmma_slots tp c s) ->
        knows_writer st_b ks1 (kn_all ks1 rid) (tr_slot tp k x) = true /\
        knows_fence st_b ks1 (kn_all ks1 rid) (tr_slot tp k x) = true)
        by (intros x Hx; unfold knows_writer, knows_fence, role_env in *; rewrite C1, B1, Enri, C4, B4, (proj1 (Esli _)); exact (Hkw1 c x Hc Hx)).
      destruct (tr_ksched_wg_iss_list k c s _ st_b ks1 p_b _ Hk Hc Hs Hnextb Hksb ltac:(congruence) ltac:(congruence) ltac:(congruence)
                  Hkwb (trp_Hcons_chunk_iss tp P Hpok k c t ck Hk Hc Ht Hck) Hpb_r)
        as (tr_c & st_c & p_c & Hkc & Hic & Hksc & Hpc & D1 & D2 & D3 & D4 & D5 & D6 & D7 & Dq & Dpo & Dpf & Down).
      assert (Hpend_c : Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c s)) (rs_wgmma_pending_smem (es_roles st_c rid))).
      { apply Dpf; fold rid; rewrite (proj2 (Cwqb rid)), (proj2 (Bwqa rid)); unfold rid; rewrite Hpend_i; constructor. }
      assert (Hwq_c : Forall2 (fun grp stg =>
        Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp))
        (rs_wgmma_queue (es_roles st_c rid)) prev_q)
        by (rewrite Dq; fold rid; rewrite (proj1 (Cwqb rid)), (proj1 (Bwqa rid)); exact Hwq_i).
      (* ActWgmmaCommit rid *)
      set (acm := ActWgmmaCommit rid).
      set (tl_d := trp_cons_chunk_post_wg P k c t ck ++ (if tr_do_promo tp C ck then ActWgmmaWait rid 0 :: trp_cons_chunk_promo P k c t ck else []) ++ tl).
      assert (Hpc_r : p_c rid = acm :: tl_d) by (rewrite Hpc; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
      assert (Hrdd : tr_ready tp st_c p_c acm (set_prog p_c rid tl_d)) by (eapply tr_ready_role; [exact Hpc_r | reflexivity]).
      destruct (tr_inv_step tp P Hwf Hpok st_c p_c acm _ Hic Hrdd) as [Hned Hnextd].
      destruct (non_trywait_step_some st_c acm I Hned) as [st_d Hsd].
      specialize (Hnextd st_d Hsd).
      assert (Htcd : tr_teach tp st_c st_d ks1 acm = ks1) by (unfold tr_teach, acm; destruct (tr_clustered tp); reflexivity).
      assert (Hksd : ks_ok st_d ks1) by (pose proof (tr_ks_ok_step tp st_c acm st_d ks1 Hsd Hksc) as H; rewrite Htcd in H; exact H).
      assert (Hstep_d : es_n_roles st_d = es_n_roles st_c /\ es_n_slots st_d = es_n_slots st_c /\
                        es_role_threads st_d = es_role_threads st_c /\ es_slots st_d = es_slots st_c /\
                        es_mbars st_d = es_mbars st_c /\ es_unfenced st_d = es_unfenced st_c /\
                        rs_wgmma_pending_smem (es_roles st_d rid) = [] /\
                        Forall2 (fun grp stg =>
                          Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp))
                          (rs_wgmma_queue (es_roles st_d rid)) (prev_q ++ [s]) /\
                        (forall q0, q0 <> rid ->
                          rs_wgmma_queue (es_roles st_d q0) = rs_wgmma_queue (es_roles st_c q0) /\
                          rs_wgmma_pending_smem (es_roles st_d q0) = rs_wgmma_pending_smem (es_roles st_c q0)) /\
                        (forall q0, own_epoch st_d q0 = own_epoch st_c q0)).
      { unfold epoch_step in Hsd; destruct (act_wf st_c acm); [|discriminate]; unfold acm in Hsd; cbn [epoch_step_core] in Hsd;
          injection Hsd as <-; split_and; try reflexivity.
        - cbn [es_roles]; rewrite upd_role_same; reflexivity.
        - cbn [es_roles]; rewrite upd_role_same; cbn [rs_wgmma_queue]; apply Forall2_app; [exact Hwq_c | constructor; [exact Hpend_c | constructor]].
        - intros q0 Hne; cbn [es_roles]; rewrite upd_role_other by exact Hne; split; reflexivity.
        - intro q0; unfold own_epoch; cbn [es_roles];
            destruct (Nat.eqb_spec q0 rid) as [->|Hne]; [rewrite upd_role_same; reflexivity | rewrite upd_role_other by exact Hne; reflexivity]. }
      destruct Hstep_d as (E1 & E2 & E3 & E4 & E5 & E6 & Epend_d & Ewq_d & Ewqo_d & E7).
      (* post_wg *)
      set (p_d := set_prog p_c rid tl_d).
      assert (Hpd_r : p_d rid = trp_cons_chunk_post_wg P k c t ck ++ ((if tr_do_promo tp C ck then ActWgmmaWait rid 0 :: trp_cons_chunk_promo P k c t ck else []) ++ tl))
        by (unfold p_d, set_prog, tl_d; rewrite Nat.eqb_refl; reflexivity).
      destruct (tr_ksched_scx_list rid _ st_d ks1 p_d _ Hnextd (trp_Hcons_chunk_post_wg tp P Hpok k c t ck Hk Hc Ht Hck) Hpd_r)
        as (tr_e & st_e & p_e & Hke & Hie & Hpe & F1 & F2 & F3 & F4 & F5 & Fwqe & F7 & F8).
      assert (Hkse : ks_ok st_e ks1)
        by (apply (ks_ok_lift_state st_d st_e ks1); [intro x; rewrite F8; lia | intro m; unfold phase_of; rewrite F5; lia | exact F1 | exact Hksd]).
      (* optional promo: ActWgmmaWait rid 0 + trp_cons_chunk_promo *)
      assert (Hpromo : exists tr_f st_f p_f,
        tr_ksched tp st_e ks1 p_e tr_f st_f ks1 p_f /\
        tr_inv tp P st_f p_f /\ ks_ok st_f ks1 /\
        (forall q, p_f q = set_prog p_e rid tl q) /\
        es_n_roles st_f = es_n_roles st_e /\ es_n_slots st_f = es_n_slots st_e /\
        es_role_threads st_f = es_role_threads st_e /\ es_mbars st_f = es_mbars st_e /\
        es_unfenced st_f = es_unfenced st_e /\
        (forall s0, sl_writer (es_slots st_f s0) = sl_writer (es_slots st_e s0) /\
                    sl_proxy (es_slots st_f s0) = sl_proxy (es_slots st_e s0)) /\
        (forall s0, (forall stg x, tr_do_promo tp C ck = true ->
                       In stg (prev_q ++ [s]) -> In x (tr_op_wgmma_slots tp c stg) -> s0 <> tr_slot tp k x) ->
                    es_slots st_f s0 = es_slots st_e s0) /\
        (forall s0 rr re, In (rr, re) (sl_readers (es_slots st_f s0)) ->
          In (rr, re) (sl_readers (es_slots st_e s0)) \/
          (tr_do_promo tp C ck = true /\
           exists stg x, In stg (prev_q ++ [s]) /\
             s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg) /\
             rr = rid /\ re <= own_epoch st_f rid)) /\
        rs_wgmma_pending_smem (es_roles st_f rid) = [] /\
        Forall2 (fun grp stg =>
          Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp))
          (rs_wgmma_queue (es_roles st_f rid)) (tr_expected_wq t (S ck)) /\
        (forall q0, q0 <> rid ->
          rs_wgmma_queue (es_roles st_f q0) = rs_wgmma_queue (es_roles st_e q0) /\
          rs_wgmma_pending_smem (es_roles st_f q0) = rs_wgmma_pending_smem (es_roles st_e q0)) /\
        (forall q0, own_epoch st_e q0 <= own_epoch st_f q0) /\
        (forall q0, q0 <> rid -> own_epoch st_f q0 = own_epoch st_e q0)).
      { destruct (tr_do_promo tp C ck) eqn:Epr.
        - set (aw0 := ActWgmmaWait rid 0).
          assert (Hpe_r : p_e rid = aw0 :: trp_cons_chunk_promo P k c t ck ++ tl)
            by (rewrite Hpe; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
          assert (Hrdf : tr_ready tp st_e p_e aw0 (set_prog p_e rid (trp_cons_chunk_promo P k c t ck ++ tl)))
            by (eapply tr_ready_role; [exact Hpe_r | reflexivity]).
          destruct (tr_inv_step tp P Hwf Hpok st_e p_e aw0 _ Hie Hrdf) as [Hnef Hnextf].
          destruct (non_trywait_step_some st_e aw0 I Hnef) as [st_f1 Hsf1].
          specialize (Hnextf st_f1 Hsf1).
          assert (Htcf1 : tr_teach tp st_e st_f1 ks1 aw0 = ks1) by (unfold tr_teach, aw0; destruct (tr_clustered tp); reflexivity).
          assert (Hksf1 : ks_ok st_f1 ks1) by (pose proof (tr_ks_ok_step tp st_e aw0 st_f1 ks1 Hsf1 Hkse) as H; rewrite Htcf1 in H; exact H).
          assert (Hwq_e : Forall2 (fun grp stg =>
            Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp))
            (rs_wgmma_queue (es_roles st_e rid)) (prev_q ++ [s]))
            by (rewrite (proj1 (Fwqe rid)); exact Ewq_d).
          assert (Hwf1_step :
            es_n_roles st_f1 = es_n_roles st_e /\ es_n_slots st_f1 = es_n_slots st_e /\
            es_role_threads st_f1 = es_role_threads st_e /\ es_mbars st_f1 = es_mbars st_e /\
            es_unfenced st_f1 = es_unfenced st_e /\
            (forall s0, sl_writer (es_slots st_f1 s0) = sl_writer (es_slots st_e s0) /\
                        sl_proxy (es_slots st_f1 s0) = sl_proxy (es_slots st_e s0)) /\
            (forall s0, (forall stg x, In stg (prev_q ++ [s]) -> In x (tr_op_wgmma_slots tp c stg) -> s0 <> tr_slot tp k x) ->
                        es_slots st_f1 s0 = es_slots st_e s0) /\
            (forall s0 rr re, In (rr, re) (sl_readers (es_slots st_f1 s0)) ->
              In (rr, re) (sl_readers (es_slots st_e s0)) \/
              (exists stg x, In stg (prev_q ++ [s]) /\
                s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg) /\
                rr = rid /\ re = own_epoch st_f1 rid)) /\
            rs_wgmma_pending_smem (es_roles st_f1 rid) = [] /\
            rs_wgmma_queue (es_roles st_f1 rid) = [] /\
            (forall q0, q0 <> rid ->
              rs_wgmma_queue (es_roles st_f1 q0) = rs_wgmma_queue (es_roles st_e q0) /\
              rs_wgmma_pending_smem (es_roles st_f1 q0) = rs_wgmma_pending_smem (es_roles st_e q0)) /\
            (forall q0, q0 <> rid -> own_epoch st_f1 q0 = own_epoch st_e q0)).
          { unfold epoch_step in Hsf1; destruct (act_wf st_e aw0); [|discriminate]; unfold aw0 in Hsf1; cbn [epoch_step_core] in Hsf1;
              injection Hsf1 as Hsf1_eq.
            set (rs := es_roles st_e rid).
            set (vc' := vc_inc rid (rs_vc rs)).
            set (ret_l := concat (map wg_smem_slots (firstn (length (rs_wgmma_queue rs) - 0) (rs_wgmma_queue rs)))).
            set (st_mid := upd_role st_e rid (mk_role_state vc' (rs_cp_queue rs) (rs_cp_pending rs) (skipn (length (rs_wgmma_queue rs) - 0) (rs_wgmma_queue rs)) (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs) (rs_bulk_queue rs) (rs_bulk_pending rs))).
            destruct (fold_left_wgmma_wait rid (vc' rid) ret_l st_mid) as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9).
            match type of Z6 with es_roles ?sf = _ => set (st_f := sf) in *; assert (Hst_eq : st_f1 = st_f) by (rewrite <- Hsf1_eq; reflexivity); rewrite Hst_eq; clear Hst_eq Hsf1_eq end.
            assert (Hret_in : forall s0, In s0 ret_l ->
              exists stg x, In stg (prev_q ++ [s]) /\ s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)).
            { intros s0 Hin; unfold ret_l, rs in Hin; rewrite Nat.sub_0_r, firstn_all in Hin;
                destruct (Forall2_concat_in wg_smem_slots _ _ _ s0 Hwq_e Hin) as (stg & Hstg & x & -> & Hx);
                exists stg, x; split_and; [exact Hstg | reflexivity | exact Hx]. }
            split_and; try exact Z1; try exact Z2; try exact Z3; try exact Z4; try exact Z5; try exact Z7.
            - intros s0 Hns0; apply Z8; intro Hin; destruct (Hret_in s0 Hin) as (stg & x & Hstg & Heq & Hx); exact (Hns0 stg x Hstg Hx Heq).
            - intros s0 rr re Hin; destruct (Z9 s0 rr re Hin) as [Hin0 | (Hrr & Hre & Hin_r)]; [left; exact Hin0|].
              destruct (Hret_in s0 Hin_r) as (stg & x & Hstg & -> & Hx); right; exists stg, x; split_and; try assumption; try reflexivity.
              unfold own_epoch; rewrite Z6; unfold st_mid; rewrite upd_role_same; exact Hre.
            - rewrite Z6; unfold st_mid; rewrite upd_role_same; cbn [rs_wgmma_pending_smem]; unfold rs; rewrite (proj2 (Fwqe rid)); exact Epend_d.
            - rewrite Z6; unfold st_mid; rewrite upd_role_same; cbn [rs_wgmma_queue]; rewrite Nat.sub_0_r, skipn_all; reflexivity.
            - intros q0 Hq0; rewrite Z6; unfold st_mid; rewrite upd_role_other by exact Hq0; split; reflexivity.
            - intros q0 Hq0; unfold own_epoch; rewrite Z6; unfold st_mid; rewrite upd_role_other by exact Hq0; reflexivity. }
          destruct Hwf1_step as (G1 & G2 & G3 & G4 & G5 & G6 & Gslo & Grd & Gpend & Gq & Gwqo & G7).
          set (p_f1 := set_prog p_e rid (trp_cons_chunk_promo P k c t ck ++ tl)).
          assert (Hpf1_r : p_f1 rid = trp_cons_chunk_promo P k c t ck ++ tl) by (unfold p_f1, set_prog; rewrite Nat.eqb_refl; reflexivity).
          destruct (tr_ksched_sc_list rid _ st_f1 ks1 p_f1 tl Hnextf (trp_Hcons_chunk_promo tp P Hpok k c t ck Hk Hc Ht Hck) Hpf1_r)
            as (tr_f2 & st_f2 & p_f2 & Hkf2 & Hif2 & Hpf2 & H1 & H2 & H3 & H4 & H5 & Hwqf2 & H7 & H8).
          assert (Hksf2 : ks_ok st_f2 ks1)
            by (apply (ks_ok_lift_state st_f1 st_f2 ks1); [intro x; rewrite H8; lia | intro m; unfold phase_of; rewrite H5; lia | exact H1 | exact Hksf1]).
          exists ((aw0, tr_act_phase tp st_e aw0) :: tr_f2), st_f2, p_f2; split_and; try assumption; try congruence.
          * econstructor; [exact Hrdf | exact Hsf1 | unfold tr_needs_met, aw0; destruct (tr_clustered tp); reflexivity | rewrite Htcf1; exact Hkf2].
          * intro q; rewrite Hpf2; unfold p_f1, set_prog; destruct (q =? rid); reflexivity.
          * intro s0; rewrite H4; exact (G6 s0).
          * intros s0 Hns0; rewrite H4; exact (Gslo s0 (fun stg x => Hns0 stg x eq_refl)).
          * intros s0 rr re Hin; rewrite H4 in Hin; destruct (Grd s0 rr re Hin) as [Hin0 | (stg & x & Hstg & -> & Hx & -> & ->)];
              [left; exact Hin0 | right; split; [reflexivity | exists stg, x; split_and; try assumption; try reflexivity; rewrite H8; lia]].
          * rewrite (proj2 (Hwqf2 rid)); exact Gpend.
          * rewrite (proj1 (Hwqf2 rid)), Gq, (Hwq_S_promo eq_refl); constructor.
          * intros q0 Hq0; destruct (Hwqf2 q0) as [X1 X2]; destruct (Gwqo q0 Hq0) as [Y1 Y2]; split; congruence.
          * intro q0; pose proof (epoch_step_own_epoch_mono st_e aw0 st_f1 q0 Hsf1); rewrite H8; exact H.
          * intros q0 Hq0; rewrite H8; exact (G7 q0 Hq0).
        - exists [], st_e, p_e; split_and; try assumption; try exact (TrKsNil _ _ _ _); try (intros; reflexivity); try (intros; lia).
          * intro q; unfold set_prog; destruct (Nat.eqb_spec q rid) as [->|]; [rewrite Hpe; unfold set_prog; rewrite Nat.eqb_refl; reflexivity | reflexivity].
          * intro s0; split; reflexivity.
          * intros s0 rr re Hin; left; exact Hin.
          * rewrite (proj2 (Fwqe rid)); exact Epend_d.
          * rewrite (proj1 (Fwqe rid)), (Hwq_S_nopromo eq_refl); exact Ewq_d.
          * intros q0 _; split; reflexivity. }
      destruct Hpromo as (tr_f & st_f & p_f & Hkf & Hif & Hksf & Hpf & G1 & G2 & G3 & G4 & G5 & G6 & Gslo & Grd & Gpend & Gwq & Gwqo & G7 & G8).
      exists (tr_a ++ [(af, tr_act_phase tp st_a af)] ++ tr_c ++ [(acm, tr_act_phase tp st_c acm)] ++ tr_e ++ tr_f), st_f, p_f;
        split_and; try assumption; try congruence.
      - eapply tr_ksched_trans; [exact Hka|]; eapply tr_ksched_trans; [eapply tr_ksched_one_eq; [exact Hrdb | exact Hsb | unfold tr_needs_met, af; destruct (tr_clustered tp); reflexivity | exact Htcb]|];
          eapply tr_ksched_trans; [exact Hkc|]; eapply tr_ksched_trans; [eapply tr_ksched_one_eq; [exact Hrdd | exact Hsd | unfold tr_needs_met, acm; destruct (tr_clustered tp); reflexivity | exact Htcd]|];
          eapply tr_ksched_trans; [exact Hke | exact Hkf].
      - intro q; rewrite Hpf; unfold set_prog; fold rid; destruct (Nat.eqb_spec q rid) as [->|Hne]; [reflexivity|];
          rewrite Hpe; unfold p_d, set_prog; fold rid; rewrite !(proj2 (Nat.eqb_neq _ _) Hne), Hpc; unfold p_b, set_prog; fold rid;
          rewrite !(proj2 (Nat.eqb_neq _ _) Hne), Hpa; unfold set_prog; fold rid; rewrite !(proj2 (Nat.eqb_neq _ _) Hne); reflexivity.
      - intro s0; destruct (G6 s0) as (X1 & X3); rewrite F4, E4 in X1, X3; destruct (D6 s0) as (Y1 & _ & Y3); rewrite C4, B4 in Y1, Y3; split; congruence.
      - intros s0 Hns0; rewrite (Gslo s0 Hns0), F4, E4, (proj1 (proj2 (D6 s0))), C4, B4; reflexivity.
      - intros s0 rr re Hin; destruct (Grd s0 rr re Hin) as [Hine | Hnew]; [|right; exact Hnew].
        rewrite F4, E4, (proj1 (proj2 (D6 s0))), C4, B4 in Hine; left; exact Hine.
      - intros q0 Hq0; destruct (Gwqo q0 Hq0) as [X1 X2]; destruct (Fwqe q0) as [Y1 Y2]; destruct (Ewqo_d q0 Hq0) as [Z1 Z2];
          destruct (Cwqb q0) as [W1 W2]; destruct (Bwqa q0) as [V1 V2];
          rewrite X1, X2, Y1, Y2, Z1, Z2, Dq, (Dpo q0 Hq0), W1, W2, V1, V2; split; reflexivity.
      - intro q0; pose proof (G7 q0); rewrite F8, E7, Down, C7, B8 in H; exact H.
      - intros q0 Hq0; rewrite (G8 q0 Hq0), F8, E7, Down, C7, B8; reflexivity. }
    (* Run c = 0, then c = 1 *)
    set (p1 := pass_barrier p (tr_cons_roles k)).
    assert (Hp1_0 : p1 (tr_role k 0) = trp_cons_chunk_pre_wg P k 0 t ck ++ ActWgmmaFence (tr_role k 0) :: trp_cons_chunk_iss P k 0 t ck ++ ActWgmmaCommit (tr_role k 0) :: trp_cons_chunk_post_wg P k 0 t ck ++ (if tr_do_promo tp C ck then ActWgmmaWait (tr_role k 0) 0 :: trp_cons_chunk_promo P k 0 t ck else []) ++ tail0)
      by (unfold p1, pass_barrier, tr_cons_roles, nat_in_list; cbn [existsb]; rewrite Nat.eqb_refl, Hp0; reflexivity).
    assert (Hp1_1 : p1 (tr_role k 1) = trp_cons_chunk_pre_wg P k 1 t ck ++ ActWgmmaFence (tr_role k 1) :: trp_cons_chunk_iss P k 1 t ck ++ ActWgmmaCommit (tr_role k 1) :: trp_cons_chunk_post_wg P k 1 t ck ++ (if tr_do_promo tp C ck then ActWgmmaWait (tr_role k 1) 0 :: trp_cons_chunk_promo P k 1 t ck else []) ++ tail1)
      by (unfold p1, pass_barrier, tr_cons_roles, nat_in_list; cbn [existsb]; rewrite Nat.eqb_refl, Bool.orb_true_r, Hp1; reflexivity).
    destruct (Awq1 (tr_role k 0)) as [Awq1_0q Awq1_0p]; destruct (Awq1 (tr_role k 1)) as [Awq1_1q Awq1_1p].
    destruct (Hone_wg 0 st1 p1 tail0 ltac:(lia) Hnext_b Hks1 eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(intro; split; reflexivity)
                ltac:(rewrite Awq1_0p; exact (proj1 (Hwq_in 0 ltac:(lia))))
                ltac:(rewrite Awq1_0q; exact (proj2 (Hwq_in 0 ltac:(lia)))) Hp1_0)
      as (tr2 & st2 & p2 & Hk2 & Hi2 & Hks2 & Hp2 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & Bpend0 & Bwq0 & Bwqo0 & B9 & B10).
    assert (Hp2_1 : p2 (tr_role k 1) = trp_cons_chunk_pre_wg P k 1 t ck ++ ActWgmmaFence (tr_role k 1) :: trp_cons_chunk_iss P k 1 t ck ++ ActWgmmaCommit (tr_role k 1) :: trp_cons_chunk_post_wg P k 1 t ck ++ (if tr_do_promo tp C ck then ActWgmmaWait (tr_role k 1) 0 :: trp_cons_chunk_promo P k 1 t ck else []) ++ tail1)
      by (rewrite Hp2; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (lia); exact Hp1_1).
    destruct (Bwqo0 (tr_role k 1) (fun H => Hr01_ne (eq_sym H))) as [Bq1_eq Bp1_eq].
    destruct (Hone_wg 1 st2 p2 tail1 ltac:(lia) Hi2 Hks2 B1 B2 B3 B4 B5 B6
                ltac:(rewrite Bp1_eq, Awq1_1p; exact (proj1 (Hwq_in 1 ltac:(lia))))
                ltac:(rewrite Bq1_eq, Awq1_1q; exact (proj2 (Hwq_in 1 ltac:(lia)))) Hp2_1)
      as (tr3 & st3 & p3 & Hk3 & Hi3 & Hks3 & Hp3 & C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & Cpend1 & Cwq1 & Cwqo1 & C9 & C10).
    exists ([(tr_bar1 k, tr_act_phase tp st (tr_bar1 k))] ++ tr2 ++ tr3), st3, ks1, p3;
      split_and; try assumption; try congruence.
    - eapply tr_ksched_trans; [apply tr_ksched_one; [exact Hrd_b | exact Hs1 | unfold tr_needs_met, tr_bar1; destruct (tr_clustered tp); reflexivity]
                              |eapply tr_ksched_trans; [exact Hk2 | exact Hk3]].
    - rewrite Hp3; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hr01_ne), Hp2; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
    - rewrite Hp3; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
    - intros q Hq0 Hq1; rewrite Hp3; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hq1), Hp2; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hq0);
        unfold p1, pass_barrier, tr_cons_roles, nat_in_list; cbn [existsb]; rewrite (proj2 (Nat.eqb_neq _ _) Hq0), (proj2 (Nat.eqb_neq _ _) Hq1); reflexivity.
    - intro s0; destruct (C6 s0) as [X1 X2]; destruct (B6 s0) as [Y1 Y2]; rewrite A4 in Y1, Y2; split; congruence.
    - intros s0 Hns0; rewrite (C7 s0 (fun stg x => Hns0 1 stg x ltac:(lia))), (B7 s0 (fun stg x => Hns0 0 stg x ltac:(lia))), A4; reflexivity.
    - intros s0 rr re Hin; destruct (C8 s0 rr re Hin) as [Hin2 | (Hpr & stg & x & Hstg & -> & Hx & -> & Hle)];
        [|right; split; [exact Hpr | exists 1, stg, x; split_and; try assumption; try lia; reflexivity]].
      destruct (B8 s0 rr re Hin2) as [Hin1 | (Hpr & stg & x & Hstg & -> & Hx & -> & Hle)];
        [left; rewrite A4 in Hin1; exact Hin1
        |right; split; [exact Hpr | exists 0, stg, x; split_and; try assumption; try lia; try reflexivity; pose proof (C9 (tr_role k 0)); lia]].
    - intros c Hc; destruct c as [|[|?]]; try lia;
        [destruct (Cwqo1 (tr_role k 0) Hr01_ne) as [X1 X2]; rewrite X1, X2; split; assumption
        |split; assumption].
    - intros q0 Hq0 Hq1; destruct (Cwqo1 q0 Hq1) as [X1 X2]; destruct (Bwqo0 q0 Hq0) as [Y1 Y2]; destruct (Awq1 q0) as [Z1 Z2]; split; congruence.
    - intros c1 c2 Hc1 Hc2; exact (proj1 (Hbar1_acc c1 c2 Hc1 Hc2)).
    - intro q0; pose proof (epoch_step_own_epoch_mono st (tr_bar1 k) st1 q0 Hs1); pose proof (B9 q0); pose proof (C9 q0); lia.
    - intros q0 Hq0 Hq1; rewrite (C10 q0 Hq1), (B10 q0 Hq0), (A7 q0 Hq0 Hq1); reflexivity.
  Qed.

  (** ** 5. Full Single-Chunk Proof ([tr_know_chunk]) *)

  (** Phase A+B of chunk [(t, ck)]: run producers [k < NC] and complete all TMAs on [mfull k r]. *)
  Lemma tr_know_chunk_prods_tmas : forall t ck st ks p,
    t < T -> ck < C ->
    let g := t * C + ck in
    let r := g mod SR in
    let q := g / SR in
    tr_inv tp P st p ->
    tr_lock_inv t ck st ks ->
    (forall k, k < NC -> p (tr_prod k) = tr_prod_from_chunk k g) ->
    exists tr st' ks' p',
      tr_ksched tp st ks p tr st' ks' p' /\
      tr_inv tp P st' p' /\
      ks_ok st' ks' /\
      (forall k, k < NC -> p' (tr_prod k) = tr_prod_from_chunk k (S g)) /\
      (forall q0, (forall k, k < NC -> q0 <> tr_prod k) -> p' q0 = p q0) /\
      es_n_roles st' = NC * tr_n_roles_cta /\ es_n_slots st' = NC * S_ /\
      es_role_threads st' = tr_threads /\ es_unfenced st' = [] /\
      (forall s0, sl_proxy (es_slots st' s0) <> VisGeneric) /\
      (forall e v, In (e, v) (kn_env ks') -> e <= own_epoch st' env_r) /\
      (forall e v, find (fun z => fst z =? e) (kn_env ks) = Some (e, v) ->
                   find (fun z => fst z =? e) (kn_env ks') = Some (e, v)) /\
      kn_all ks' = kn_all ks /\ kn_init ks' = kn_init ks /\ kn_rf ks' = kn_rf ks /\
      kn_fence ks' = kn_fence ks /\ kn_px ks' = kn_px ks /\
      (forall q0 f, count_of (kn_lead ks q0) f <= count_of (kn_lead ks' q0) f) /\
      (forall k, k < NC -> q <= count_of (kn_lead ks' (tr_prod k)) (FPhase (tr_mempty tp k r))) /\
      (forall k r0, k < NC -> r0 < SR ->
        exists mb, es_mbars st' (tr_mfull tp k r0) = Some mb /\
          mb_init_arrivals mb = 1 /\ mb_phase mb = rev_of SR (S g) r0 /\
          mb_arrived mb = 0 /\ mb_pending_tx mb = 0 /\ mb_issued_tmas mb = 0 /\
          mb_completed_tmas mb = 0 /\ mb_phase_slots mb = []) /\
      (forall k, k < NC ->
        count_of (kn_done ks' (tr_mfull tp k r)) (FPhase (tr_mfull tp k r)) = S q /\
        q <= count_of (kn_done ks' (tr_mfull tp k r)) (FPhase (tr_mempty tp k r)) /\
        (tr_clustered tp = true -> q <= count_of (kn_done ks' (tr_mfull tp k r)) (FPhase (tr_mempty tp (1 - k) r)))) /\
      (forall k r0, k < NC -> r0 < SR ->
        es_mbars st' (tr_mempty tp k r0) = es_mbars st (tr_mempty tp k r0) /\
        kn_done ks' (tr_mempty tp k r0) = kn_done ks (tr_mempty tp k r0)) /\
      (forall k x, k < NC -> In x (tr_raw_stage_slots tp r) ->
        exists e, es_slots st' (tr_slot tp k x) = mk_slot_record (Some (env_r, e)) [] VisBoth OwnerNone /\
          find (fun z => fst z =? e) (kn_env ks') = Some (e, (tr_mfull tp k r, S q))) /\
      (forall s0, (forall k x, k < NC -> In x (tr_raw_stage_slots tp r) -> s0 <> tr_slot tp k x) ->
        es_slots st' s0 = es_slots st s0) /\
      (forall q0, own_epoch st q0 <= own_epoch st' q0) /\
      (forall k c, k < NC -> c < 2 -> own_epoch st' (tr_role k c) = own_epoch st (tr_role k c)) /\
      wgmma_q_eq st' st.
  Proof.
    intros t ck st ks p Ht Hck g r q Hinv Hlk Hpp.
    pose proof tr_HSR_pos as HSR; pose proof tr_HC_pos as HC.
    assert (Hg_lt : g < N) by (unfold g, N; nia).
    assert (Hr : r < SR) by (unfold r; apply Nat.mod_upper_bound; lia).
    assert (Hrev_r : rev_of SR (t * C + ck) r = q) by (unfold r, q, g; apply rev_of_at_mod; lia).
    assert (Hrev_S : rev_of SR (S g) r = S q) by (unfold r, q; rewrite rev_of_S_same by lia; rewrite rev_of_at_mod by lia; reflexivity).
    assert (Hpf_step : forall k, k < NC -> tr_prod_from_chunk k g = tr_prod_chunk_acts tp P k g ++ tr_prod_from_chunk k (S g)).
    { intros k _; unfold tr_prod_from_chunk; replace (N - g) with (S (N - S g)) by lia; cbn [seq flat_map]; rewrite <- ?app_assoc; reflexivity. }
    destruct (tlk_meta _ _ _ _ Hlk) as (Hnr & Hns & Hth).
    pose proof (tlk_ks_ok _ _ _ _ Hlk) as Hks.
    pose proof (tlk_unfenced _ _ _ _ Hlk) as Hunf.
    pose proof (tlk_no_gen _ _ _ _ Hlk) as Hnogen.
    pose proof (tlk_env_bound _ _ _ _ Hlk) as Henvb.
    (* Step 1: run producer 0 *)
    assert (Hp0_eq : p (tr_prod 0) = tr_prod_chunk_acts tp P 0 g ++ tr_prod_from_chunk 0 (S g))
      by (rewrite Hpp by (destruct tr_HNC; lia); apply Hpf_step; destruct tr_HNC; lia).
    assert (Hkm0 : forall k0 r0, k0 < NC -> r0 < SR -> knows_mbar ks (kn_lead ks (tr_prod 0)) (tr_mfull tp k0 r0) = true /\ knows_mbar ks (kn_lead ks (tr_prod 0)) (tr_mempty tp k0 r0) = true).
    { intros k0 r0 Hk0 Hr0; destruct (tlk_all_mbar _ _ _ _ Hlk (tr_prod 0) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; destruct tr_HNC; lia) k0 r0 Hk0 Hr0) as (_ & _ & A & B); split; assumption. }
    assert (Hpk0 : q <= S (count_of (kn_lead ks (tr_prod 0)) (FPhase (tr_mempty tp 0 r))))
      by (rewrite <- Hrev_r; apply (tlk_prod_know _ _ _ _ Hlk 0 r ltac:(destruct tr_HNC; lia) Hr)).
    destruct (tlk_empty_ph _ _ _ _ Hlk 0 r ltac:(destruct tr_HNC; lia) Hr) as (mbe0 & Embe0 & _ & Ephe0 & _ & _ & _ & _ & _ & Hdone0); rewrite Hrev_r in Ephe0, Hdone0.
    destruct (tlk_full_ph _ _ _ _ Hlk 0 r ltac:(destruct tr_HNC; lia) Hr) as (mbf0 & Embf0 & F0ia & F0ph & F0ar & F0tx & F0is & F0cp & F0ps); rewrite Hrev_r in F0ph.
    assert (Hpeer0 : tr_clustered tp = true -> exists mbf_p, es_mbars st (tr_mfull tp (1 - 0) r) = Some mbf_p /\ mb_phase mbf_p = q).
    { intro Hcl; destruct (tlk_full_ph _ _ _ _ Hlk 1 r ltac:(unfold NC, tr_n_ctas; rewrite Hcl; lia) Hr) as (mbp & Emp & _ & Eph & _); rewrite Hrev_r in Eph; exists mbp; split; assumption. }
    assert (Hraw0 : forall k0 x, k0 < NC -> In x (tr_raw_stage_slots tp r) ->
      let s0 := tr_slot tp k0 x in
      (q = 0 -> sl_writer (es_slots st s0) = None /\ sl_readers (es_slots st s0) = [] /\ kn_rf ks s0 = []) /\
      (forall p', q = S p' -> exists e, sl_writer (es_slots st s0) = Some (env_r, e) /\ find (fun z => fst z =? e) (kn_env ks) = Some (e, (tr_mfull tp k0 r, S p')))).
    { intros k0 x Hk0 Hx; destruct (tlk_raw_slot _ _ _ _ Hlk k0 r x Hk0 Hr Hx) as [_ H]; rewrite Hrev_r in H; exact H. }
    destruct (tr_know_chunk_prod_cta 0 g st ks p (tr_prod_from_chunk 0 (S g)) ltac:(destruct tr_HNC; lia) Hg_lt Hinv Hks Hnr Hns Hth Hunf
                Hkm0 Hpk0 (ex_intro _ mbe0 (conj Embe0 Ephe0)) Hdone0
                (ex_intro _ mbf0 (conj Embf0 (conj F0ia (conj F0ph (conj F0ar (conj F0tx F0cp))))))
                Hpeer0 Hraw0 Hp0_eq)
      as (tr1 & st1 & ks1 & p1 & Hk1 & Hi1 & Hks1 & Hp1 & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & (mbf0_1 & Embf0_1) & A12 & K1a & K1d & K1e & K1i & K1rf & K1f & K1px & K1lo & K1lm & K1lme & K1nm & K1n0 & K1n1 & Aown & Aowno & Awq).
    destruct (A11 mbf0 mbf0_1 Embf0 Embf0_1) as (G0ia & G0ph & G0ar & G0tx & G0is & G0cp & G0ps); rewrite F0is in G0is; rewrite F0ps in G0ps.
    (* Split on tr_clustered tp *)
    destruct (tr_clustered tp) eqn:Hcl.
    - (* 2-CTA: run producer 1, then TMA complete CTA 0 and CTA 1 *)
      assert (HNC2 : NC = 2) by (unfold NC, tr_n_ctas; rewrite Hcl; reflexivity).
      assert (Hpr_neq : tr_prod 1 <> tr_prod 0) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia).
      assert (Hmf_neq : tr_mfull tp 0 r <> tr_mfull tp 1 r)
        by (intro Heq; destruct (tr_mfull_inj tp P Hwf 0 r 1 r Hr Hr Heq); lia).
      assert (Hp1_1 : p1 (tr_prod 1) = tr_prod_chunk_acts tp P 1 g ++ tr_prod_from_chunk 1 (S g))
        by (rewrite Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hpr_neq), Hpp by lia; apply Hpf_step; lia).
      assert (Hkm1 : forall k0 r0, k0 < NC -> r0 < SR -> knows_mbar ks1 (kn_lead ks1 (tr_prod 1)) (tr_mfull tp k0 r0) = true /\ knows_mbar ks1 (kn_lead ks1 (tr_prod 1)) (tr_mempty tp k0 r0) = true).
      { intros k0 r0 Hk0 Hr0; rewrite K1lo by exact Hpr_neq;
          destruct (tlk_all_mbar _ _ _ _ Hlk (tr_prod 1) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia) k0 r0 Hk0 Hr0) as (_ & _ & X & Y);
          unfold knows_mbar; rewrite K1i; split; assumption. }
      assert (Hpk1 : q <= S (count_of (kn_lead ks1 (tr_prod 1)) (FPhase (tr_mempty tp 1 r))))
        by (rewrite K1lo by exact Hpr_neq; rewrite <- Hrev_r; apply (tlk_prod_know _ _ _ _ Hlk 1 r ltac:(lia) Hr)).
      destruct (tlk_empty_ph _ _ _ _ Hlk 1 r ltac:(lia) Hr) as (mbe1 & Embe1 & _ & Ephe1 & _ & _ & _ & _ & _ & Hdone1); rewrite Hrev_r in Ephe1, Hdone1.
      assert (Embe1_1 : es_mbars st1 (tr_mempty tp 1 r) = Some mbe1).
      { rewrite A10; [exact Embe1 | apply tr_mempty_neq_mfull_rev; exact Hr | intro; apply tr_mempty_neq_mfull_rev; exact Hr]. }
      assert (Hdone1_1 : forall p', q = S p' ->
        count_of (kn_done ks1 (tr_mempty tp 1 r)) (FPhase (tr_mempty tp 1 r)) = S p' /\
        count_of (kn_done ks1 (tr_mempty tp 1 r)) (FPhase (tr_mfull tp 1 r)) = S p' /\
        (tr_clustered tp = true -> count_of (kn_done ks1 (tr_mempty tp 1 r)) (FPhase (tr_mfull tp (1 - 1) r)) = S p') /\
        (forall x, In x (tr_raw_stage_slots tp r) ->
          knows_readers st1 (kn_done ks1 (tr_mempty tp 1 r)) (tr_slot tp 1 x) = true /\
          knows_read_fences ks1 (kn_done ks1 (tr_mempty tp 1 r)) (tr_slot tp 1 x) = true) /\
        (tr_clustered tp = true -> forall x, In x (tr_raw_stage_slots tp r) ->
          knows_readers st1 (kn_done ks1 (tr_mempty tp 1 r)) (tr_slot tp (1 - 1) x) = true /\
          knows_read_fences ks1 (kn_done ks1 (tr_mempty tp 1 r)) (tr_slot tp (1 - 1) x) = true)).
      { intros p' Ep'; rewrite K1d; destruct (Hdone1 p' Ep') as (D1 & D2 & D3 & D4 & D5); split_and; try assumption;
          [intros x Hx; unfold knows_readers, knows_read_fences; rewrite (proj2 (A5 _)), K1rf; exact (D4 x Hx)
          |intros Hc x Hx; unfold knows_readers, knows_read_fences; rewrite (proj2 (A5 _)), K1rf; exact (D5 Hc x Hx)]. }
      destruct (tlk_full_ph _ _ _ _ Hlk 1 r ltac:(lia) Hr) as (mbf1 & Embf1 & F1ia & F1ph & F1ar & F1tx & F1is & F1cp & F1ps); rewrite Hrev_r in F1ph.
      destruct (A12 eq_refl) as [(mbf1_1 & Embf1_1) A12_rel]; cbn [Nat.sub] in Embf1_1, A12_rel.
      destruct (A12_rel mbf1 mbf1_1 Embf1 Embf1_1) as (G1ia & G1ph & G1ar & G1tx & G1is & G1cp & G1ps); rewrite F1ia in G1ia; rewrite F1ar in G1ar; rewrite F1tx in G1tx; rewrite F1is in G1is; rewrite F1cp in G1cp; rewrite F1ps in G1ps.
      assert (Hraw1 : forall k0 x, k0 < NC -> In x (tr_raw_stage_slots tp r) ->
        let s0 := tr_slot tp k0 x in
        (q = 0 -> sl_writer (es_slots st1 s0) = None /\ sl_readers (es_slots st1 s0) = [] /\ kn_rf ks1 s0 = []) /\
        (forall p', q = S p' -> exists e, sl_writer (es_slots st1 s0) = Some (env_r, e) /\ find (fun z => fst z =? e) (kn_env ks1) = Some (e, (tr_mfull tp k0 r, S p')))).
      { intros k0 x Hk0 Hx; cbv zeta; rewrite (proj1 (A5 _)), (proj2 (A5 _)), K1rf, K1e; exact (Hraw0 k0 x Hk0 Hx). }
      destruct (tr_know_chunk_prod_cta 1 g st1 ks1 p1 (tr_prod_from_chunk 1 (S g)) ltac:(lia) Hg_lt Hi1 Hks1 ltac:(congruence) ltac:(congruence) ltac:(congruence) A4
                  Hkm1 Hpk1 (ex_intro _ mbe1 (conj Embe1_1 Ephe1)) Hdone1_1
                  (ex_intro _ mbf1_1 (conj Embf1_1 (conj G1ia (conj G1ph (conj G1ar (conj G1tx G1cp))))))
                  (fun _ => ex_intro _ mbf0_1 (conj Embf0_1 G0ph)) Hraw1 Hp1_1)
        as (tr2 & st2 & ks2 & p2 & Hk2 & Hi2 & Hks2 & Hp2 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & (mbf1_2 & Embf1_2) & B12 & K2a & K2d & K2e & K2i & K2rf & K2f & K2px & K2lo & K2lm & K2lme & K2nm & K2n1 & K2n0 & Bown & Bowno & Bwq).
      destruct (B11 mbf1_1 mbf1_2 Embf1_1 Embf1_2) as (H1ia & H1ph & H1ar & H1tx & H1is & H1cp & H1ps).
      destruct (B12 Hcl) as [(mbf0_2 & Embf0_2) B12_rel]; cbn [Nat.sub] in Embf0_2, B12_rel.
      destruct (B12_rel mbf0_1 mbf0_2 Embf0_1 Embf0_2) as (H0ia & H0ph & H0ar & H0tx & H0is & H0cp & H0ps).
      (* TMA complete CTA 0 *)
      assert (Hps0_2 : forall s0, In s0 (mb_phase_slots mbf0_2) <-> exists x, In x (tr_raw_stage_slots tp r) /\ s0 = tr_slot tp 0 x).
      { intro s0; rewrite H0ps, G0ps; unfold tr_raw_stage_slots, tr_rawB_of_loc; rewrite Hcl; cbn [Nat.eqb In]; split.
        - intros [-> | [-> | [-> | []]]]; [exists (tr_rawB1_loc tp r) | exists (tr_rawA_loc tp r) | exists (tr_rawB0_loc tp r)]; split; auto.
        - intros (x & [<- | [<- | [<- | []]]] & ->); auto. }
      assert (How0_2 : forall x, In x (tr_raw_stage_slots tp r) -> sl_owner (es_slots st2 (tr_slot tp 0 x)) = OwnerTma (tr_mfull tp 0 r) q).
      { intros x Hx; unfold tr_raw_stage_slots in Hx; rewrite Hcl in Hx; destruct Hx as [<- | [<- | [<- | []]]].
        - rewrite B6; [exact A7
            | intro Heq; apply (tr_slot_inj tp P Hwf _ _ _ _) in Heq; [lia | apply (tr_raw_slot_lt_S tp P r _ Hr); unfold tr_raw_stage_slots; rewrite Hcl; cbn; auto | apply (tr_raw_slot_lt_S tp P r _ Hr); unfold tr_raw_stage_slots; rewrite Hcl; cbn; auto]
            | intro Heq; apply (tr_slot_inj tp P Hwf _ _ _ _) in Heq; [lia | apply (tr_raw_slot_lt_S tp P r _ Hr); unfold tr_raw_stage_slots; rewrite Hcl; cbn; auto | apply (tr_raw_slot_lt_S tp P r _ Hr); unfold tr_raw_stage_slots, tr_rawB_of_loc; rewrite Hcl; cbn; auto]
            | intros _ Heq; apply (tr_slot_inj tp P Hwf _ _ _ _) in Heq; [destruct Heq as [_ El]; unfold tr_rawA_loc, tr_rawB_of_loc, tr_rawB1_loc in El; cbn in El; lia | apply (tr_raw_slot_lt_S tp P r _ Hr); unfold tr_raw_stage_slots; rewrite Hcl; cbn; auto | apply (tr_raw_slot_lt_S tp P r _ Hr); unfold tr_raw_stage_slots, tr_rawB_of_loc; rewrite Hcl; cbn; auto]].
        - rewrite B6; [exact A8
            | intro Heq; apply (tr_slot_inj tp P Hwf _ _ _ _) in Heq; [lia | apply (tr_raw_slot_lt_S tp P r _ Hr); unfold tr_raw_stage_slots; rewrite Hcl; cbn; auto | apply (tr_raw_slot_lt_S tp P r _ Hr); unfold tr_raw_stage_slots; rewrite Hcl; cbn; auto]
            | intro Heq; apply (tr_slot_inj tp P Hwf _ _ _ _) in Heq; [lia | apply (tr_raw_slot_lt_S tp P r _ Hr); unfold tr_raw_stage_slots; rewrite Hcl; cbn; auto | apply (tr_raw_slot_lt_S tp P r _ Hr); unfold tr_raw_stage_slots, tr_rawB_of_loc; rewrite Hcl; cbn; auto]
            | intros _ Heq; apply (tr_slot_inj tp P Hwf _ _ _ _) in Heq; [destruct Heq as [_ El]; unfold tr_rawB0_loc, tr_rawB_of_loc, tr_rawB1_loc in El; cbn in El; lia | apply (tr_raw_slot_lt_S tp P r _ Hr); unfold tr_raw_stage_slots; rewrite Hcl; cbn; auto | apply (tr_raw_slot_lt_S tp P r _ Hr); unfold tr_raw_stage_slots, tr_rawB_of_loc; rewrite Hcl; cbn; auto]].
        - exact (B9 Hcl). }
      destruct (tr_know_chunk_tma_complete 0 r q st2 ks2 p2 mbf0_2 ltac:(lia) Hr Hi2 Hks2 ltac:(congruence) Embf0_2
                  ltac:(lia) H0ph ltac:(lia) ltac:(rewrite H0tx, G0tx; reflexivity) ltac:(unfold tr_full_tx; rewrite Hcl; lia) ltac:(lia) Hps0_2 How0_2)
        as (tr3 & st3 & ks3 & Hk3 & Hi3 & Hks3 & C1 & C2 & C3 & C4 & Cwq & Cowno & Cown_env & Cmbo & (mbf0_3 & Embf0_3 & M0ia & M0ph & M0ar & M0tx & M0is & M0cp & M0ps) & Csl_r & Csl_o & K3a & K3l & K3i & K3rf & K3f & K3px & K3mo & K3d0 & K3env).
      (* TMA complete CTA 1 *)
      assert (Hps1_2 : forall s0, In s0 (mb_phase_slots mbf1_2) <-> exists x, In x (tr_raw_stage_slots tp r) /\ s0 = tr_slot tp 1 x).
      { intro s0; rewrite H1ps, G1ps; unfold tr_raw_stage_slots, tr_rawB_of_loc; rewrite Hcl; cbn [Nat.eqb In]; split.
        - intros [-> | [-> | [-> | []]]]; [exists (tr_rawA_loc tp r) | exists (tr_rawB1_loc tp r) | exists (tr_rawB0_loc tp r)]; split; auto.
        - intros (x & [<- | [<- | [<- | []]]] & ->); auto. }
      assert (How1_3 : forall x, In x (tr_raw_stage_slots tp r) -> sl_owner (es_slots st3 (tr_slot tp 1 x)) = OwnerTma (tr_mfull tp 1 r) q).
      { intros x Hx; rewrite Csl_o by (intros x0 Hx0 Heq; destruct (tr_slot_inj tp P Hwf 1 x 0 x0 (tr_raw_slot_lt_S tp P r x Hr Hx) (tr_raw_slot_lt_S tp P r x0 Hr Hx0) Heq); lia).
        unfold tr_raw_stage_slots in Hx; rewrite Hcl in Hx; destruct Hx as [<- | [<- | [<- | []]]].
        - exact B7.
        - rewrite B6; [exact (A9 eq_refl)
            | intro Heq; apply (tr_slot_inj tp P Hwf _ _ _ _) in Heq; [destruct Heq as [_ El]; unfold tr_rawB0_loc, tr_rawA_loc in El; lia | apply (tr_raw_slot_lt_S tp P r _ Hr); unfold tr_raw_stage_slots; rewrite Hcl; cbn; auto | apply (tr_raw_slot_lt_S tp P r _ Hr); unfold tr_raw_stage_slots; rewrite Hcl; cbn; auto]
            | intro Heq; apply (tr_slot_inj tp P Hwf _ _ _ _) in Heq; [destruct Heq as [_ El]; unfold tr_rawB0_loc, tr_rawB_of_loc, tr_rawB1_loc in El; cbn in El; lia | apply (tr_raw_slot_lt_S tp P r _ Hr); unfold tr_raw_stage_slots; rewrite Hcl; cbn; auto | apply (tr_raw_slot_lt_S tp P r _ Hr); unfold tr_raw_stage_slots, tr_rawB_of_loc; rewrite Hcl; cbn; auto]
            | intros _ Heq; apply (tr_slot_inj tp P Hwf _ _ _ _) in Heq; [lia | apply (tr_raw_slot_lt_S tp P r _ Hr); unfold tr_raw_stage_slots; rewrite Hcl; cbn; auto | apply (tr_raw_slot_lt_S tp P r _ Hr); unfold tr_raw_stage_slots, tr_rawB_of_loc; rewrite Hcl; cbn; auto]].
        - exact B8. }
      assert (Embf1_3 : es_mbars st3 (tr_mfull tp 1 r) = Some mbf1_2) by (rewrite Cmbo by (intro; apply Hmf_neq; symmetry; assumption); exact Embf1_2).
      destruct (tr_know_chunk_tma_complete 1 r q st3 ks3 p2 mbf1_2 ltac:(lia) Hr Hi3 Hks3 ltac:(congruence) Embf1_3
                  H1ia H1ph H1ar H1tx ltac:(unfold tr_full_tx; rewrite Hcl; lia) H1cp Hps1_2 How1_3)
        as (tr4 & st4 & ks4 & Hk4 & Hi4 & Hks4 & D1 & D2 & D3 & D4 & Dwq & Downo & Down_env & Dmbo & (mbf1_4 & Embf1_4 & M1ia & M1ph & M1ar & M1tx & M1is & M1cp & M1ps) & Dsl_r & Dsl_o & K4a & K4l & K4i & K4rf & K4f & K4px & K4mo & K4d1 & K4env).
      assert (Hown_env2 : own_epoch st2 env_r = own_epoch st env_r)
        by (rewrite Bowno, Aowno; [reflexivity | unfold env_r, tr_prod, tr_role, tr_n_roles_cta; lia | unfold env_r, tr_prod, tr_role, tr_n_roles_cta; lia]).
      assert (Hfind_pres : forall e v, find (fun z => fst z =? e) (kn_env ks) = Some (e, v) -> find (fun z => fst z =? e) (kn_env ks4) = Some (e, v)).
      { intros e v Hf; rewrite K4env, K3env, K2e, K1e, Cown_env, Hown_env2.
        apply find_env_cons_old; [intros e0 v0 [Heq | Hin]; [injection Heq as <- _; lia | pose proof (Henvb e0 v0 Hin); lia]|];
          apply find_env_cons_old; [intros e0 v0 Hin; pose proof (Henvb e0 v0 Hin); lia | exact Hf]. }
      exists (tr1 ++ tr2 ++ tr3 ++ tr4), st4, ks4, p2; split_and; try assumption; try congruence;
        try exact (wgmma_q_eq_trans st st3 st4 Dwq (wgmma_q_eq_trans st st2 st3 Cwq (wgmma_q_eq_trans st st1 st2 Bwq Awq))).
      + eapply tr_ksched_trans; [exact Hk1 | eapply tr_ksched_trans; [exact Hk2 | eapply tr_ksched_trans; [exact Hk3 | exact Hk4]]].
      + intros k0 Hk0; destruct k0 as [|[|?]]; try lia;
          [rewrite Hp2; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (lia); rewrite Hp1; unfold set_prog; rewrite Nat.eqb_refl; reflexivity
          |rewrite Hp2; unfold set_prog; rewrite Nat.eqb_refl; reflexivity].
      + intros q0 Hq0; rewrite Hp2; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hq0 1 ltac:(lia))), Hp1;
          unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hq0 0 ltac:(lia))); reflexivity.
      + intro s0; destruct (in_dec Nat.eq_dec s0 (map (tr_slot tp 1) (tr_raw_stage_slots tp r))) as [Hi1s | Hni1s];
          [apply in_map_iff in Hi1s as (x & <- & Hx); rewrite (Dsl_r x Hx); discriminate|].
        rewrite Dsl_o by (intros x Hx Heq; apply Hni1s; rewrite Heq; apply in_map; exact Hx).
        destruct (in_dec Nat.eq_dec s0 (map (tr_slot tp 0) (tr_raw_stage_slots tp r))) as [Hi0s | Hni0s];
          [apply in_map_iff in Hi0s as (x & <- & Hx); rewrite (Csl_r x Hx); discriminate|].
        rewrite Csl_o by (intros x Hx Heq; apply Hni0s; rewrite Heq; apply in_map; exact Hx).
        rewrite B6 by (try (intro Heq; apply Hni1s; rewrite Heq; apply in_map; unfold tr_raw_stage_slots, tr_rawB_of_loc; rewrite Hcl; cbn; auto);
                       intros _ Heq; apply Hni0s; rewrite Heq; apply in_map; unfold tr_raw_stage_slots, tr_rawB_of_loc; rewrite Hcl; cbn; auto).
        rewrite A6 by (try (intro Heq; apply Hni0s; rewrite Heq; apply in_map; unfold tr_raw_stage_slots, tr_rawB_of_loc; rewrite Hcl; cbn; auto);
                       intros _ Heq; apply Hni1s; rewrite Heq; apply in_map; unfold tr_raw_stage_slots, tr_rawB_of_loc; rewrite Hcl; cbn; auto).
        exact (Hnogen s0).
      + intros e v Hin; rewrite K4env, K3env, K2e, K1e in Hin; rewrite Down_env, Cown_env in *;
          destruct Hin as [Heq | [Heq | Hin]]; [injection Heq as <- _; lia | injection Heq as <- _; lia | rewrite Hown_env2; pose proof (Henvb e v Hin); lia].
      + intros q0 f; rewrite K4l, K3l; destruct (Nat.eqb_spec q0 (tr_prod 1)) as [->|Hne1];
          [eapply Nat.le_trans; [|apply K2lm]; rewrite K1lo by exact Hpr_neq; lia
          |rewrite K2lo by exact Hne1; destruct (Nat.eqb_spec q0 (tr_prod 0)) as [->|Hne0]; [apply K1lm | rewrite K1lo by exact Hne0; lia]].
      + intros k0 Hk0; rewrite K4l, K3l; destruct k0 as [|[|?]]; try lia;
          [rewrite K2lo by (intro; apply Hpr_neq; symmetry; assumption); exact K1lme | exact K2lme].
      + intros k0 r0 Hk0 Hr0; destruct (Nat.eqb_spec r0 r) as [-> | Hner].
        * rewrite Hrev_S; destruct k0 as [|[|?]]; try lia;
            [exists mbf0_3; rewrite Dmbo by exact Hmf_neq; split_and; assumption
            |exists mbf1_4; split_and; assumption].
        * rewrite (rev_of_S_other SR g r0 ltac:(lia) Hr0 Hner);
            assert (Hne0 : tr_mfull tp k0 r0 <> tr_mfull tp 0 r) by (intro Heq; destruct (tr_mfull_inj tp P Hwf k0 r0 0 r Hr0 Hr Heq); contradiction);
            assert (Hne1 : tr_mfull tp k0 r0 <> tr_mfull tp 1 r) by (intro Heq; destruct (tr_mfull_inj tp P Hwf k0 r0 1 r Hr0 Hr Heq); contradiction);
            rewrite Dmbo, Cmbo, B10, A10 by (try exact Hne0; try exact Hne1; intro; first [exact Hne0 | exact Hne1]);
            exact (tlk_full_ph _ _ _ _ Hlk k0 r0 Hk0 Hr0).
      + intros k0 Hk0; destruct k0 as [|[|?]]; try lia.
        * rewrite (proj2 (K4mo _ Hmf_neq)), K3d0; split_and;
            [destruct Hks4 as (_ & _ & _ & Hle4 & _); pose proof (know_le_count _ _ (FPhase (tr_mfull tp 0 r)) (Hle4 (tr_mfull tp 0 r))) as Hub;
             cbn [cur_bound] in Hub; unfold phase_of in Hub; rewrite Dmbo, Embf0_3, M0ph in Hub by exact Hmf_neq;
             rewrite (proj2 (K4mo _ Hmf_neq)), K3d0, count_of_learn_same in Hub; rewrite count_of_learn_same; lia
            |eapply Nat.le_trans; [|apply count_of_learn_ge]; eapply Nat.le_trans; [exact K1n0 | apply K2nm]
            |intros _; eapply Nat.le_trans; [|apply count_of_learn_ge]; exact (K2n0 Hcl)].
        * rewrite K4d1, (proj1 (K3mo (tr_mfull tp 1 r) ltac:(intro; apply Hmf_neq; symmetry; assumption))); split_and;
            [destruct Hks4 as (_ & _ & _ & Hle4 & _); pose proof (know_le_count _ _ (FPhase (tr_mfull tp 1 r)) (Hle4 (tr_mfull tp 1 r))) as Hub;
             cbn [cur_bound] in Hub; unfold phase_of in Hub; rewrite Embf1_4, M1ph in Hub;
             rewrite K4d1, (proj1 (K3mo (tr_mfull tp 1 r) ltac:(intro; apply Hmf_neq; symmetry; assumption))), count_of_learn_same in Hub; rewrite count_of_learn_same; lia
            |eapply Nat.le_trans; [|apply count_of_learn_ge]; exact K2n1
            |intros _; eapply Nat.le_trans; [|apply count_of_learn_ge]; eapply Nat.le_trans; [exact (K1n1 eq_refl) | apply K2nm]].
      + intros k0 r0 Hk0 Hr0;
          assert (Hne0 : tr_mempty tp k0 r0 <> tr_mfull tp 0 r) by (apply tr_mempty_neq_mfull_rev; [exact Hr0 | exact Hr]);
          assert (Hne1 : tr_mempty tp k0 r0 <> tr_mfull tp 1 r) by (apply tr_mempty_neq_mfull_rev; [exact Hr0 | exact Hr]);
          rewrite Dmbo, Cmbo, B10, A10 by (try exact Hne0; try exact Hne1; intro; first [exact Hne0 | exact Hne1]);
          destruct (K4mo _ Hne1) as [_ ->]; destruct (K3mo _ Hne0) as [_ ->];
          rewrite K2d, K1d; split; reflexivity.
      + intros k0 x Hk0 Hx; destruct k0 as [|[|?]]; try lia.
        * exists (S (own_epoch st env_r)); split;
            [rewrite Dsl_o by (intros x1 Hx1 Heq; destruct (tr_slot_inj tp P Hwf 0 x 1 x1 (tr_raw_slot_lt_S tp P r x Hr Hx) (tr_raw_slot_lt_S tp P r x1 Hr Hx1) Heq); lia); rewrite (Csl_r x Hx), Hown_env2; reflexivity
            |rewrite K4env, K3env, Cown_env, Hown_env2; cbn [find fst]; rewrite (proj2 (Nat.eqb_neq _ _)) by (lia); rewrite Nat.eqb_refl; reflexivity].
        * exists (S (S (own_epoch st env_r))); split;
            [rewrite (Dsl_r x Hx), Cown_env, Hown_env2; reflexivity
            |rewrite K4env, Cown_env, Hown_env2; cbn [find fst]; rewrite Nat.eqb_refl; reflexivity].
      + intros s0 Hns0; rewrite Dsl_o by (exact (fun x => Hns0 1 x ltac:(lia))); rewrite Csl_o by (exact (fun x => Hns0 0 x ltac:(lia)));
          rewrite B6 by (try exact (Hns0 1 (tr_rawA_loc tp r) ltac:(lia) ltac:(unfold tr_raw_stage_slots; rewrite Hcl; cbn; auto));
                         try exact (Hns0 1 (tr_rawB_of_loc tp 1 r) ltac:(lia) ltac:(unfold tr_raw_stage_slots, tr_rawB_of_loc; rewrite Hcl; cbn; auto));
                         intro; exact (Hns0 0 (tr_rawB_of_loc tp 1 r) ltac:(lia) ltac:(unfold tr_raw_stage_slots, tr_rawB_of_loc; rewrite Hcl; cbn; auto)));
          rewrite A6 by (try exact (Hns0 0 (tr_rawA_loc tp r) ltac:(lia) ltac:(unfold tr_raw_stage_slots; rewrite Hcl; cbn; auto));
                         try exact (Hns0 0 (tr_rawB_of_loc tp 0 r) ltac:(lia) ltac:(unfold tr_raw_stage_slots, tr_rawB_of_loc; rewrite Hcl; cbn; auto));
                         intro; exact (Hns0 1 (tr_rawB_of_loc tp 0 r) ltac:(lia) ltac:(unfold tr_raw_stage_slots, tr_rawB_of_loc; rewrite Hcl; cbn; auto))); reflexivity.
      + intro q0; destruct (Nat.eqb_spec q0 env_r) as [->|Hne]; [rewrite Down_env, Cown_env, Hown_env2; lia|];
          rewrite (Downo q0 Hne), (Cowno q0 Hne); pose proof (Aown q0); pose proof (Bown q0); lia.
      + intros k0 c0 Hk0 Hc0;
          rewrite Downo, Cowno, Bowno, Aowno by (unfold env_r, tr_prod, tr_role, tr_n_roles_cta; lia); reflexivity.
    - (* 1-CTA: TMA complete CTA 0 *)
      assert (HNC1 : NC = 1) by (unfold NC, tr_n_ctas; rewrite Hcl; reflexivity).
      assert (Hps0_1 : forall s0, In s0 (mb_phase_slots mbf0_1) <-> exists x, In x (tr_raw_stage_slots tp r) /\ s0 = tr_slot tp 0 x).
      { intro s0; rewrite G0ps; unfold tr_raw_stage_slots, tr_rawB_of_loc; rewrite Hcl; cbn [Nat.eqb In]; split;
          [intros [-> | [-> | []]]; [exists (tr_rawA_loc tp r) | exists (tr_rawB0_loc tp r)]; split; auto
          |intros (x & [<- | [<- | []]] & ->); auto]. }
      assert (How0_1 : forall x, In x (tr_raw_stage_slots tp r) -> sl_owner (es_slots st1 (tr_slot tp 0 x)) = OwnerTma (tr_mfull tp 0 r) q).
      { intros x Hx; unfold tr_raw_stage_slots in Hx; rewrite Hcl in Hx; destruct Hx as [<- | [<- | []]]; [exact A7 | exact A8]. }
      destruct (tr_know_chunk_tma_complete 0 r q st1 ks1 p1 mbf0_1 ltac:(lia) Hr Hi1 Hks1 ltac:(congruence) Embf0_1
                  G0ia G0ph G0ar G0tx ltac:(unfold tr_full_tx; rewrite Hcl; lia) G0cp Hps0_1 How0_1)
        as (tr3 & st3 & ks3 & Hk3 & Hi3 & Hks3 & C1 & C2 & C3 & C4 & Cwq & Cowno & Cown_env & Cmbo & (mbf0_3 & Embf0_3 & M0ia & M0ph & M0ar & M0tx & M0is & M0cp & M0ps) & Csl_r & Csl_o & K3a & K3l & K3i & K3rf & K3f & K3px & K3mo & K3d0 & K3env).
      assert (Hown_env1 : own_epoch st1 env_r = own_epoch st env_r)
        by (rewrite Aowno by (unfold env_r, tr_prod, tr_role, tr_n_roles_cta; lia); reflexivity).
      exists (tr1 ++ tr3), st3, ks3, p1; split_and; try assumption; try congruence;
        try exact (wgmma_q_eq_trans st st1 st3 Cwq Awq).
      + eapply tr_ksched_trans; [exact Hk1 | exact Hk3].
      + intros k0 Hk0; replace k0 with 0 by lia; rewrite Hp1; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
      + intros q0 Hq0; rewrite Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hq0 0 ltac:(lia))); reflexivity.
      + intro s0; destruct (in_dec Nat.eq_dec s0 (map (tr_slot tp 0) (tr_raw_stage_slots tp r))) as [Hi0s | Hni0s];
          [apply in_map_iff in Hi0s as (x & <- & Hx); rewrite (Csl_r x Hx); discriminate|].
        rewrite Csl_o by (intros x Hx Heq; apply Hni0s; rewrite Heq; apply in_map; exact Hx).
        rewrite A6 by (try (intro Heq; apply Hni0s; rewrite Heq; apply in_map; unfold tr_raw_stage_slots, tr_rawB_of_loc; rewrite Hcl; cbn; auto); intro; discriminate).
        exact (Hnogen s0).
      + intros e v Hin; rewrite K3env, K1e in Hin; rewrite Cown_env in *;
          destruct Hin as [Heq | Hin]; [injection Heq as <- _; lia | rewrite Hown_env1; pose proof (Henvb e v Hin); lia].
      + intros e v Hf; rewrite K3env, K1e, Hown_env1; apply find_env_cons_old; [intros e0 v0 Hin; pose proof (Henvb e0 v0 Hin); lia | exact Hf].
      + intros q0 f; rewrite K3l; destruct (Nat.eqb_spec q0 (tr_prod 0)) as [->|Hne0]; [apply K1lm | rewrite K1lo by exact Hne0; lia].
      + intros k0 Hk0; replace k0 with 0 by lia; rewrite K3l; exact K1lme.
      + intros k0 r0 Hk0 Hr0; replace k0 with 0 by lia; destruct (Nat.eqb_spec r0 r) as [->|Hner];
          [rewrite Hrev_S; exists mbf0_3; split_and; assumption|].
        rewrite (rev_of_S_other SR g r0 ltac:(lia) Hr0 Hner);
          assert (Hne0 : tr_mfull tp 0 r0 <> tr_mfull tp 0 r) by (intro Heq; destruct (tr_mfull_inj tp P Hwf 0 r0 0 r Hr0 Hr Heq); contradiction);
          rewrite Cmbo, A10 by (try exact Hne0; intro; discriminate); exact (tlk_full_ph _ _ _ _ Hlk 0 r0 ltac:(lia) Hr0).
      + intros k0 Hk0; replace k0 with 0 by lia; rewrite K3d0; split_and;
          [destruct Hks3 as (_ & _ & _ & Hle3 & _); pose proof (know_le_count _ _ (FPhase (tr_mfull tp 0 r)) (Hle3 (tr_mfull tp 0 r))) as Hub;
           cbn [cur_bound] in Hub; unfold phase_of in Hub; rewrite Embf0_3, M0ph in Hub;
           rewrite K3d0, count_of_learn_same in Hub; rewrite count_of_learn_same; lia
          |eapply Nat.le_trans; [|apply count_of_learn_ge]; exact K1n0
          |intro; discriminate].
      + intros k0 r0 Hk0 Hr0; replace k0 with 0 by lia;
          assert (Hne0 : tr_mempty tp 0 r0 <> tr_mfull tp 0 r) by (apply tr_mempty_neq_mfull_rev; [exact Hr0 | exact Hr]);
          rewrite Cmbo, A10 by (try exact Hne0; intro; discriminate); destruct (K3mo _ Hne0) as [_ ->];
          rewrite K1d; split; reflexivity.
      + intros k0 x Hk0 Hx; replace k0 with 0 by lia; exists (S (own_epoch st env_r)); split;
          [rewrite (Csl_r x Hx), Hown_env1; reflexivity
          |rewrite K3env, Hown_env1; cbn [find fst]; rewrite Nat.eqb_refl; reflexivity].
      + intros s0 Hns0; rewrite Csl_o by (exact (fun x => Hns0 0 x ltac:(lia)));
          rewrite A6 by (try exact (Hns0 0 (tr_rawA_loc tp r) ltac:(lia) ltac:(unfold tr_raw_stage_slots; rewrite Hcl; cbn; auto));
                         try exact (Hns0 0 (tr_rawB_of_loc tp 0 r) ltac:(lia) ltac:(unfold tr_raw_stage_slots, tr_rawB_of_loc; rewrite Hcl; cbn; auto));
                         intro; discriminate); reflexivity.
      + intro q0; destruct (Nat.eqb_spec q0 env_r) as [->|Hne]; [rewrite Cown_env, Hown_env1; lia | rewrite (Cowno q0 Hne); exact (Aown q0)].
      + intros k0 c0 Hk0 Hc0; rewrite Cowno, Aowno by (unfold env_r, tr_prod, tr_role, tr_n_roles_cta; lia); reflexivity.
  Qed.

  (** Phase C of chunk [(t, ck)] + full chunk assembly: advances [tr_lock_inv t ck] -> [tr_lock_inv t (S ck)]. *)
  Lemma tr_know_chunk : forall t ck st ks p,
    t < T -> ck < C ->
    let g := t * C + ck in
    tr_inv tp P st p ->
    tr_lock_inv t ck st ks ->
    (forall k, k < NC -> p (tr_prod k) = tr_prod_from_chunk k g) ->
    (forall k c, k < NC -> c < 2 -> p (tr_role k c) = tr_cons_from_chunk k c t ck) ->
    (forall r, NC * tr_n_roles_cta <= r -> p r = []) ->
    exists tr st' ks' p',
      tr_ksched tp st ks p tr st' ks' p' /\
      tr_inv tp P st' p' /\
      tr_lock_inv t (S ck) st' ks' /\
      (forall k, k < NC -> p' (tr_prod k) = tr_prod_from_chunk k (S g)) /\
      (forall k c, k < NC -> c < 2 -> p' (tr_role k c) = tr_cons_from_chunk k c t (S ck)) /\
      (forall r, NC * tr_n_roles_cta <= r -> p' r = []).
  Proof.
    intros t ck st ks p Ht Hck g Hinv Hlk Hpp Hpc Hoob.
    pose proof tr_HSR_pos as HSR; pose proof tr_HOP_b as HOP; pose proof tr_HC_pos as HC.
    set (r := g mod SR); set (s := g mod OP); set (q := g / SR).
    assert (Hr : r < SR) by (unfold r; apply Nat.mod_upper_bound; lia).
    assert (Hs : s < OP) by (unfold s; apply Nat.mod_upper_bound; lia).
    assert (Hg_S : t * C + S ck = S g) by (unfold g; lia).
    assert (Hrev_r : rev_of SR (t * C + ck) r = q) by (unfold r, q, g; apply rev_of_at_mod; lia).
    assert (Hrev_S : rev_of SR (S g) r = S q) by (unfold r, q; rewrite rev_of_S_same by lia; rewrite rev_of_at_mod by lia; reflexivity).
    assert (Hck_ne_prev : ck = 0 \/ s <> (g - 1) mod OP).
    { destruct ck as [|ck']; [left; reflexivity|]; right; unfold s, g; apply mod_pred_neq; lia. }
    set (prev_q := if (ck =? 0) || tr_do_promo tp C (ck - 1) then [] else [(g - 1) mod OP]).
    assert (Hwq_ret_lt : forall stg, In stg (firstn (length (tr_expected_wq t ck) - 1) (tr_expected_wq t ck)) -> stg < OP).
    { intros stg Hin; unfold tr_expected_wq in Hin; destruct ((ck =? 0) || tr_do_promo tp C (ck - 1)); [destruct Hin|];
        destruct ((ck =? 1) || tr_do_promo tp C (ck - 2)); [destruct Hin|];
        cbn [length Nat.sub firstn In] in Hin; destruct Hin as [<- | []]; apply Nat.mod_upper_bound; lia. }
    assert (Hprev_q_lt : forall stg, In stg (prev_q ++ [s]) -> stg < OP).
    { intros stg Hin; unfold prev_q in Hin; destruct ((ck =? 0) || tr_do_promo tp C (ck - 1));
        cbn [app In] in Hin; [destruct Hin as [<- | []]; exact Hs | destruct Hin as [<- | [<- | []]]; [apply Nat.mod_upper_bound; lia | exact Hs]]. }
    assert (Hraw_ne_op_any : forall k0 r0 x k1 c1 stg1 x1, r0 < SR -> In x (tr_raw_stage_slots tp r0) ->
      c1 < 2 -> stg1 < OP -> In x1 (tr_op_wgmma_slots tp c1 stg1) -> tr_slot tp k0 x <> tr_slot tp k1 x1).
    { intros k0 r0 x k1 c1 stg1 x1 Hr0 Hx Hc1 Hstg1 Hx1 Heq;
        destruct (tr_slot_inj tp P Hwf k0 x k1 x1 (tr_raw_slot_lt_S tp P r0 x Hr0 Hx) (proj2 (tr_op_wgmma_slot_lt tp c1 stg1 x1 Hwf Hc1 Hstg1 Hx1)) Heq) as [_ El];
        pose proof (tr_raw_slot_bounds tp P r0 x Hr0 Hx); pose proof (tr_op_wgmma_slot_lt tp c1 stg1 x1 Hwf Hc1 Hstg1 Hx1); lia. }
    assert (Hop_loc_eq_stg : forall c0 s0 (isB : bool) c1 stg1 x1, c0 < 2 -> s0 < OP -> c1 < 2 -> stg1 < OP ->
      In x1 (tr_op_wgmma_slots tp c1 stg1) ->
      (if isB then tr_opB_loc tp c0 s0 else tr_opA_loc tp c0 s0) = x1 -> s0 = stg1).
    { intros c0 s0 isB c1 stg1 x1 Hc0 Hs0 Hc1 Hstg1 Hx1 El;
        unfold tr_op_wgmma_slots, tr_opA_loc, tr_opB_loc, tr_opA0_loc, tr_opA1_loc, tr_opB0_loc, tr_opB1_loc, tr_op_base in El, Hx1;
        destruct Hx1 as [<-|[<-|[<-|[]]]]; destruct isB; destruct c0 as [|[|?]]; destruct c1 as [|[|?]]; cbn in El; lia. }
    (* 1. Producers + TMA completions *)
    destruct (tr_know_chunk_prods_tmas t ck st ks p Ht Hck Hinv Hlk Hpp)
      as (tr1 & st1 & ks1 & p1 & Hk1 & Hi1 & Hks1 & Hp1_p & Hp1_o & A1 & A2 & A3 & A4 & A5 & A6 & A7 &
          K1a & K1i & K1rf & K1f & K1px & K1lm & K1lme & Afull & Adone_f & Aempty & Araw & Aslo & Aown & Aown_c & Awq1).
    fold g r q in Hp1_p, Afull, Adone_f, Araw, Aslo, K1lme.
    (* Helper tails for consumer chunk splitting *)
    set (c_mid := fun k c =>
      trp_cons_chunk_after_w1 P k c t ck ++
      [ActMbarTryWait (tr_role k c) (tr_mfull tp k r) (Nat.odd q) false] ++
      trp_cons_rd_pre P k c t ck ++ [ActGenericWrite (tr_role k c) (tr_slot tp k (tr_opA_loc tp c s))] ++
      trp_cons_rd_mid P k c t ck ++ [ActGenericWrite (tr_role k c) (tr_slot tp k (tr_opB_loc tp c s))] ++
      trp_cons_rd_post P k c t ck ++
      [ActFenceProxyAsync (tr_role k c) false; ActMbarArrive (tr_role k c) (tr_mempty tp k r) 1 false] ++
      (if tr_clustered tp then [ActMbarArriveWarps (tr_role k c) (tr_mempty tp (1 - k) r)] else [])).
    set (c_wg := fun k c =>
      [tr_bar1 k] ++ trp_cons_chunk_pre_wg P k c t ck ++ [ActWgmmaFence (tr_role k c)] ++
      trp_cons_chunk_iss P k c t ck ++ [ActWgmmaCommit (tr_role k c)] ++ trp_cons_chunk_post_wg P k c t ck ++
      (if tr_do_promo tp C ck then [ActWgmmaWait (tr_role k c) 0] ++ trp_cons_chunk_promo P k c t ck else []) ++
      tr_cons_from_chunk k c t (S ck)).
    assert (Hcf_split : forall k c, k < NC -> c < 2 ->
      p1 (tr_role k c) = trp_cons_chunk_pre P k c t ck ++ [ActWgmmaWait (tr_role k c) 1] ++
        (if negb (tr_split tp) then [tr_bar1 k] else []) ++ (c_mid k c ++ c_wg k c)).
    { intros k c Hk Hc; rewrite Hp1_o by (intros k0 Hk0; unfold tr_prod, tr_role, tr_n_roles_cta; lia);
        rewrite (Hpc k c Hk Hc); unfold tr_cons_from_chunk; replace (C - ck) with (S (C - S ck)) by lia;
        cbn [seq flat_map]; unfold tr_cons_chunk_acts, c_mid, c_wg; fold g r s q; rewrite <- ?app_assoc; reflexivity. }
    assert (Hwq_st1 : forall k c, k < NC -> c < 2 ->
      rs_wgmma_pending_smem (es_roles st1 (tr_role k c)) = [] /\
      Forall2 (fun grp stg =>
        Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp))
        (rs_wgmma_queue (es_roles st1 (tr_role k c))) (tr_expected_wq t ck)).
    { intros k c Hk Hc; destruct (Awq1 (tr_role k c)) as [X1 X2]; rewrite X1, X2;
        destruct (tlk_wq _ _ _ _ Hlk k c Hk Hc) as [Hpd Hqf]; split; [exact Hpd | exact (Hqf (or_introl Hck))]. }
    (* 2. Consumer pre + WgmmaWait 1 (+ optional bar1) across CTAs *)
    destruct (tr_know_chunk_cons_pre_cta 0 t ck st1 ks1 p1 (c_mid 0 0 ++ c_wg 0 0) (c_mid 0 1 ++ c_wg 0 1)
                ltac:(destruct tr_HNC; lia) Ht Hck Hi1 Hks1 A1 A2 A3
                (fun c Hc => Hwq_st1 0 c ltac:(destruct tr_HNC; lia) Hc)
                (Hcf_split 0 0 ltac:(destruct tr_HNC; lia) ltac:(lia)) (Hcf_split 0 1 ltac:(destruct tr_HNC; lia) ltac:(lia)))
      as (tr2a & st2a & ks2a & p2a & Hk2a & Hi2a & Hks2a & Hp2a_0 & Hp2a_1 & Hp2a_o & B1a & B2a & B3a & B4a & B5a & B6a & Bsloa & Brda & Bwqa & Bwqoa & K2aa & K2al & K2ad & K2an & K2ae & K2ai & K2arf & K2af & K2apx & Bown_a & Bowno_a).
    assert (Hpre_all : exists tr2 st2 ks2 p2,
      tr_ksched tp st1 ks1 p1 tr2 st2 ks2 p2 /\
      tr_inv tp P st2 p2 /\ ks_ok st2 ks2 /\
      (forall k, k < NC -> p2 (tr_prod k) = tr_prod_from_chunk k (S g)) /\
      (forall k c, k < NC -> c < 2 -> p2 (tr_role k c) = c_mid k c ++ c_wg k c) /\
      (forall r0, NC * tr_n_roles_cta <= r0 -> p2 r0 = []) /\
      es_n_roles st2 = NC * tr_n_roles_cta /\ es_n_slots st2 = NC * S_ /\
      es_role_threads st2 = tr_threads /\ es_mbars st2 = es_mbars st1 /\ es_unfenced st2 = [] /\
      (forall s0, sl_writer (es_slots st2 s0) = sl_writer (es_slots st1 s0) /\
                  sl_proxy (es_slots st2 s0) = sl_proxy (es_slots st1 s0)) /\
      (forall s0, (forall k c stg x, k < NC -> c < 2 ->
                     In stg (firstn (length (tr_expected_wq t ck) - 1) (tr_expected_wq t ck)) ->
                     In x (tr_op_wgmma_slots tp c stg) -> s0 <> tr_slot tp k x) ->
                  es_slots st2 s0 = es_slots st1 s0) /\
      (forall s0 rr re, In (rr, re) (sl_readers (es_slots st2 s0)) ->
        In (rr, re) (sl_readers (es_slots st1 s0)) \/
        (exists k c stg x, k < NC /\ c < 2 /\
          In stg (firstn (length (tr_expected_wq t ck) - 1) (tr_expected_wq t ck)) /\
          s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg) /\
          rr = tr_role k c /\ re <= own_epoch st2 rr /\
          (tr_split tp = false -> forall c2, c2 < 2 -> re <= count_of (kn_all ks2 (tr_role k c2)) (FAcc rr)))) /\
      (forall k c, k < NC -> c < 2 ->
        rs_wgmma_pending_smem (es_roles st2 (tr_role k c)) = [] /\
        Forall2 (fun grp stg =>
          Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp))
          (rs_wgmma_queue (es_roles st2 (tr_role k c))) prev_q) /\
      (forall q0 f, count_of (kn_all ks1 q0) f <= count_of (kn_all ks2 q0) f) /\
      (forall q0 f, count_of (kn_lead ks1 q0) f <= count_of (kn_lead ks2 q0) f) /\
      kn_done ks2 = kn_done ks1 /\ kn_now ks2 = kn_now ks1 /\ kn_env ks2 = kn_env ks1 /\
      kn_init ks2 = kn_init ks1 /\ kn_rf ks2 = kn_rf ks1 /\ kn_fence ks2 = kn_fence ks1 /\ kn_px ks2 = kn_px ks1 /\
      (forall q0, own_epoch st1 q0 <= own_epoch st2 q0) /\
      (forall k, k < NC -> own_epoch st2 (tr_prod k) = own_epoch st1 (tr_prod k)) /\
      own_epoch st2 env_r = own_epoch st1 env_r).
    { destruct tr_HNC as [HNC1 | HNC2].
      - exists tr2a, st2a, ks2a, p2a; split_and; try assumption; try congruence.
        + intros k Hk; replace k with 0 by lia; rewrite Hp2a_o by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact (Hp1_p 0 ltac:(lia)).
        + intros k c Hk Hc; replace k with 0 by lia; destruct c as [|[|?]]; [exact Hp2a_0 | exact Hp2a_1 | lia].
        + intros r0 Hr0; rewrite Hp2a_o, Hp1_o by (intros; unfold tr_prod, tr_role, tr_n_roles_cta in *; lia); exact (Hoob r0 Hr0).
        + intros s0 Hns; apply Bsloa; intros c stg x Hc Hstg Hx; exact (Hns 0 c stg x ltac:(lia) Hc Hstg Hx).
        + intros s0 rr re Hin; destruct (Brda s0 rr re Hin) as [H | (c & stg & x & Hc & Hstg & -> & Hx & -> & Hle & Hkn)];
            [left; exact H | right; exists 0, c, stg, x; split_and; try assumption; try lia; reflexivity].
        + intros k c Hk Hc; replace k with 0 by lia; exact (Bwqa c Hc).
        + intros k Hk; apply Bowno_a; unfold tr_prod, tr_role, tr_n_roles_cta; lia.
        + apply Bowno_a; unfold env_r, tr_role, tr_n_roles_cta; lia.
      - assert (Hp2a_10 : p2a (tr_role 1 0) = trp_cons_chunk_pre P 1 0 t ck ++ [ActWgmmaWait (tr_role 1 0) 1] ++ (if negb (tr_split tp) then [tr_bar1 1] else []) ++ (c_mid 1 0 ++ c_wg 1 0))
          by (rewrite Hp2a_o by (unfold tr_role, tr_n_roles_cta; lia); apply Hcf_split; lia).
        assert (Hp2a_11 : p2a (tr_role 1 1) = trp_cons_chunk_pre P 1 1 t ck ++ [ActWgmmaWait (tr_role 1 1) 1] ++ (if negb (tr_split tp) then [tr_bar1 1] else []) ++ (c_mid 1 1 ++ c_wg 1 1))
          by (rewrite Hp2a_o by (unfold tr_role, tr_n_roles_cta; lia); apply Hcf_split; lia).
        assert (Hwq_2a1 : forall c, c < 2 ->
          rs_wgmma_pending_smem (es_roles st2a (tr_role 1 c)) = [] /\
          Forall2 (fun grp stg =>
            Forall (fun s0 => exists x, s0 = tr_slot tp 1 x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp))
            (rs_wgmma_queue (es_roles st2a (tr_role 1 c))) (tr_expected_wq t ck)).
        { intros c Hc; destruct (Bwqoa (tr_role 1 c) ltac:(unfold tr_role, tr_n_roles_cta; lia) ltac:(unfold tr_role, tr_n_roles_cta; lia)) as [X1 X2];
            rewrite X1, X2; exact (Hwq_st1 1 c ltac:(lia) Hc). }
        destruct (tr_know_chunk_cons_pre_cta 1 t ck st2a ks2a p2a (c_mid 1 0 ++ c_wg 1 0) (c_mid 1 1 ++ c_wg 1 1)
                    ltac:(lia) Ht Hck Hi2a Hks2a ltac:(congruence) ltac:(congruence) ltac:(congruence) Hwq_2a1 Hp2a_10 Hp2a_11)
          as (tr2b & st2b & ks2b & p2b & Hk2b & Hi2b & Hks2b & Hp2b_0 & Hp2b_1 & Hp2b_o & B1b & B2b & B3b & B4b & B5b & B6b & Bslob & Brdb & Bwqb & Bwqob & K2ba & K2bl & K2bd & K2bn & K2be & K2bi & K2brf & K2bf & K2bpx & Bown_b & Bowno_b).
        exists (tr2a ++ tr2b), st2b, ks2b, p2b; split_and; try assumption; try congruence.
        + eapply tr_ksched_trans; [exact Hk2a | exact Hk2b].
        + intros k Hk; rewrite Hp2b_o, Hp2a_o by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact (Hp1_p k Hk).
        + intros k c Hk Hc; destruct k as [|[|?]]; try lia;
            [rewrite Hp2b_o by (unfold tr_role, tr_n_roles_cta; lia); destruct c as [|[|?]]; [exact Hp2a_0 | exact Hp2a_1 | lia]
            |destruct c as [|[|?]]; [exact Hp2b_0 | exact Hp2b_1 | lia]].
        + intros r0 Hr0; rewrite Hp2b_o, Hp2a_o, Hp1_o by (intros; unfold tr_prod, tr_role, tr_n_roles_cta in *; lia); exact (Hoob r0 Hr0).
        + intro s0; destruct (B6b s0) as (X1 & X3); destruct (B6a s0) as (Y1 & Y3); split; congruence.
        + intros s0 Hns; rewrite (Bslob s0 (fun c stg x Hc => Hns 1 c stg x ltac:(lia) Hc)), (Bsloa s0 (fun c stg x Hc => Hns 0 c stg x ltac:(lia) Hc)); reflexivity.
        + intros s0 rr re Hin; destruct (Brdb s0 rr re Hin) as [H2a | (c & stg & x & Hc & Hstg & -> & Hx & -> & Hle & Hkn)];
            [|right; exists 1, c, stg, x; split_and; try assumption; try lia; reflexivity].
          destruct (Brda s0 rr re H2a) as [H1 | (c & stg & x & Hc & Hstg & -> & Hx & -> & Hle & Hkn)];
            [left; exact H1 | right; exists 0, c, stg, x; split_and; try assumption; try lia; try reflexivity].
          * pose proof (Bown_b (tr_role 0 c)); lia.
          * intros Hsp c2 Hc2; eapply Nat.le_trans; [exact (Hkn Hsp c2 Hc2) | apply K2ba].
        + intros k c Hk Hc; destruct k as [|[|?]]; try lia;
            [destruct (Bwqob (tr_role 0 c) ltac:(unfold tr_role, tr_n_roles_cta; lia) ltac:(unfold tr_role, tr_n_roles_cta; lia)) as [X1 X2];
             rewrite X1, X2; exact (Bwqa c Hc)
            |exact (Bwqb c Hc)].
        + intros q0 f; eapply Nat.le_trans; [apply K2aa | apply K2ba].
        + intros q0 f; eapply Nat.le_trans; [apply K2al | apply K2bl].
        + intro q0; pose proof (Bown_a q0); pose proof (Bown_b q0); lia.
        + intros k Hk; rewrite Bowno_b, Bowno_a by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); reflexivity.
        + rewrite Bowno_b, Bowno_a by (unfold env_r, tr_role, tr_n_roles_cta; lia); reflexivity. }
    destruct Hpre_all as (tr2 & st2 & ks2 & p2 & Hk2 & Hi2 & Hks2 & Hp2_p & Hp2_c & Hp2_oob & B1 & B2 & B3 & B4 & B5 & B6 & Bslo & Brd & Bwq & K2a & K2l & K2d & K2n & K2e & K2i & K2rf & K2f & K2px & Bown & Bown_p & Bown_env).
    (* Helper: operand slots of stage s are writable by consumer (k, c) in st2/ks2 *)
    assert (Hop_ok2 : forall k c (isB : bool), k < NC -> c < 2 ->
      let s0 := tr_slot tp k (if isB then tr_opB_loc tp c s else tr_opA_loc tp c s) in
      knows_writer st2 ks2 (kn_all ks2 (tr_role k c)) s0 = true /\
      knows_readers st2 (kn_all ks2 (tr_role k c)) s0 = true).
    { intros k c isB Hk Hc s0.
      assert (Hsl1 : es_slots st1 s0 = es_slots st s0).
      { apply Aslo; intros k0 x Hk0 Hx Heq; unfold s0 in Heq;
          destruct (tr_slot_inj tp P Hwf k _ k0 x (tr_op_slot_lt_S tp P c s isB Hc Hs) (tr_raw_slot_lt_S tp P r x Hr Hx) Heq) as [_ El];
          pose proof (tr_op_slot_bounds tp P c s isB Hc Hs); pose proof (tr_raw_slot_bounds tp P r x Hr Hx); cbv zeta in *; destruct isB; lia. }
      destruct (tlk_op_slot _ _ _ _ Hlk k c s isB Hk Hc Hs) as [Ow Or]; fold s0 in Ow, Or; split.
      - unfold knows_writer, role_env; rewrite B1, (proj1 (B6 s0)), Hsl1; destruct (sl_writer (es_slots st s0)) as [[wr we]|] eqn:Ewr; [|reflexivity].
        destruct (Ow wr we Ewr) as [-> Hwe]; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia);
          unfold knows; apply Nat.leb_le; eapply Nat.le_trans; [exact (Hwe c Hc) | rewrite <- K1a; apply K2a].
      - unfold knows_readers; apply forallb_forall; intros [rr re] Hin; cbn [fst snd].
        destruct (Brd s0 rr re Hin) as [Hin1 | (k1 & c1 & stg1 & x1 & Hk1_ & Hc1 & Hstg1 & Heqs & Hx1 & -> & _ & Hkn_pre)].
        + rewrite Hsl1 in Hin1; destruct (Or rr re Hin1) as (c' & Hc' & -> & _ & Hkn); unfold knows; apply Nat.leb_le;
            eapply Nat.le_trans; [exact (Hkn (or_intror (conj Hck eq_refl)) c Hc) | rewrite <- K1a; apply K2a].
        + pose proof (Hwq_ret_lt stg1 Hstg1) as Hstg1_lt.
          unfold s0 in Heqs; destruct (tr_slot_inj tp P Hwf k _ k1 x1 (tr_op_slot_lt_S tp P c s isB Hc Hs) (proj2 (tr_op_wgmma_slot_lt tp c1 stg1 x1 Hwf Hc1 Hstg1_lt Hx1)) Heqs) as [<- El].
          assert (Hstg_eq : s = stg1) by (exact (Hop_loc_eq_stg c s isB c1 stg1 x1 Hc Hs Hc1 Hstg1_lt Hx1 El)).
          destruct (tr_split tp) eqn:Hsp.
          * exfalso; unfold tr_expected_wq in Hstg1;
              destruct ((ck =? 0) || tr_do_promo tp C (ck - 1)) eqn:E0; [destruct Hstg1|];
              destruct ((ck =? 1) || tr_do_promo tp C (ck - 2)) eqn:E1; [destruct Hstg1|];
              cbn [length Nat.sub firstn In] in Hstg1; destruct Hstg1 as [Estg | []].
            assert (Hck2 : 2 <= ck) by (destruct ck as [|[|?]]; cbn in E0, E1; try discriminate; lia).
            assert (HOP3 : OP = 3) by (unfold OP; rewrite (tr_HOP tp Hwf), Hsp; reflexivity).
            apply (mod3_sub2_neq g ltac:(unfold g; lia)); rewrite <- HOP3; unfold s, g in *; congruence.
          * unfold knows; apply Nat.leb_le; exact (Hkn_pre eq_refl c Hc). }
    (* Helper: raw slot writer in st2/ks2 *)
    assert (Hraw2 : forall k x, k < NC -> In x (tr_raw_stage_slots tp r) ->
      exists e, sl_writer (es_slots st2 (tr_slot tp k x)) = Some (env_r, e) /\
                sl_readers (es_slots st2 (tr_slot tp k x)) = [] /\
                find (fun z => fst z =? e) (kn_env ks2) = Some (e, (tr_mfull tp k r, S q))).
    { intros k x Hk Hx; destruct (Araw k x Hk Hx) as (e & Esl & Ef);
        rewrite (Bslo (tr_slot tp k x) (fun k1 c1 stg1 x1 _ Hc1 Hstg1 Hx1 => Hraw_ne_op_any k r x k1 c1 stg1 x1 Hr Hx Hc1 (Hwq_ret_lt stg1 Hstg1) Hx1)), Esl;
        exists e; rewrite K2e; split_and; try reflexivity; exact Ef. }
    assert (Hnogen2 : forall s0, sl_proxy (es_slots st2 s0) <> VisGeneric)
      by (intro s0; rewrite (proj2 (B6 s0)); exact (A5 s0)).
    assert (Hkm2 : forall q0 k0 r0, q0 < NC * tr_n_roles_cta -> k0 < NC -> r0 < SR ->
      knows_mbar ks2 (kn_all ks2 q0) (tr_mfull tp k0 r0) = true /\ knows_mbar ks2 (kn_all ks2 q0) (tr_mempty tp k0 r0) = true).
    { intros q0 k0 r0 Hq0 Hk0 Hr0; destruct (tlk_all_mbar _ _ _ _ Hlk q0 Hq0 k0 r0 Hk0 Hr0) as (X1 & X2 & _); split;
        (eapply knows_mbar_mono; [rewrite K2i, K1i; reflexivity | | eassumption]; intro f; rewrite <- K1a; apply K2a). }
    assert (Hdisj_op : forall k1 c1 (isB1 : bool) k2 c2 (isB2 : bool),
      k1 < NC -> c1 < 2 -> k2 < NC -> c2 < 2 -> (k1 <> k2 \/ c1 <> c2 \/ isB1 <> isB2) ->
      tr_slot tp k1 (if isB1 then tr_opB_loc tp c1 s else tr_opA_loc tp c1 s) <>
      tr_slot tp k2 (if isB2 then tr_opB_loc tp c2 s else tr_opA_loc tp c2 s)).
    { intros k1 c1 isB1 k2 c2 isB2 Hk1_ Hc1 Hk2_ Hc2 Hdiff Heq.
      destruct (tr_slot_inj tp P Hwf k1 _ k2 _ (tr_op_slot_lt_S tp P c1 s isB1 Hc1 Hs) (tr_op_slot_lt_S tp P c2 s isB2 Hc2 Hs) Heq) as [Ek El];
        unfold tr_opA_loc, tr_opB_loc, tr_opA0_loc, tr_opA1_loc, tr_opB0_loc, tr_opB1_loc, tr_op_base in El;
        destruct isB1, isB2; destruct c1 as [|[|?]], c2 as [|[|?]]; cbn in El; lia. }
    assert (Hdisj_op_raw : forall k1 c1 (isB1 : bool) k2 x,
      k1 < NC -> c1 < 2 -> k2 < NC -> In x (tr_raw_stage_slots tp r) ->
      tr_slot tp k1 (if isB1 then tr_opB_loc tp c1 s else tr_opA_loc tp c1 s) <> tr_slot tp k2 x).
    { intros k1 c1 isB1 k2 x Hk1_ Hc1 Hk2_ Hx Heq;
        destruct (tr_slot_inj tp P Hwf k1 _ k2 x (tr_op_slot_lt_S tp P c1 s isB1 Hc1 Hs) (tr_raw_slot_lt_S tp P r x Hr Hx) Heq) as [_ El];
        pose proof (tr_op_slot_bounds tp P c1 s isB1 Hc1 Hs); pose proof (tr_raw_slot_bounds tp P r x Hr Hx); cbv zeta in *; destruct isB1; lia. }
    (* 3. Run tr_know_chunk_cons_round_one for all consumers: (0,0), (0,1), and if clustered (1,0), (1,1)! *)
    (* Helper to verify mempty k r knowledge after all consumers finish *)
    assert (Hround_all : exists tr3 st3 ks3 p3,
      tr_ksched tp st2 ks2 p2 tr3 st3 ks3 p3 /\
      tr_inv tp P st3 p3 /\ ks_ok st3 ks3 /\
      (forall k, k < NC -> p3 (tr_prod k) = tr_prod_from_chunk k (S g)) /\
      (forall k c, k < NC -> c < 2 -> p3 (tr_role k c) = c_wg k c) /\
      (forall r0, NC * tr_n_roles_cta <= r0 -> p3 r0 = []) /\
      es_n_roles st3 = NC * tr_n_roles_cta /\ es_n_slots st3 = NC * S_ /\
      es_role_threads st3 = tr_threads /\ es_unfenced st3 = [] /\
      (forall s0, sl_proxy (es_slots st3 s0) <> VisGeneric) /\
      (forall e v, In (e, v) (kn_env ks3) -> e <= own_epoch st3 env_r) /\
      (forall e v, find (fun z => fst z =? e) (kn_env ks2) = Some (e, v) -> find (fun z => fst z =? e) (kn_env ks3) = Some (e, v)) /\
      kn_init ks3 = kn_init ks /\
      (forall q0 f, count_of (kn_all ks2 q0) f <= count_of (kn_all ks3 q0) f) /\
      (forall q0 f, count_of (kn_lead ks2 q0) f <= count_of (kn_lead ks3 q0) f) /\
      (forall k c, k < NC -> c < 2 -> S q <= count_of (kn_all ks3 (tr_role k c)) (FPhase (tr_mfull tp k r))) /\
      (forall k r0, k < NC -> r0 < SR -> es_mbars st3 (tr_mfull tp k r0) = es_mbars st2 (tr_mfull tp k r0)) /\
      (forall k r0, k < NC -> r0 < SR -> r0 <> r ->
        es_mbars st3 (tr_mempty tp k r0) = es_mbars st2 (tr_mempty tp k r0) /\
        kn_done ks3 (tr_mempty tp k r0) = kn_done ks2 (tr_mempty tp k r0)) /\
      (forall k, k < NC ->
        exists mbe', es_mbars st3 (tr_mempty tp k r) = Some mbe' /\
          mb_init_arrivals mbe' = tr_empty_arrivals tp /\ mb_phase mbe' = S q /\
          mb_arrived mbe' = 0 /\ mb_pending_tx mbe' = 0 /\ mb_issued_tmas mbe' = 0 /\
          mb_completed_tmas mbe' = 0 /\ mb_phase_slots mbe' = [] /\
          count_of (kn_done ks3 (tr_mempty tp k r)) (FPhase (tr_mempty tp k r)) = S q /\
          count_of (kn_done ks3 (tr_mempty tp k r)) (FPhase (tr_mfull tp k r)) = S q /\
          (tr_clustered tp = true -> count_of (kn_done ks3 (tr_mempty tp k r)) (FPhase (tr_mfull tp (1 - k) r)) = S q) /\
          (forall x, In x (tr_raw_stage_slots tp r) ->
            knows_readers st3 (kn_done ks3 (tr_mempty tp k r)) (tr_slot tp k x) = true /\
            knows_read_fences ks3 (kn_done ks3 (tr_mempty tp k r)) (tr_slot tp k x) = true) /\
          (tr_clustered tp = true -> forall x, In x (tr_raw_stage_slots tp r) ->
            knows_readers st3 (kn_done ks3 (tr_mempty tp k r)) (tr_slot tp (1 - k) x) = true /\
            knows_read_fences ks3 (kn_done ks3 (tr_mempty tp k r)) (tr_slot tp (1 - k) x) = true)) /\
      (* op slots of stage s written & fenced by (k, c); all other op slots untouched *)
      (forall k c (isB : bool), k < NC -> c < 2 ->
        let ls := if isB then tr_opB_loc tp c s else tr_opA_loc tp c s in
        (exists we, sl_writer (es_slots st3 (tr_slot tp k ls)) = Some (tr_role k c, we) /\ we <= own_epoch st3 (tr_role k c)) /\
        sl_readers (es_slots st3 (tr_slot tp k ls)) = [] /\
        (exists fn, kn_px ks3 (tr_slot tp k ls) = Some (tr_role k c, fn) /\ fn <= kn_fence ks3 (tr_role k c))) /\
      (forall k c s0 (isB : bool), k < NC -> c < 2 -> s0 < OP -> s0 <> s ->
        let ls := if isB then tr_opB_loc tp c s0 else tr_opA_loc tp c s0 in
        es_slots st3 (tr_slot tp k ls) = es_slots st2 (tr_slot tp k ls)) /\
      (* raw slots of stage r writer preserved; other stages untouched *)
      (forall k x, k < NC -> In x (tr_raw_stage_slots tp r) ->
        sl_writer (es_slots st3 (tr_slot tp k x)) = sl_writer (es_slots st2 (tr_slot tp k x))) /\
      (forall k r0 x, k < NC -> r0 < SR -> r0 <> r -> In x (tr_raw_stage_slots tp r0) ->
        es_slots st3 (tr_slot tp k x) = es_slots st2 (tr_slot tp k x) /\
        kn_rf ks3 (tr_slot tp k x) = kn_rf ks2 (tr_slot tp k x)) /\
      (forall q0, kn_fence ks2 q0 <= kn_fence ks3 q0) /\
      (forall k x f0 n0, k < NC -> In x (tr_raw_stage_slots tp r) ->
        In (f0, n0) (kn_rf ks3 (tr_slot tp k x)) ->
        exists c0, c0 < 2 /\ f0 = FFence (tr_role k c0) /\ n0 <= kn_fence ks3 (tr_role k c0)) /\
      (forall q0, own_epoch st2 q0 <= own_epoch st3 q0) /\
      wgmma_q_eq st3 st2).
    { (* Extract initial mempty records for CTA 0 (and CTA 1 if clustered) *)
      destruct (tlk_empty_ph _ _ _ _ Hlk 0 r ltac:(destruct tr_HNC; lia) Hr) as (mbe0 & Embe0 & E0ia & E0ph & E0ar & E0tx & E0is & E0cp & E0ps & _); rewrite Hrev_r in E0ph.
      assert (Embe0_2 : es_mbars st2 (tr_mempty tp 0 r) = Some mbe0)
        by (rewrite B4, (proj1 (Aempty 0 r ltac:(destruct tr_HNC; lia) Hr)); exact Embe0).
      destruct (Afull 0 r ltac:(destruct tr_HNC; lia) Hr) as (mbf0 & Embf0 & _ & F0ph & _); rewrite Hrev_S in F0ph.
      assert (Embf0_2 : es_mbars st2 (tr_mfull tp 0 r) = Some mbf0) by (rewrite B4; exact Embf0).
      (* Run (0, 0) *)
      assert (Hmbep_0 : tr_clustered tp = true -> exists mbe_p, es_mbars st2 (tr_mempty tp (1 - 0) r) = Some mbe_p /\
        mb_init_arrivals mbe_p = tr_empty_arrivals tp /\ mb_phase mbe_p = q /\ mb_pending_tx mbe_p = 0 /\
        mb_issued_tmas mbe_p = 0 /\ mb_completed_tmas mbe_p = 0 /\ mb_phase_slots mbe_p = [] /\ mb_arrived mbe_p + 4 <= tr_empty_arrivals tp).
      { intro Hcl; destruct (tlk_empty_ph _ _ _ _ Hlk 1 r ltac:(unfold NC, tr_n_ctas; rewrite Hcl; lia) Hr) as (mbe1 & Embe1 & E1ia & E1ph & E1ar & E1tx & E1is & E1cp & E1ps & _);
          rewrite Hrev_r in E1ph; exists mbe1; cbn [Nat.sub]; rewrite B4, (proj1 (Aempty 1 r ltac:(unfold NC, tr_n_ctas; rewrite Hcl; lia) Hr));
          split_and; try assumption; unfold tr_empty_arrivals; rewrite Hcl; lia. }
      destruct (tr_know_chunk_cons_round_one 0 0 t ck st2 ks2 p2 (c_wg 0 0) ltac:(destruct tr_HNC; lia) ltac:(lia) Ht Hck
                  Hi2 Hks2 B1 B2 B3 B5 ltac:(intros e v Hin; rewrite K2e in Hin; rewrite Bown_env; exact (A6 e v Hin))
                  (fun k0 r0 Hk0 Hr0 => Hkm2 (tr_role 0 0) k0 r0 ltac:(unfold tr_role, tr_n_roles_cta; destruct tr_HNC; lia) Hk0 Hr0)
                  ltac:(fold g; fold r s q; eapply Nat.le_trans; [rewrite <- Hrev_r; exact (tlk_cons_know _ _ _ _ Hlk 0 0 r ltac:(destruct tr_HNC; lia) ltac:(lia) Hr) | rewrite <- K1a; apply K2a])
                  (ex_intro _ mbf0 (conj Embf0_2 F0ph))
                  ltac:(rewrite K2d; exact (proj1 (Adone_f 0 ltac:(destruct tr_HNC; lia))))
                  ltac:(rewrite K2d; exact (proj1 (proj2 (Adone_f 0 ltac:(destruct tr_HNC; lia)))))
                  ltac:(intro Hcl; rewrite K2d; exact (proj2 (proj2 (Adone_f 0 ltac:(destruct tr_HNC; lia))) Hcl))
                  ltac:(exists mbe0; split_and; try assumption; unfold tr_empty_arrivals; destruct (tr_clustered tp); lia)
                  Hmbep_0 (fun x Hx => let '(ex_intro _ e (conj Hw (conj _ Hf))) := Hraw2 0 x ltac:(destruct tr_HNC; lia) Hx in ex_intro _ e (conj Hw Hf))
                  (proj1 (Hop_ok2 0 0 false ltac:(destruct tr_HNC; lia) ltac:(lia))) (proj2 (Hop_ok2 0 0 false ltac:(destruct tr_HNC; lia) ltac:(lia)))
                  (proj1 (Hop_ok2 0 0 true ltac:(destruct tr_HNC; lia) ltac:(lia))) (proj2 (Hop_ok2 0 0 true ltac:(destruct tr_HNC; lia) ltac:(lia)))
                  (fun s0 Hpx _ => Hnogen2 s0 Hpx) (fun s0 _ _ Hpx => match Hnogen2 s0 Hpx with end)
                  ltac:(rewrite (Hp2_c 0 0 ltac:(destruct tr_HNC; lia) ltac:(lia)); unfold c_mid; rewrite <- ?app_assoc; reflexivity))
        as (trR0 & stR0 & ksR0 & pR0 & ep00 & fn00 & HkR0 & HiR0 & HksR0 & HpR0 & R0nr & R0ns & R0th & R0uf & R0wq & R0own & R0owno & R0ep & R0fn_le & R0fn & R0fno &
            R0wA & R0rA & R0pA & R0pxA & R0wB & R0rB & R0pB & R0pxB & R0pxo & R0raw & R0oth & R0ki & R0ko & R0ka & R0kl & R0kmf & R0envb & R0envf & R0mbo & R0me0 & R0me1).
      fold g in R0wA, R0rA, R0pA, R0pxA, R0wB, R0rB, R0pB, R0pxB, R0pxo, R0raw, R0oth, R0kmf, R0mbo, R0me0, R0me1;
      fold r s q in R0wA, R0rA, R0pA, R0pxA, R0wB, R0rB, R0pB, R0pxB, R0pxo, R0raw, R0oth, R0kmf, R0mbo, R0me0, R0me1.
      (* Note: after (0,0), mempty 0 r has arrived = 128 < tr_empty_arrivals tp *)
      destruct (proj1 (R0me0 mbe0 Embe0_2) ltac:(unfold tr_empty_arrivals; destruct (tr_clustered tp); lia))
        as ((mbe0_1 & Embe0_R0 & M01ia & M01ph & M01ar & M01tx & M01is & M01cp & M01ps) & R0d0 & R0n0m & R0n0a & R0n0f & R0n0mf).
      assert (HnogenR0 : forall s0, sl_proxy (es_slots stR0 s0) <> VisGeneric).
      { intro s0; destruct (Nat.eq_dec s0 (tr_slot tp 0 (tr_opA_loc tp 0 s))) as [->|HnA]; [rewrite R0pA; discriminate|];
          destruct (Nat.eq_dec s0 (tr_slot tp 0 (tr_opB_loc tp 0 s))) as [->|HnB]; [rewrite R0pB; discriminate|];
          destruct (in_dec Nat.eq_dec s0 (map (tr_slot tp 0) (tr_raw_stage_slots tp r))) as [Hin|Hni];
          [apply in_map_iff in Hin as (x & <- & Hx); rewrite (proj1 (proj2 (R0raw x Hx))); exact (Hnogen2 _)
          |rewrite (proj1 (R0oth s0 HnA HnB (fun x Hx Heq => Hni (eq_ind_r (fun z => In z _) (in_map _ _ _ Hx) Heq)))); exact (Hnogen2 s0)]. }
      (* Run (0, 1) *)
      assert (Hr01_ne : tr_role 0 1 <> tr_role 0 0) by (unfold tr_role, tr_n_roles_cta; lia).
      assert (Hmbep_01 : tr_clustered tp = true -> exists mbe_p, es_mbars stR0 (tr_mempty tp (1 - 0) r) = Some mbe_p /\
        mb_init_arrivals mbe_p = tr_empty_arrivals tp /\ mb_phase mbe_p = q /\ mb_pending_tx mbe_p = 0 /\
        mb_issued_tmas mbe_p = 0 /\ mb_completed_tmas mbe_p = 0 /\ mb_phase_slots mbe_p = [] /\ mb_arrived mbe_p + 4 <= tr_empty_arrivals tp).
      { intro Hcl; destruct (Hmbep_0 Hcl) as (mbe1 & Embe1 & _ & _ & _ & _ & _ & _ & _);
          destruct (tlk_empty_ph _ _ _ _ Hlk 1 r ltac:(unfold NC, tr_n_ctas; rewrite Hcl; lia) Hr) as (mbe1' & Embe1' & _ & _ & E1ar & _);
          cbn [Nat.sub] in Embe1; rewrite B4, (proj1 (Aempty 1 r ltac:(unfold NC, tr_n_ctas; rewrite Hcl; lia) Hr)) in Embe1; rewrite Embe1' in Embe1; injection Embe1 as <-;
          destruct (proj1 (R0me1 Hcl mbe1' ltac:(cbn [Nat.sub]; rewrite B4, (proj1 (Aempty 1 r ltac:(unfold NC, tr_n_ctas; rewrite Hcl; lia) Hr)); exact Embe1')) ltac:(unfold tr_empty_arrivals; rewrite Hcl; lia))
            as ((mbe1_1 & Em1 & X1 & X2 & X3 & X4 & X5 & X6 & X7) & _); exists mbe1_1; split_and; try assumption; unfold tr_empty_arrivals; rewrite Hcl; lia. }
      assert (Hsl_op01_R0 : forall (isB : bool), es_slots stR0 (tr_slot tp 0 (if isB then tr_opB_loc tp 1 s else tr_opA_loc tp 1 s)) = es_slots st2 (tr_slot tp 0 (if isB then tr_opB_loc tp 1 s else tr_opA_loc tp 1 s)))
        by (intro isB; apply (proj1 (R0oth _ (Hdisj_op 0 1 isB 0 0 false ltac:(destruct tr_HNC; lia) ltac:(lia) ltac:(destruct tr_HNC; lia) ltac:(lia) ltac:(right; left; lia))
                                            (Hdisj_op 0 1 isB 0 0 true ltac:(destruct tr_HNC; lia) ltac:(lia) ltac:(destruct tr_HNC; lia) ltac:(lia) ltac:(right; left; lia))
                                            (fun x Hx => Hdisj_op_raw 0 1 isB 0 x ltac:(destruct tr_HNC; lia) ltac:(lia) ltac:(destruct tr_HNC; lia) Hx)))).
      assert (Hdf0_R0 : kn_done ksR0 (tr_mfull tp 0 r) = kn_done ks2 (tr_mfull tp 0 r)).
      { apply (proj2 (proj2 (R0mbo (tr_mfull tp 0 r) (tr_mfull_neq_mempty tp P Hwf 0 r 0 r Hr Hr) (fun _ => tr_mfull_neq_mempty tp P Hwf 0 r 1 r Hr Hr)))). }
      assert (Embf0_R0 : es_mbars stR0 (tr_mfull tp 0 r) = Some mbf0).
      { rewrite (proj1 (R0mbo (tr_mfull tp 0 r) (tr_mfull_neq_mempty tp P Hwf 0 r 0 r Hr Hr) (fun _ => tr_mfull_neq_mempty tp P Hwf 0 r 1 r Hr Hr))); exact Embf0_2. }
      destruct (tr_know_chunk_cons_round_one 0 1 t ck stR0 ksR0 pR0 (c_wg 0 1) ltac:(destruct tr_HNC; lia) ltac:(lia) Ht Hck
                  HiR0 HksR0 ltac:(congruence) ltac:(congruence) ltac:(congruence) R0uf R0envb
                  (fun k0 r0 Hk0 Hr0 => let '(conj X Y) := Hkm2 (tr_role 0 1) k0 r0 ltac:(unfold tr_role, tr_n_roles_cta; destruct tr_HNC; lia) Hk0 Hr0 in
                    conj (knows_mbar_mono ks2 ksR0 _ _ _ (f_equal (fun h => h _) R0ki) (fun f => eq_ind_r (fun k => count_of (kn_all ks2 (tr_role 0 1)) f <= count_of k f) (Nat.le_refl _) (proj1 (R0ko _ Hr01_ne))) X)
                         (knows_mbar_mono ks2 ksR0 _ _ _ (f_equal (fun h => h _) R0ki) (fun f => eq_ind_r (fun k => count_of (kn_all ks2 (tr_role 0 1)) f <= count_of k f) (Nat.le_refl _) (proj1 (R0ko _ Hr01_ne))) Y))
                  ltac:(fold g; fold r s q; rewrite (proj1 (R0ko _ Hr01_ne)); eapply Nat.le_trans; [rewrite <- Hrev_r; exact (tlk_cons_know _ _ _ _ Hlk 0 1 r ltac:(destruct tr_HNC; lia) ltac:(lia) Hr) | rewrite <- K1a; apply K2a])
                  (ex_intro _ mbf0 (conj Embf0_R0 F0ph))
                  ltac:(fold g; fold r s q; rewrite Hdf0_R0, K2d; exact (proj1 (Adone_f 0 ltac:(destruct tr_HNC; lia))))
                  ltac:(fold g; fold r s q; rewrite Hdf0_R0, K2d; exact (proj1 (proj2 (Adone_f 0 ltac:(destruct tr_HNC; lia)))))
                  ltac:(fold g; fold r s q; intro Hcl; rewrite Hdf0_R0, K2d; exact (proj2 (proj2 (Adone_f 0 ltac:(destruct tr_HNC; lia))) Hcl))
                  ltac:(fold g; fold r s q; exists mbe0_1; split_and; try assumption; unfold tr_empty_arrivals; destruct (tr_clustered tp); lia)
                  Hmbep_01
                  (fun x Hx => let '(ex_intro _ e (conj Hw (conj _ Hf))) := Hraw2 0 x ltac:(destruct tr_HNC; lia) Hx in
                    ex_intro _ e (conj (eq_trans (proj1 (R0raw x Hx)) Hw) (R0envf e _ Hf)))
                  ltac:(fold g; fold r s q; unfold knows_writer, role_env; rewrite R0nr, (Hsl_op01_R0 false), (proj1 (R0ko _ Hr01_ne)); exact (knows_writer_env_mono st2 ks2 ksR0 _ _ _ eq_refl (fun _ => Nat.le_refl _) R0envf (proj1 (Hop_ok2 0 1 false ltac:(destruct tr_HNC; lia) ltac:(lia)))))
                  ltac:(fold g; fold r s q; unfold knows_readers; rewrite (Hsl_op01_R0 false), (proj1 (R0ko _ Hr01_ne)); exact (proj2 (Hop_ok2 0 1 false ltac:(destruct tr_HNC; lia) ltac:(lia))))
                  ltac:(fold g; fold r s q; unfold knows_writer, role_env; rewrite R0nr, (Hsl_op01_R0 true), (proj1 (R0ko _ Hr01_ne)); exact (knows_writer_env_mono st2 ks2 ksR0 _ _ _ eq_refl (fun _ => Nat.le_refl _) R0envf (proj1 (Hop_ok2 0 1 true ltac:(destruct tr_HNC; lia) ltac:(lia)))))
                  ltac:(fold g; fold r s q; unfold knows_readers; rewrite (Hsl_op01_R0 true), (proj1 (R0ko _ Hr01_ne)); exact (proj2 (Hop_ok2 0 1 true ltac:(destruct tr_HNC; lia) ltac:(lia))))
                  (fun s0 Hpx _ => HnogenR0 s0 Hpx) (fun s0 _ _ Hpx => match HnogenR0 s0 Hpx with end)
                  ltac:(rewrite HpR0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hr01_ne); rewrite (Hp2_c 0 1 ltac:(destruct tr_HNC; lia) ltac:(lia)); unfold c_mid; rewrite <- ?app_assoc; reflexivity))
        as (trR1 & stR1 & ksR1 & pR1 & ep01 & fn01 & HkR1 & HiR1 & HksR1 & HpR1 & R1nr & R1ns & R1th & R1uf & R1wq & R1own & R1owno & R1ep & R1fn_le & R1fn & R1fno &
            R1wA & R1rA & R1pA & R1pxA & R1wB & R1rB & R1pB & R1pxB & R1pxo & R1raw & R1oth & R1ki & R1ko & R1ka & R1kl & R1kmf & R1envb & R1envf & R1mbo & R1me0 & R1me1).
      fold g in R1wA, R1rA, R1pA, R1pxA, R1wB, R1rB, R1pB, R1pxB, R1pxo, R1raw, R1oth, R1kmf, R1mbo, R1me0, R1me1;
      fold r s q in R1wA, R1rA, R1pA, R1pxA, R1wB, R1rB, R1pB, R1pxB, R1pxo, R1raw, R1oth, R1kmf, R1mbo, R1me0, R1me1.
      assert (HnogenR1 : forall s0, sl_proxy (es_slots stR1 s0) <> VisGeneric).
      { intro s0; destruct (Nat.eq_dec s0 (tr_slot tp 0 (tr_opA_loc tp 1 s))) as [->|HnA]; [rewrite R1pA; discriminate|];
          destruct (Nat.eq_dec s0 (tr_slot tp 0 (tr_opB_loc tp 1 s))) as [->|HnB]; [rewrite R1pB; discriminate|];
          destruct (in_dec Nat.eq_dec s0 (map (tr_slot tp 0) (tr_raw_stage_slots tp r))) as [Hin|Hni];
          [apply in_map_iff in Hin as (x & <- & Hx); rewrite (proj1 (proj2 (R1raw x Hx))); exact (HnogenR0 _)
          |rewrite (proj1 (R1oth s0 HnA HnB (fun x Hx Heq => Hni (eq_ind_r (fun z => In z _) (in_map _ _ _ Hx) Heq)))); exact (HnogenR0 s0)]. }
      (* Branch: 1-CTA is DONE after (0, 1) (mempty 0 r closed at 256!); 2-CTA continues to (1, 0) and (1, 1)! *)
      destruct (tr_clustered tp) eqn:Hcl.
      - (* 2-CTA: run (1, 0) and (1, 1) *)
        assert (HNC2 : NC = 2) by (unfold NC, tr_n_ctas; rewrite Hcl; reflexivity).
        (* After (0,0) and (0,1): mempty 0 r has arrived = 256 < 264; mempty 1 r has arrived = 8 < 264 *)
        destruct (proj1 (R1me0 mbe0_1 Embe0_R0) ltac:(unfold tr_empty_arrivals; rewrite Hcl; lia))
          as ((mbe0_2 & Embe0_R1 & M02ia & M02ph & M02ar & M02tx & M02is & M02cp & M02ps) & R1d0 & R1n0m & R1n0a & R1n0f & R1n0mf).
        destruct (tlk_empty_ph _ _ _ _ Hlk 1 r ltac:(lia) Hr) as (mbe1 & Embe1 & E1ia & E1ph & E1ar & E1tx & E1is & E1cp & E1ps & _); rewrite Hrev_r in E1ph.
        assert (Embe1_2 : es_mbars st2 (tr_mempty tp 1 r) = Some mbe1) by (rewrite B4, (proj1 (Aempty 1 r ltac:(lia) Hr)); exact Embe1).
        destruct (proj1 (R0me1 eq_refl mbe1 Embe1_2) ltac:(unfold tr_empty_arrivals; rewrite Hcl; lia))
          as ((mbe1_1 & Embe1_R0 & M11ia & M11ph & M11ar & M11tx & M11is & M11cp & M11ps) & R0d1 & R0n1m & R0n1a & R0n1f & R0n1mf).
        destruct (proj1 (R1me1 eq_refl mbe1_1 Embe1_R0) ltac:(unfold tr_empty_arrivals; rewrite Hcl; lia))
          as ((mbe1_2 & Embe1_R1 & M12ia & M12ph & M12ar & M12tx & M12is & M12cp & M12ps) & R1d1 & R1n1m & R1n1a & R1n1f & R1n1mf).
        cbn [Nat.sub] in Embe1_R0, R0d1, R0n1m, R0n1a, R0n1f, R0n1mf, Embe1_R1, R1d1, R1n1m, R1n1a, R1n1f, R1n1mf.
        (* Extract CTA 1 mfull 1 r & untouched CTA 1 slots *)
        destruct (Afull 1 r ltac:(lia) Hr) as (mbf1 & Embf1 & _ & F1ph & _); rewrite Hrev_S in F1ph.
        assert (Embf1_R1 : es_mbars stR1 (tr_mfull tp 1 r) = Some mbf1).
        { rewrite (proj1 (R1mbo _ (tr_mfull_neq_mempty tp P Hwf 1 r 0 r Hr Hr) (fun _ => tr_mfull_neq_mempty tp P Hwf 1 r 1 r Hr Hr))),
                  (proj1 (R0mbo _ (tr_mfull_neq_mempty tp P Hwf 1 r 0 r Hr Hr) (fun _ => tr_mfull_neq_mempty tp P Hwf 1 r 1 r Hr Hr))), B4; exact Embf1. }
        assert (Hdf1_R1 : kn_done ksR1 (tr_mfull tp 1 r) = kn_done ks2 (tr_mfull tp 1 r)).
        { rewrite (proj2 (proj2 (R1mbo _ (tr_mfull_neq_mempty tp P Hwf 1 r 0 r Hr Hr) (fun _ => tr_mfull_neq_mempty tp P Hwf 1 r 1 r Hr Hr)))),
                  (proj2 (proj2 (R0mbo _ (tr_mfull_neq_mempty tp P Hwf 1 r 0 r Hr Hr) (fun _ => tr_mfull_neq_mempty tp P Hwf 1 r 1 r Hr Hr)))); reflexivity. }
        assert (Hsl_cta1_R1 : forall s0, (forall x, In x (tr_raw_stage_slots tp r) -> s0 <> tr_slot tp 0 x) ->
          s0 <> tr_slot tp 0 (tr_opA_loc tp 0 s) -> s0 <> tr_slot tp 0 (tr_opB_loc tp 0 s) ->
          s0 <> tr_slot tp 0 (tr_opA_loc tp 1 s) -> s0 <> tr_slot tp 0 (tr_opB_loc tp 1 s) ->
          es_slots stR1 s0 = es_slots st2 s0 /\ kn_rf ksR1 s0 = kn_rf ks2 s0).
        { intros s0 Hnr0 H1 H2 H3 H4; destruct (R1oth s0 H3 H4 Hnr0) as [-> ->]; exact (R0oth s0 H1 H2 Hnr0). }
        assert (Hcta1_ne_0 : forall x, x < S_ ->
          (forall x0, In x0 (tr_raw_stage_slots tp r) -> tr_slot tp 1 x <> tr_slot tp 0 x0) /\
          tr_slot tp 1 x <> tr_slot tp 0 (tr_opA_loc tp 0 s) /\ tr_slot tp 1 x <> tr_slot tp 0 (tr_opB_loc tp 0 s) /\
          tr_slot tp 1 x <> tr_slot tp 0 (tr_opA_loc tp 1 s) /\ tr_slot tp 1 x <> tr_slot tp 0 (tr_opB_loc tp 1 s)).
        { intros x Hx; split_and;
            [intros x0 Hx0 Heq; destruct (tr_slot_inj tp P Hwf 1 x 0 x0 Hx (tr_raw_slot_lt_S tp P r x0 Hr Hx0) Heq); lia
            |intro Heq; destruct (tr_slot_inj tp P Hwf 1 x 0 _ Hx (tr_op_slot_lt_S tp P 0 s false ltac:(lia) Hs) Heq); lia
            |intro Heq; destruct (tr_slot_inj tp P Hwf 1 x 0 _ Hx (tr_op_slot_lt_S tp P 0 s true ltac:(lia) Hs) Heq); lia
            |intro Heq; destruct (tr_slot_inj tp P Hwf 1 x 0 _ Hx (tr_op_slot_lt_S tp P 1 s false ltac:(lia) Hs) Heq); lia
            |intro Heq; destruct (tr_slot_inj tp P Hwf 1 x 0 _ Hx (tr_op_slot_lt_S tp P 1 s true ltac:(lia) Hs) Heq); lia]. }
        (* Run (1, 0) *)
        assert (Hr10_ne : tr_role 1 0 <> tr_role 0 0 /\ tr_role 1 0 <> tr_role 0 1) by (unfold tr_role, tr_n_roles_cta; lia).
        assert (Hka10_R1 : kn_all ksR1 (tr_role 1 0) = kn_all ks2 (tr_role 1 0))
          by (rewrite (proj1 (R1ko _ (proj2 Hr10_ne))), (proj1 (R0ko _ (proj1 Hr10_ne))); reflexivity).
        destruct (tr_know_chunk_cons_round_one 1 0 t ck stR1 ksR1 pR1 (c_wg 1 0) ltac:(lia) ltac:(lia) Ht Hck
                    HiR1 HksR1 ltac:(congruence) ltac:(congruence) ltac:(congruence) R1uf R1envb
                    (fun k0 r0 Hk0 Hr0 => let '(conj X Y) := Hkm2 (tr_role 1 0) k0 r0 ltac:(unfold tr_role, tr_n_roles_cta; lia) Hk0 Hr0 in
                      conj (knows_mbar_mono ks2 ksR1 _ _ _ (f_equal (fun h => h _) (eq_trans R1ki R0ki)) (fun f => eq_ind_r (fun k => count_of (kn_all ks2 (tr_role 1 0)) f <= count_of k f) (Nat.le_refl _) Hka10_R1) X)
                           (knows_mbar_mono ks2 ksR1 _ _ _ (f_equal (fun h => h _) (eq_trans R1ki R0ki)) (fun f => eq_ind_r (fun k => count_of (kn_all ks2 (tr_role 1 0)) f <= count_of k f) (Nat.le_refl _) Hka10_R1) Y))
                    ltac:(fold g; fold r s q; rewrite Hka10_R1; eapply Nat.le_trans; [rewrite <- Hrev_r; exact (tlk_cons_know _ _ _ _ Hlk 1 0 r ltac:(lia) ltac:(lia) Hr) | rewrite <- K1a; apply K2a])
                    (ex_intro _ mbf1 (conj Embf1_R1 F1ph))
                    ltac:(fold g; fold r s q; rewrite Hdf1_R1, K2d; exact (proj1 (Adone_f 1 ltac:(lia))))
                    ltac:(fold g; fold r s q; rewrite Hdf1_R1, K2d; exact (proj1 (proj2 (Adone_f 1 ltac:(lia)))))
                    ltac:(fold g; fold r s q; intros _; rewrite Hdf1_R1, K2d; exact (proj2 (proj2 (Adone_f 1 ltac:(lia))) eq_refl))
                    ltac:(fold g; fold r s q; exists mbe1_2; split_and; try assumption; unfold tr_empty_arrivals; rewrite Hcl; lia)
                    ltac:(fold g; fold r s q; intros _; cbn [Nat.sub]; exists mbe0_2; split_and; try assumption; unfold tr_empty_arrivals; rewrite Hcl; lia)
                    (fun x Hx => let '(ex_intro _ e (conj Hw (conj _ Hf))) := Hraw2 1 x ltac:(lia) Hx in
                      let '(conj N1 (conj N2 (conj N3 (conj N4 N5)))) := Hcta1_ne_0 x (tr_raw_slot_lt_S tp P r x Hr Hx) in
                      ex_intro _ e (conj (eq_trans (f_equal sl_writer (proj1 (Hsl_cta1_R1 _ N1 N2 N3 N4 N5))) Hw) (R1envf e _ (R0envf e _ Hf))))
                    ltac:(fold g; fold r s q; destruct (Hcta1_ne_0 (tr_opA_loc tp 0 s) (tr_op_slot_lt_S tp P 0 s false ltac:(lia) Hs)) as (N1 & N2 & N3 & N4 & N5);
                          unfold knows_writer, role_env; rewrite R1nr, R0nr, (proj1 (Hsl_cta1_R1 _ N1 N2 N3 N4 N5)), Hka10_R1;
                          exact (knows_writer_env_mono st2 ks2 ksR1 _ _ _ eq_refl (fun _ => Nat.le_refl _) (fun e v Hf => R1envf e v (R0envf e v Hf)) (proj1 (Hop_ok2 1 0 false ltac:(lia) ltac:(lia)))))
                    ltac:(fold g; fold r s q; destruct (Hcta1_ne_0 (tr_opA_loc tp 0 s) (tr_op_slot_lt_S tp P 0 s false ltac:(lia) Hs)) as (N1 & N2 & N3 & N4 & N5);
                          unfold knows_readers; rewrite (proj1 (Hsl_cta1_R1 _ N1 N2 N3 N4 N5)), Hka10_R1; exact (proj2 (Hop_ok2 1 0 false ltac:(lia) ltac:(lia))))
                    ltac:(fold g; fold r s q; destruct (Hcta1_ne_0 (tr_opB_loc tp 0 s) (tr_op_slot_lt_S tp P 0 s true ltac:(lia) Hs)) as (N1 & N2 & N3 & N4 & N5);
                          unfold knows_writer, role_env; rewrite R1nr, R0nr, (proj1 (Hsl_cta1_R1 _ N1 N2 N3 N4 N5)), Hka10_R1;
                          exact (knows_writer_env_mono st2 ks2 ksR1 _ _ _ eq_refl (fun _ => Nat.le_refl _) (fun e v Hf => R1envf e v (R0envf e v Hf)) (proj1 (Hop_ok2 1 0 true ltac:(lia) ltac:(lia)))))
                    ltac:(fold g; fold r s q; destruct (Hcta1_ne_0 (tr_opB_loc tp 0 s) (tr_op_slot_lt_S tp P 0 s true ltac:(lia) Hs)) as (N1 & N2 & N3 & N4 & N5);
                          unfold knows_readers; rewrite (proj1 (Hsl_cta1_R1 _ N1 N2 N3 N4 N5)), Hka10_R1; exact (proj2 (Hop_ok2 1 0 true ltac:(lia) ltac:(lia))))
                    (fun s0 Hpx _ => HnogenR1 s0 Hpx) (fun s0 _ _ Hpx => match HnogenR1 s0 Hpx with end)
                    ltac:(rewrite HpR1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (proj2 Hr10_ne)), HpR0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (proj1 Hr10_ne)); rewrite (Hp2_c 1 0 ltac:(lia) ltac:(lia)); unfold c_mid; rewrite Hcl; rewrite <- ?app_assoc; reflexivity))
          as (trR2 & stR2 & ksR2 & pR2 & ep10 & fn10 & HkR2 & HiR2 & HksR2 & HpR2 & R2nr & R2ns & R2th & R2uf & R2wq & R2own & R2owno & R2ep & R2fn_le & R2fn & R2fno &
              R2wA & R2rA & R2pA & R2pxA & R2wB & R2rB & R2pB & R2pxB & R2pxo & R2raw & R2oth & R2ki & R2ko & R2ka & R2kl & R2kmf & R2envb & R2envf & R2mbo & R2me1 & R2me0).
        fold g in R2wA, R2rA, R2pA, R2pxA, R2wB, R2rB, R2pB, R2pxB, R2pxo, R2raw, R2oth, R2kmf, R2mbo, R2me1, R2me0;
        fold r s q in R2wA, R2rA, R2pA, R2pxA, R2wB, R2rB, R2pB, R2pxB, R2pxo, R2raw, R2oth, R2kmf, R2mbo, R2me1, R2me0.
        (* After (1,0): mempty 1 r has arrived = 136 < 264; mempty 0 r has arrived = 260 < 264 *)
        destruct (proj1 (R2me1 mbe1_2 Embe1_R1) ltac:(unfold tr_empty_arrivals; rewrite Hcl; lia))
          as ((mbe1_3 & Embe1_R2 & M13ia & M13ph & M13ar & M13tx & M13is & M13cp & M13ps) & R2d1 & R2n1m & R2n1a & R2n1f & R2n1mf).
        destruct (proj1 (R2me0 Hcl mbe0_2 Embe0_R1) ltac:(unfold tr_empty_arrivals; rewrite Hcl; lia))
          as ((mbe0_3 & Embe0_R2 & M03ia & M03ph & M03ar & M03tx & M03is & M03cp & M03ps) & R2d0 & R2n0m & R2n0a & R2n0f & R2n0mf).
        cbn [Nat.sub] in Embe0_R2, R2d0, R2n0m, R2n0a, R2n0f, R2n0mf.
        assert (HnogenR2 : forall s0, sl_proxy (es_slots stR2 s0) <> VisGeneric).
        { intro s0; destruct (Nat.eq_dec s0 (tr_slot tp 1 (tr_opA_loc tp 0 s))) as [->|HnA]; [rewrite R2pA; discriminate|];
            destruct (Nat.eq_dec s0 (tr_slot tp 1 (tr_opB_loc tp 0 s))) as [->|HnB]; [rewrite R2pB; discriminate|];
            destruct (in_dec Nat.eq_dec s0 (map (tr_slot tp 1) (tr_raw_stage_slots tp r))) as [Hin|Hni];
            [apply in_map_iff in Hin as (x & <- & Hx); rewrite (proj1 (proj2 (R2raw x Hx))); exact (HnogenR1 _)
            |rewrite (proj1 (R2oth s0 HnA HnB (fun x Hx Heq => Hni (eq_ind_r (fun z => In z _) (in_map _ _ _ Hx) Heq)))); exact (HnogenR1 s0)]. }
        (* Run (1, 1) — CLOSES BOTH mempty 1 r (136 + 128 = 264) AND mempty 0 r (260 + 4 = 264)! *)
        assert (Hr11_ne : tr_role 1 1 <> tr_role 0 0 /\ tr_role 1 1 <> tr_role 0 1 /\ tr_role 1 1 <> tr_role 1 0) by (unfold tr_role, tr_n_roles_cta; lia).
        assert (Hka11_R2 : kn_all ksR2 (tr_role 1 1) = kn_all ks2 (tr_role 1 1))
          by (rewrite (proj1 (R2ko _ (proj2 (proj2 Hr11_ne)))), (proj1 (R1ko _ (proj1 (proj2 Hr11_ne)))), (proj1 (R0ko _ (proj1 Hr11_ne))); reflexivity).
        assert (Embf1_R2 : es_mbars stR2 (tr_mfull tp 1 r) = Some mbf1)
          by (rewrite (proj1 (R2mbo _ (tr_mfull_neq_mempty tp P Hwf 1 r 1 r Hr Hr) (fun _ => tr_mfull_neq_mempty tp P Hwf 1 r 0 r Hr Hr))); exact Embf1_R1).
        assert (Hdf1_R2 : kn_done ksR2 (tr_mfull tp 1 r) = kn_done ks2 (tr_mfull tp 1 r))
          by (rewrite (proj2 (proj2 (R2mbo _ (tr_mfull_neq_mempty tp P Hwf 1 r 1 r Hr Hr) (fun _ => tr_mfull_neq_mempty tp P Hwf 1 r 0 r Hr Hr)))); exact Hdf1_R1).
        assert (Hsl_op11_R2 : forall (isB : bool), es_slots stR2 (tr_slot tp 1 (if isB then tr_opB_loc tp 1 s else tr_opA_loc tp 1 s)) = es_slots st2 (tr_slot tp 1 (if isB then tr_opB_loc tp 1 s else tr_opA_loc tp 1 s))).
        { intro isB; rewrite (proj1 (R2oth _ (Hdisj_op 1 1 isB 1 0 false ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(right; left; lia))
                                             (Hdisj_op 1 1 isB 1 0 true ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(right; left; lia))
                                             (fun x Hx => Hdisj_op_raw 1 1 isB 1 x ltac:(lia) ltac:(lia) ltac:(lia) Hx))).
          destruct (Hcta1_ne_0 (if isB then tr_opB_loc tp 1 s else tr_opA_loc tp 1 s) (tr_op_slot_lt_S tp P 1 s isB ltac:(lia) Hs)) as (N1 & N2 & N3 & N4 & N5);
            exact (proj1 (Hsl_cta1_R1 _ N1 N2 N3 N4 N5)). }
        destruct (tr_know_chunk_cons_round_one 1 1 t ck stR2 ksR2 pR2 (c_wg 1 1) ltac:(lia) ltac:(lia) Ht Hck
                    HiR2 HksR2 ltac:(congruence) ltac:(congruence) ltac:(congruence) R2uf R2envb
                    (fun k0 r0 Hk0 Hr0 => let '(conj X Y) := Hkm2 (tr_role 1 1) k0 r0 ltac:(unfold tr_role, tr_n_roles_cta; lia) Hk0 Hr0 in
                      conj (knows_mbar_mono ks2 ksR2 _ _ _ (f_equal (fun h => h _) (eq_trans R2ki (eq_trans R1ki R0ki))) (fun f => eq_ind_r (fun k => count_of (kn_all ks2 (tr_role 1 1)) f <= count_of k f) (Nat.le_refl _) Hka11_R2) X)
                           (knows_mbar_mono ks2 ksR2 _ _ _ (f_equal (fun h => h _) (eq_trans R2ki (eq_trans R1ki R0ki))) (fun f => eq_ind_r (fun k => count_of (kn_all ks2 (tr_role 1 1)) f <= count_of k f) (Nat.le_refl _) Hka11_R2) Y))
                    ltac:(fold g; fold r s q; rewrite Hka11_R2; eapply Nat.le_trans; [rewrite <- Hrev_r; exact (tlk_cons_know _ _ _ _ Hlk 1 1 r ltac:(lia) ltac:(lia) Hr) | rewrite <- K1a; apply K2a])
                    (ex_intro _ mbf1 (conj Embf1_R2 F1ph))
                    ltac:(fold g; fold r s q; rewrite Hdf1_R2, K2d; exact (proj1 (Adone_f 1 ltac:(lia))))
                    ltac:(fold g; fold r s q; rewrite Hdf1_R2, K2d; exact (proj1 (proj2 (Adone_f 1 ltac:(lia)))))
                    ltac:(fold g; fold r s q; intros _; rewrite Hdf1_R2, K2d; exact (proj2 (proj2 (Adone_f 1 ltac:(lia))) eq_refl))
                    ltac:(fold g; fold r s q; exists mbe1_3; split_and; try assumption; unfold tr_empty_arrivals; rewrite Hcl; lia)
                    ltac:(fold g; fold r s q; intros _; cbn [Nat.sub]; exists mbe0_3; split_and; try assumption; unfold tr_empty_arrivals; rewrite Hcl; lia)
                    (fun x Hx => let '(ex_intro _ e (conj Hw (conj _ Hf))) := Hraw2 1 x ltac:(lia) Hx in
                      let '(conj N1 (conj N2 (conj N3 (conj N4 N5)))) := Hcta1_ne_0 x (tr_raw_slot_lt_S tp P r x Hr Hx) in
                      ex_intro _ e (conj (eq_trans (proj1 (R2raw x Hx)) (eq_trans (f_equal sl_writer (proj1 (Hsl_cta1_R1 _ N1 N2 N3 N4 N5))) Hw)) (R2envf e _ (R1envf e _ (R0envf e _ Hf)))))
                    ltac:(fold g; fold r s q; unfold knows_writer, role_env; rewrite R2nr, R1nr, R0nr, (Hsl_op11_R2 false), Hka11_R2;
                          exact (knows_writer_env_mono st2 ks2 ksR2 _ _ _ eq_refl (fun _ => Nat.le_refl _) (fun e v Hf => R2envf e v (R1envf e v (R0envf e v Hf))) (proj1 (Hop_ok2 1 1 false ltac:(lia) ltac:(lia)))))
                    ltac:(fold g; fold r s q; unfold knows_readers; rewrite (Hsl_op11_R2 false), Hka11_R2; exact (proj2 (Hop_ok2 1 1 false ltac:(lia) ltac:(lia))))
                    ltac:(fold g; fold r s q; unfold knows_writer, role_env; rewrite R2nr, R1nr, R0nr, (Hsl_op11_R2 true), Hka11_R2;
                          exact (knows_writer_env_mono st2 ks2 ksR2 _ _ _ eq_refl (fun _ => Nat.le_refl _) (fun e v Hf => R2envf e v (R1envf e v (R0envf e v Hf))) (proj1 (Hop_ok2 1 1 true ltac:(lia) ltac:(lia)))))
                    ltac:(fold g; fold r s q; unfold knows_readers; rewrite (Hsl_op11_R2 true), Hka11_R2; exact (proj2 (Hop_ok2 1 1 true ltac:(lia) ltac:(lia))))
                    (fun s0 Hpx _ => HnogenR2 s0 Hpx) (fun s0 _ _ Hpx => match HnogenR2 s0 Hpx with end)
                    ltac:(rewrite HpR2; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (proj2 (proj2 Hr11_ne))), HpR1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (proj1 (proj2 Hr11_ne))), HpR0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (proj1 Hr11_ne)); rewrite (Hp2_c 1 1 ltac:(lia) ltac:(lia)); unfold c_mid; rewrite Hcl; rewrite <- ?app_assoc; reflexivity))
          as (trR3 & stR3 & ksR3 & pR3 & ep11 & fn11 & HkR3 & HiR3 & HksR3 & HpR3 & R3nr & R3ns & R3th & R3uf & R3wq & R3own & R3owno & R3ep & R3fn_le & R3fn & R3fno &
              R3wA & R3rA & R3pA & R3pxA & R3wB & R3rB & R3pB & R3pxB & R3pxo & R3raw & R3oth & R3ki & R3ko & R3ka & R3kl & R3kmf & R3envb & R3envf & R3mbo & R3me1 & R3me0).
        fold g in R3wA, R3rA, R3pA, R3pxA, R3wB, R3rB, R3pB, R3pxB, R3pxo, R3raw, R3oth, R3kmf, R3mbo, R3me1, R3me0;
        fold r s q in R3wA, R3rA, R3pA, R3pxA, R3wB, R3rB, R3pB, R3pxB, R3pxo, R3raw, R3oth, R3kmf, R3mbo, R3me1, R3me0.
        (* Extract closed mempty 1 r and mempty 0 r *)
        destruct (proj2 (R3me1 mbe1_3 Embe1_R2) ltac:(unfold tr_empty_arrivals; rewrite Hcl; lia))
          as ((mbe1_f & Embe1_f & F1f1 & F1f2 & F1f3 & F1f4 & F1f5 & F1f6 & F1f7) & _ & R3d1m & R3d1ph & R3d1a & R3d1f & R3d1mf).
        destruct (proj2 (R3me0 Hcl mbe0_3 Embe0_R2) ltac:(unfold tr_empty_arrivals; rewrite Hcl; lia))
          as ((mbe0_f & Embe0_f & F0f1 & F0f2 & F0f3 & F0f4 & F0f5 & F0f6 & F0f7) & _ & R3d0m & R3d0ph & R3d0a & R3d0f & R3d0mf).
        cbn [Nat.sub] in Embe0_f, R3d0m, R3d0ph, R3d0a, R3d0f, R3d0mf.
        (* Helper: CTA 0 slots untouched by R2 and R3 *)
        assert (Hcta0_ne_1 : forall x, x < S_ ->
          (forall x0, In x0 (tr_raw_stage_slots tp r) -> tr_slot tp 0 x <> tr_slot tp 1 x0) /\
          tr_slot tp 0 x <> tr_slot tp 1 (tr_opA_loc tp 0 s) /\ tr_slot tp 0 x <> tr_slot tp 1 (tr_opB_loc tp 0 s) /\
          tr_slot tp 0 x <> tr_slot tp 1 (tr_opA_loc tp 1 s) /\ tr_slot tp 0 x <> tr_slot tp 1 (tr_opB_loc tp 1 s)).
        { intros x Hx; split_and;
            [intros x0 Hx0 Heq; destruct (tr_slot_inj tp P Hwf 0 x 1 x0 Hx (tr_raw_slot_lt_S tp P r x0 Hr Hx0) Heq); lia
            |intro Heq; destruct (tr_slot_inj tp P Hwf 0 x 1 _ Hx (tr_op_slot_lt_S tp P 0 s false ltac:(lia) Hs) Heq); lia
            |intro Heq; destruct (tr_slot_inj tp P Hwf 0 x 1 _ Hx (tr_op_slot_lt_S tp P 0 s true ltac:(lia) Hs) Heq); lia
            |intro Heq; destruct (tr_slot_inj tp P Hwf 0 x 1 _ Hx (tr_op_slot_lt_S tp P 1 s false ltac:(lia) Hs) Heq); lia
            |intro Heq; destruct (tr_slot_inj tp P Hwf 0 x 1 _ Hx (tr_op_slot_lt_S tp P 1 s true ltac:(lia) Hs) Heq); lia]. }
        assert (Hsl_cta0_R3 : forall x, x < S_ -> es_slots stR3 (tr_slot tp 0 x) = es_slots stR1 (tr_slot tp 0 x) /\ kn_rf ksR3 (tr_slot tp 0 x) = kn_rf ksR1 (tr_slot tp 0 x)).
        { intros x Hx; destruct (Hcta0_ne_1 x Hx) as (N1 & N2 & N3 & N4 & N5); destruct (R3oth _ N4 N5 N1) as [-> ->]; exact (R2oth _ N2 N3 N1). }
        (* Assemble kn_done facts for BOTH mempty 0 r and mempty 1 r! *)
        assert (Hdone_all : forall k0, k0 < 2 ->
          count_of (kn_done ksR3 (tr_mempty tp k0 r)) (FPhase (tr_mempty tp k0 r)) = S q /\
          count_of (kn_done ksR3 (tr_mempty tp k0 r)) (FPhase (tr_mfull tp 0 r)) = S q /\
          count_of (kn_done ksR3 (tr_mempty tp k0 r)) (FPhase (tr_mfull tp 1 r)) = S q /\
          ep00 <= count_of (kn_done ksR3 (tr_mempty tp k0 r)) (FAcc (tr_role 0 0)) /\
          fn00 <= count_of (kn_done ksR3 (tr_mempty tp k0 r)) (FFence (tr_role 0 0)) /\
          ep01 <= count_of (kn_done ksR3 (tr_mempty tp k0 r)) (FAcc (tr_role 0 1)) /\
          fn01 <= count_of (kn_done ksR3 (tr_mempty tp k0 r)) (FFence (tr_role 0 1)) /\
          ep10 <= count_of (kn_done ksR3 (tr_mempty tp k0 r)) (FAcc (tr_role 1 0)) /\
          fn10 <= count_of (kn_done ksR3 (tr_mempty tp k0 r)) (FFence (tr_role 1 0)) /\
          ep11 <= count_of (kn_done ksR3 (tr_mempty tp k0 r)) (FAcc (tr_role 1 1)) /\
          fn11 <= count_of (kn_done ksR3 (tr_mempty tp k0 r)) (FFence (tr_role 1 1))).
        { intros k0 Hk0; destruct HksR3 as (_ & _ & _ & Hle3 & _);
            pose proof (know_le_count _ _ (FPhase (tr_mempty tp k0 r)) (Hle3 (tr_mempty tp k0 r))) as Hube;
            pose proof (know_le_count _ _ (FPhase (tr_mfull tp 0 r)) (Hle3 (tr_mempty tp k0 r))) as Hubf0;
            pose proof (know_le_count _ _ (FPhase (tr_mfull tp 1 r)) (Hle3 (tr_mempty tp k0 r))) as Hubf1;
            cbn [cur_bound] in Hube, Hubf0, Hubf1; unfold phase_of in Hube, Hubf0, Hubf1;
            assert (Embf0_R3 : es_mbars stR3 (tr_mfull tp 0 r) = Some mbf0)
              by (rewrite (proj1 (R3mbo _ (tr_mfull_neq_mempty tp P Hwf 0 r 1 r Hr Hr) (fun _ => tr_mfull_neq_mempty tp P Hwf 0 r 0 r Hr Hr))),
                          (proj1 (R2mbo _ (tr_mfull_neq_mempty tp P Hwf 0 r 1 r Hr Hr) (fun _ => tr_mfull_neq_mempty tp P Hwf 0 r 0 r Hr Hr))),
                          (proj1 (R1mbo _ (tr_mfull_neq_mempty tp P Hwf 0 r 0 r Hr Hr) (fun _ => tr_mfull_neq_mempty tp P Hwf 0 r 1 r Hr Hr))); exact Embf0_R0);
            assert (Embf1_R3 : es_mbars stR3 (tr_mfull tp 1 r) = Some mbf1)
              by (rewrite (proj1 (R3mbo _ (tr_mfull_neq_mempty tp P Hwf 1 r 1 r Hr Hr) (fun _ => tr_mfull_neq_mempty tp P Hwf 1 r 0 r Hr Hr))); exact Embf1_R2);
            rewrite Embf0_R3, F0ph in Hubf0; rewrite Embf1_R3, F1ph in Hubf1;
            destruct k0 as [|[|?]]; try lia.
            - rewrite Embe0_f, F0f2 in Hube; split_and;
                [apply Nat.le_antisymm; [exact Hube | exact R3d0ph]
                |apply Nat.le_antisymm; [exact Hubf0 | eapply Nat.le_trans; [exact R1n0mf | eapply Nat.le_trans; [apply R2n0m | apply R3d0m]]]
                |apply Nat.le_antisymm; [exact Hubf1 | exact R3d0mf]
                |eapply Nat.le_trans; [exact R0n0a | eapply Nat.le_trans; [apply R1n0m | eapply Nat.le_trans; [apply R2n0m | apply R3d0m]]]
                |eapply Nat.le_trans; [exact R0n0f | eapply Nat.le_trans; [apply R1n0m | eapply Nat.le_trans; [apply R2n0m | apply R3d0m]]]
                |eapply Nat.le_trans; [exact R1n0a | eapply Nat.le_trans; [apply R2n0m | apply R3d0m]]
                |eapply Nat.le_trans; [exact R1n0f | eapply Nat.le_trans; [apply R2n0m | apply R3d0m]]
                |eapply Nat.le_trans; [exact R2n0a | apply R3d0m]
                |eapply Nat.le_trans; [exact R2n0f | apply R3d0m]
                |exact R3d0a
                |exact R3d0f].
            - rewrite Embe1_f, F1f2 in Hube; split_and;
                [apply Nat.le_antisymm; [exact Hube | exact R3d1ph]
                |apply Nat.le_antisymm; [exact Hubf0 | eapply Nat.le_trans; [exact R1n1mf | eapply Nat.le_trans; [apply R2n1m | apply R3d1m]]]
                |apply Nat.le_antisymm; [exact Hubf1 | exact R3d1mf]
                |eapply Nat.le_trans; [exact R0n1a | eapply Nat.le_trans; [apply R1n1m | eapply Nat.le_trans; [apply R2n1m | apply R3d1m]]]
                |eapply Nat.le_trans; [exact R0n1f | eapply Nat.le_trans; [apply R1n1m | eapply Nat.le_trans; [apply R2n1m | apply R3d1m]]]
                |eapply Nat.le_trans; [exact R1n1a | eapply Nat.le_trans; [apply R2n1m | apply R3d1m]]
                |eapply Nat.le_trans; [exact R1n1f | eapply Nat.le_trans; [apply R2n1m | apply R3d1m]]
                |eapply Nat.le_trans; [exact R2n1a | apply R3d1m]
                |eapply Nat.le_trans; [exact R2n1f | apply R3d1m]
                |exact R3d1a
                |exact R3d1f]. }
        (* Prove knows_readers & knows_read_fences for both CTAs' raw slots in kn_done (mempty k0 r)! *)
        assert (Hraw_kr : forall k0 k_raw x, k0 < 2 -> k_raw < 2 -> In x (tr_raw_stage_slots tp r) ->
          knows_readers stR3 (kn_done ksR3 (tr_mempty tp k0 r)) (tr_slot tp k_raw x) = true /\
          knows_read_fences ksR3 (kn_done ksR3 (tr_mempty tp k0 r)) (tr_slot tp k_raw x) = true).
        { intros k0 k_raw x Hk0 Hkr Hx;
            destruct (Hdone_all k0 Hk0) as (_ & _ & _ & A00 & F00 & A01 & F01 & A10 & F10 & A11 & F11);
            destruct (Hraw2 k_raw x ltac:(lia) Hx) as (_ & _ & Hrd2_nil & _);
            split.
          - unfold knows_readers; apply forallb_forall; intros [rr re] Hin; cbn [fst snd]; destruct k_raw as [|[|?]]; try lia.
            + rewrite (proj1 (Hsl_cta0_R3 x (tr_raw_slot_lt_S tp P r x Hr Hx))) in Hin;
                destruct (proj1 (proj2 (proj2 (R1raw x Hx))) rr re Hin) as [Hin0 | [-> Hle]];
                [destruct (proj1 (proj2 (proj2 (R0raw x Hx))) rr re Hin0) as [Hin2 | [-> Hle]]; [rewrite Hrd2_nil in Hin2; destruct Hin2 | unfold knows; apply Nat.leb_le; exact (Nat.le_trans _ _ _ Hle A00)]
                |unfold knows; apply Nat.leb_le; exact (Nat.le_trans _ _ _ Hle A01)].
            + destruct (proj1 (proj2 (proj2 (R3raw x Hx))) rr re Hin) as [Hin2 | [-> Hle]];
                [destruct (proj1 (proj2 (proj2 (R2raw x Hx))) rr re Hin2) as [Hin1 | [-> Hle]];
                 [destruct (Hcta1_ne_0 x (tr_raw_slot_lt_S tp P r x Hr Hx)) as (N1 & N2 & N3 & N4 & N5);
                  rewrite (proj1 (Hsl_cta1_R1 _ N1 N2 N3 N4 N5)), Hrd2_nil in Hin1; destruct Hin1
                 |unfold knows; apply Nat.leb_le; exact (Nat.le_trans _ _ _ Hle A10)]
                |unfold knows; apply Nat.leb_le; exact (Nat.le_trans _ _ _ Hle A11)].
          - unfold knows_read_fences; apply forallb_forall; intros [f0 n0] Hin; cbn [fst snd].
            assert (Hrf_old : In (f0, n0) (kn_rf ks (tr_slot tp k_raw x)) -> knows (kn_done ksR3 (tr_mempty tp k0 r)) f0 n0 = true).
            { intro Hin_old; destruct (proj1 (tlk_raw_slot _ _ _ _ Hlk k_raw r x ltac:(lia) Hr Hx) f0 n0 Hin_old) as (c0 & Hc0 & -> & Hle_f);
                unfold knows; apply Nat.leb_le;
                destruct k_raw as [|[|?]]; destruct c0 as [|[|?]]; try lia;
                [rewrite <- K1f, <- K2f in Hle_f; exact (Nat.le_trans _ _ _ Hle_f (Nat.le_trans _ _ _ R0fn_le F00))
                |rewrite <- K1f, <- K2f, <- (R0fno _ Hr01_ne) in Hle_f; exact (Nat.le_trans _ _ _ Hle_f (Nat.le_trans _ _ _ R1fn_le F01))
                |rewrite <- K1f, <- K2f, <- (R0fno _ (proj1 Hr10_ne)), <- (R1fno _ (proj2 Hr10_ne)) in Hle_f; exact (Nat.le_trans _ _ _ Hle_f (Nat.le_trans _ _ _ R2fn_le F10))
                |rewrite <- K1f, <- K2f, <- (R0fno _ (proj1 Hr11_ne)), <- (R1fno _ (proj1 (proj2 Hr11_ne))), <- (R2fno _ (proj2 (proj2 Hr11_ne))) in Hle_f; exact (Nat.le_trans _ _ _ Hle_f (Nat.le_trans _ _ _ R3fn_le F11))]. }
            destruct k_raw as [|[|?]]; try lia.
            + rewrite (proj2 (Hsl_cta0_R3 x (tr_raw_slot_lt_S tp P r x Hr Hx))) in Hin;
                destruct (proj2 (proj2 (proj2 (R1raw x Hx))) f0 n0 Hin) as [Hin0 | [-> Hle]];
                [destruct (proj2 (proj2 (proj2 (R0raw x Hx))) f0 n0 Hin0) as [Hin2 | [-> Hle]]; [rewrite K2rf, K1rf in Hin2; exact (Hrf_old Hin2) | unfold knows; apply Nat.leb_le; exact (Nat.le_trans _ _ _ Hle F00)]
                |unfold knows; apply Nat.leb_le; exact (Nat.le_trans _ _ _ Hle F01)].
            + destruct (proj2 (proj2 (proj2 (R3raw x Hx))) f0 n0 Hin) as [Hin2 | [-> Hle]];
                [destruct (proj2 (proj2 (proj2 (R2raw x Hx))) f0 n0 Hin2) as [Hin1 | [-> Hle]];
                 [destruct (Hcta1_ne_0 x (tr_raw_slot_lt_S tp P r x Hr Hx)) as (N1 & N2 & N3 & N4 & N5);
                  rewrite (proj2 (Hsl_cta1_R1 _ N1 N2 N3 N4 N5)), K2rf, K1rf in Hin1; exact (Hrf_old Hin1)
                 |unfold knows; apply Nat.leb_le; exact (Nat.le_trans _ _ _ Hle F10)]
                |unfold knows; apply Nat.leb_le; exact (Nat.le_trans _ _ _ Hle F11)]. }
        assert (Hfn_mono3 : forall q0, kn_fence ks2 q0 <= kn_fence ksR3 q0).
        { intro q0;
            destruct (Nat.eqb_spec q0 (tr_role 1 1)) as [->|H3]; [rewrite R3fn, (R2fno _ (proj2 (proj2 Hr11_ne))), (R1fno _ (proj1 (proj2 Hr11_ne))), (R0fno _ (proj1 Hr11_ne)) in R3fn_le; exact R3fn_le|];
            rewrite (R3fno q0 H3);
            destruct (Nat.eqb_spec q0 (tr_role 1 0)) as [->|H2]; [rewrite R2fn, (R1fno _ (proj2 Hr10_ne)), (R0fno _ (proj1 Hr10_ne)) in R2fn_le; exact R2fn_le|];
            rewrite (R2fno q0 H2);
            destruct (Nat.eqb_spec q0 (tr_role 0 1)) as [->|H1]; [rewrite R1fn, (R0fno _ Hr01_ne) in R1fn_le; exact R1fn_le|];
            rewrite (R1fno q0 H1);
            destruct (Nat.eqb_spec q0 (tr_role 0 0)) as [->|H0]; [rewrite <- R0fn; exact R0fn_le | rewrite (R0fno q0 H0); apply Nat.le_refl]. }
        exists (trR0 ++ trR1 ++ trR2 ++ trR3), stR3, ksR3, pR3; split_and; try assumption;
          try exact (wgmma_q_eq_trans st2 stR2 stR3 R3wq (wgmma_q_eq_trans st2 stR1 stR2 R2wq (wgmma_q_eq_trans st2 stR0 stR1 R1wq R0wq)));
          try (rewrite R3nr, R2nr, R1nr, R0nr; exact B1);
          try (rewrite R3ns, R2ns, R1ns, R0ns; exact B2);
          try (rewrite R3th, R2th, R1th, R0th; exact B3);
          try (rewrite R3ki, R2ki, R1ki, R0ki, K2i; exact K1i).
        * eapply tr_ksched_trans; [exact HkR0 | eapply tr_ksched_trans; [exact HkR1 | eapply tr_ksched_trans; [exact HkR2 | exact HkR3]]].
        * intros k0 Hk0; rewrite HpR3; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (clear; unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite HpR2; unfold set_prog;
            rewrite (proj2 (Nat.eqb_neq _ _)) by (clear; unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite HpR1; unfold set_prog;
            rewrite (proj2 (Nat.eqb_neq _ _)) by (clear; unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite HpR0; unfold set_prog;
            rewrite (proj2 (Nat.eqb_neq _ _)) by (clear; unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact (Hp2_p k0 Hk0).
        * intros k0 c0 Hk0 Hc0; destruct k0 as [|[|?]]; destruct c0 as [|[|?]]; try (clear - Hk0 Hc0 HNC2; lia);
            rewrite HpR3; unfold set_prog; rewrite ?Nat.eqb_refl; try reflexivity;
            rewrite (proj2 (Nat.eqb_neq _ _)) by (cbv; discriminate); rewrite HpR2; unfold set_prog; rewrite ?Nat.eqb_refl; try reflexivity;
            rewrite (proj2 (Nat.eqb_neq _ _)) by (cbv; discriminate); rewrite HpR1; unfold set_prog; rewrite ?Nat.eqb_refl; try reflexivity;
            rewrite (proj2 (Nat.eqb_neq _ _)) by (cbv; discriminate); rewrite HpR0; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
        * intros r0 Hr0; rewrite HpR3; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (clear - Hr0 HNC2; unfold tr_role, tr_n_roles_cta in *; lia); rewrite HpR2; unfold set_prog;
            rewrite (proj2 (Nat.eqb_neq _ _)) by (clear - Hr0 HNC2; unfold tr_role, tr_n_roles_cta in *; lia); rewrite HpR1; unfold set_prog;
            rewrite (proj2 (Nat.eqb_neq _ _)) by (clear - Hr0 HNC2; unfold tr_role, tr_n_roles_cta in *; lia); rewrite HpR0; unfold set_prog;
            rewrite (proj2 (Nat.eqb_neq _ _)) by (clear - Hr0 HNC2; unfold tr_role, tr_n_roles_cta in *; lia); exact (Hp2_oob r0 Hr0).
        * intro s0; destruct (Nat.eq_dec s0 (tr_slot tp 1 (tr_opA_loc tp 1 s))) as [->|HnA]; [rewrite R3pA; discriminate|];
            destruct (Nat.eq_dec s0 (tr_slot tp 1 (tr_opB_loc tp 1 s))) as [->|HnB]; [rewrite R3pB; discriminate|];
            destruct (in_dec Nat.eq_dec s0 (map (tr_slot tp 1) (tr_raw_stage_slots tp r))) as [Hin|Hni];
            [apply in_map_iff in Hin as (x & <- & Hx); rewrite (proj1 (proj2 (R3raw x Hx))); exact (HnogenR2 _)
            |rewrite (proj1 (R3oth s0 HnA HnB (fun x Hx Heq => Hni (eq_ind_r (fun z => In z _) (in_map _ _ _ Hx) Heq)))); exact (HnogenR2 s0)].
        * intros e v Hf; apply R3envf, R2envf, R1envf, R0envf; exact Hf.
        * intros q0 f;
            apply (Nat.le_trans _ (count_of (kn_all ksR0 q0) f));
              [destruct (Nat.eqb_spec q0 (tr_role 0 0)) as [->|H0]; [apply R0ka | rewrite (proj1 (R0ko q0 H0)); apply Nat.le_refl]|];
            apply (Nat.le_trans _ (count_of (kn_all ksR1 q0) f));
              [destruct (Nat.eqb_spec q0 (tr_role 0 1)) as [->|H1]; [apply R1ka | rewrite (proj1 (R1ko q0 H1)); apply Nat.le_refl]|];
            apply (Nat.le_trans _ (count_of (kn_all ksR2 q0) f));
              [destruct (Nat.eqb_spec q0 (tr_role 1 0)) as [->|H2]; [apply R2ka | rewrite (proj1 (R2ko q0 H2)); apply Nat.le_refl]|];
            destruct (Nat.eqb_spec q0 (tr_role 1 1)) as [->|H3]; [apply R3ka | rewrite (proj1 (R3ko q0 H3)); apply Nat.le_refl].
        * intros q0 f;
            apply (Nat.le_trans _ (count_of (kn_lead ksR0 q0) f));
              [destruct (Nat.eqb_spec q0 (tr_role 0 0)) as [->|H0]; [apply R0kl | rewrite (proj2 (R0ko q0 H0)); apply Nat.le_refl]|];
            apply (Nat.le_trans _ (count_of (kn_lead ksR1 q0) f));
              [destruct (Nat.eqb_spec q0 (tr_role 0 1)) as [->|H1]; [apply R1kl | rewrite (proj2 (R1ko q0 H1)); apply Nat.le_refl]|];
            apply (Nat.le_trans _ (count_of (kn_lead ksR2 q0) f));
              [destruct (Nat.eqb_spec q0 (tr_role 1 0)) as [->|H2]; [apply R2kl | rewrite (proj2 (R2ko q0 H2)); apply Nat.le_refl]|];
            destruct (Nat.eqb_spec q0 (tr_role 1 1)) as [->|H3]; [apply R3kl | rewrite (proj2 (R3ko q0 H3)); apply Nat.le_refl].
        * intros k0 c0 Hk0 Hc0; destruct k0 as [|[|?]]; destruct c0 as [|[|?]]; try (clear - Hk0 Hc0 HNC2; lia);
            [rewrite (proj1 (R3ko (tr_role 0 0) ltac:(cbv; discriminate))), (proj1 (R2ko (tr_role 0 0) ltac:(cbv; discriminate))), (proj1 (R1ko (tr_role 0 0) ltac:(cbv; discriminate))); exact R0kmf
            |rewrite (proj1 (R3ko (tr_role 0 1) ltac:(cbv; discriminate))), (proj1 (R2ko (tr_role 0 1) ltac:(cbv; discriminate))); exact R1kmf
            |rewrite (proj1 (R3ko (tr_role 1 0) ltac:(cbv; discriminate))); exact R2kmf
            |exact R3kmf].
        * intros k0 r0 Hk0 Hr0;
            rewrite (proj1 (R3mbo _ (tr_mfull_neq_mempty tp P Hwf k0 r0 1 r Hr0 Hr) (fun _ => tr_mfull_neq_mempty tp P Hwf k0 r0 0 r Hr0 Hr))),
                    (proj1 (R2mbo _ (tr_mfull_neq_mempty tp P Hwf k0 r0 1 r Hr0 Hr) (fun _ => tr_mfull_neq_mempty tp P Hwf k0 r0 0 r Hr0 Hr))),
                    (proj1 (R1mbo _ (tr_mfull_neq_mempty tp P Hwf k0 r0 0 r Hr0 Hr) (fun _ => tr_mfull_neq_mempty tp P Hwf k0 r0 1 r Hr0 Hr))),
                    (proj1 (R0mbo _ (tr_mfull_neq_mempty tp P Hwf k0 r0 0 r Hr0 Hr) (fun _ => tr_mfull_neq_mempty tp P Hwf k0 r0 1 r Hr0 Hr))); reflexivity.
        * intros k0 r0 Hk0 Hr0 Hner;
            assert (Hn0 : tr_mempty tp k0 r0 <> tr_mempty tp 0 r) by (intro Heq; destruct (tr_mempty_inj tp P Hwf k0 r0 0 r Hr0 Hr Heq); contradiction);
            assert (Hn1 : tr_mempty tp k0 r0 <> tr_mempty tp 1 r) by (intro Heq; destruct (tr_mempty_inj tp P Hwf k0 r0 1 r Hr0 Hr Heq); contradiction);
            destruct (R3mbo _ Hn1 (fun _ => Hn0)) as (X1 & _ & X2); destruct (R2mbo _ Hn1 (fun _ => Hn0)) as (Y1 & _ & Y2);
            destruct (R1mbo _ Hn0 (fun _ => Hn1)) as (Z1 & _ & Z2); destruct (R0mbo _ Hn0 (fun _ => Hn1)) as (W1 & _ & W2);
            split; [exact (eq_trans X1 (eq_trans Y1 (eq_trans Z1 W1))) | exact (eq_trans X2 (eq_trans Y2 (eq_trans Z2 W2)))].
        * intros k0 Hk0; destruct (Hdone_all k0 ltac:(lia)) as (D1 & D2 & D3 & _); destruct k0 as [|[|?]]; try lia;
            [exists mbe0_f; split_and; try assumption; [intros _; exact D3 | intros x Hx; exact (Hraw_kr 0 0 x ltac:(lia) ltac:(lia) Hx) | intros _ x Hx; exact (Hraw_kr 0 1 x ltac:(lia) ltac:(lia) Hx)]
            |exists mbe1_f; split_and; try assumption; [intros _; exact D2 | intros x Hx; exact (Hraw_kr 1 1 x ltac:(lia) ltac:(lia) Hx) | intros _ x Hx; exact (Hraw_kr 1 0 x ltac:(lia) ltac:(lia) Hx)]].
        * intros k0 c0 isB Hk0 Hc0 ls_; unfold ls_; clear ls_; destruct k0 as [|[|?]]; destruct c0 as [|[|?]]; try (clear - Hk0 Hc0 HNC2; lia).
          -- (* (0, 0) *)
             assert (Hsl : es_slots stR3 (tr_slot tp 0 (if isB then tr_opB_loc tp 0 s else tr_opA_loc tp 0 s)) = es_slots stR0 (tr_slot tp 0 (if isB then tr_opB_loc tp 0 s else tr_opA_loc tp 0 s))).
             { rewrite (proj1 (Hsl_cta0_R3 _ (tr_op_slot_lt_S tp P 0 s isB ltac:(clear; lia) Hs))).
               exact (proj1 (R1oth _ (Hdisj_op 0 0 isB 0 1 false ltac:(clear - HNC2; lia) ltac:(clear; lia) ltac:(clear - HNC2; lia) ltac:(clear; lia) ltac:(clear; right; left; lia))
                                     (Hdisj_op 0 0 isB 0 1 true ltac:(clear - HNC2; lia) ltac:(clear; lia) ltac:(clear - HNC2; lia) ltac:(clear; lia) ltac:(clear; right; left; lia))
                                     (fun x Hx => Hdisj_op_raw 0 0 isB 0 x ltac:(clear - HNC2; lia) ltac:(clear; lia) ltac:(clear - HNC2; lia) Hx))). }
             assert (Hpx : kn_px ksR3 (tr_slot tp 0 (if isB then tr_opB_loc tp 0 s else tr_opA_loc tp 0 s)) = kn_px ksR0 (tr_slot tp 0 (if isB then tr_opB_loc tp 0 s else tr_opA_loc tp 0 s)))
               by (rewrite R3pxo, R2pxo, R1pxo by (first [apply (Hdisj_op _ _ isB _ _ false) | apply (Hdisj_op _ _ isB _ _ true)]; try (clear - HNC2; lia); clear; first [left; lia | right; left; lia]); reflexivity).
             destruct isB; cbv iota in Hsl, Hpx |- *;
               rewrite Hsl, Hpx, R3fno, R2fno, R1fno, <- R0fn by (cbv; discriminate);
               [destruct R0wB as (we & Ew & Hle); split_and; [exists we; split; [exact Ew | exact (Nat.le_trans _ _ _ Hle (Nat.le_trans _ _ _ R0ep (Nat.le_trans _ _ _ (R1own _) (Nat.le_trans _ _ _ (R2own _) (R3own _)))))] | exact R0rB | exists fn00; split; [exact R0pxB | apply Nat.le_refl]]
               |destruct R0wA as (we & Ew & Hle); split_and; [exists we; split; [exact Ew | exact (Nat.le_trans _ _ _ Hle (Nat.le_trans _ _ _ R0ep (Nat.le_trans _ _ _ (R1own _) (Nat.le_trans _ _ _ (R2own _) (R3own _)))))] | exact R0rA | exists fn00; split; [exact R0pxA | apply Nat.le_refl]]].
          -- (* (0, 1) *)
             destruct isB; cbv iota.
             ++ rewrite (proj1 (Hsl_cta0_R3 _ (tr_op_slot_lt_S tp P 1 s true ltac:(clear; lia) Hs))), R3pxo, R2pxo by (first [apply (Hdisj_op _ _ true _ _ false) | apply (Hdisj_op _ _ true _ _ true)]; try (clear - HNC2; lia); clear; first [left; lia | right; left; lia]);
                  rewrite R3fno, R2fno, <- R1fn by (cbv; discriminate);
                  destruct R1wB as (we & Ew & Hle); split_and; [exists we; split; [exact Ew | exact (Nat.le_trans _ _ _ Hle (Nat.le_trans _ _ _ R1ep (Nat.le_trans _ _ _ (R2own _) (R3own _))))] | exact R1rB | exists fn01; split; [exact R1pxB | apply Nat.le_refl]].
             ++ rewrite (proj1 (Hsl_cta0_R3 _ (tr_op_slot_lt_S tp P 1 s false ltac:(clear; lia) Hs))), R3pxo, R2pxo by (first [apply (Hdisj_op _ _ false _ _ false) | apply (Hdisj_op _ _ false _ _ true)]; try (clear - HNC2; lia); clear; first [left; lia | right; left; lia]);
                  rewrite R3fno, R2fno, <- R1fn by (cbv; discriminate);
                  destruct R1wA as (we & Ew & Hle); split_and; [exists we; split; [exact Ew | exact (Nat.le_trans _ _ _ Hle (Nat.le_trans _ _ _ R1ep (Nat.le_trans _ _ _ (R2own _) (R3own _))))] | exact R1rA | exists fn01; split; [exact R1pxA | apply Nat.le_refl]].
          -- (* (1, 0) *)
             destruct isB; cbv iota.
             ++ rewrite (proj1 (R3oth _ (Hdisj_op 1 0 true 1 1 false ltac:(clear - HNC2; lia) ltac:(clear; lia) ltac:(clear - HNC2; lia) ltac:(clear; lia) ltac:(clear; right; left; lia))
                                        (Hdisj_op 1 0 true 1 1 true ltac:(clear - HNC2; lia) ltac:(clear; lia) ltac:(clear - HNC2; lia) ltac:(clear; lia) ltac:(clear; right; left; lia))
                                        (fun x Hx => Hdisj_op_raw 1 0 true 1 x ltac:(clear - HNC2; lia) ltac:(clear; lia) ltac:(clear - HNC2; lia) Hx))),
                        R3pxo by (first [apply (Hdisj_op _ _ true _ _ false) | apply (Hdisj_op _ _ true _ _ true)]; try (clear - HNC2; lia); clear; first [left; lia | right; left; lia]);
                  rewrite R3fno, <- R2fn by (cbv; discriminate);
                  destruct R2wB as (we & Ew & Hle); split_and; [exists we; split; [exact Ew | exact (Nat.le_trans _ _ _ Hle (Nat.le_trans _ _ _ R2ep (R3own _)))] | exact R2rB | exists fn10; split; [exact R2pxB | apply Nat.le_refl]].
             ++ rewrite (proj1 (R3oth _ (Hdisj_op 1 0 false 1 1 false ltac:(clear - HNC2; lia) ltac:(clear; lia) ltac:(clear - HNC2; lia) ltac:(clear; lia) ltac:(clear; right; left; lia))
                                        (Hdisj_op 1 0 false 1 1 true ltac:(clear - HNC2; lia) ltac:(clear; lia) ltac:(clear - HNC2; lia) ltac:(clear; lia) ltac:(clear; right; left; lia))
                                        (fun x Hx => Hdisj_op_raw 1 0 false 1 x ltac:(clear - HNC2; lia) ltac:(clear; lia) ltac:(clear - HNC2; lia) Hx))),
                        R3pxo by (first [apply (Hdisj_op _ _ false _ _ false) | apply (Hdisj_op _ _ false _ _ true)]; try (clear - HNC2; lia); clear; first [left; lia | right; left; lia]);
                  rewrite R3fno, <- R2fn by (cbv; discriminate);
                  destruct R2wA as (we & Ew & Hle); split_and; [exists we; split; [exact Ew | exact (Nat.le_trans _ _ _ Hle (Nat.le_trans _ _ _ R2ep (R3own _)))] | exact R2rA | exists fn10; split; [exact R2pxA | apply Nat.le_refl]].
          -- (* (1, 1) *)
             rewrite <- R3fn; destruct isB; cbv iota;
               [destruct R3wB as (we & Ew & Hle); split_and; [exists we; split; [exact Ew | exact (Nat.le_trans _ _ _ Hle R3ep)] | exact R3rB | exists fn11; split; [exact R3pxB | apply Nat.le_refl]]
               |destruct R3wA as (we & Ew & Hle); split_and; [exists we; split; [exact Ew | exact (Nat.le_trans _ _ _ Hle R3ep)] | exact R3rA | exists fn11; split; [exact R3pxA | apply Nat.le_refl]]].
        * intros k0 c0 s0 isB Hk0 Hc0 Hs0 Hnes ls_; unfold ls_; clear ls_;
            assert (Hne_op : forall k1 c1 (isB1 : bool), c1 < 2 -> tr_slot tp k0 (if isB then tr_opB_loc tp c0 s0 else tr_opA_loc tp c0 s0) <> tr_slot tp k1 (if isB1 then tr_opB_loc tp c1 s else tr_opA_loc tp c1 s))
              by (intros k1 c1 isB1 Hc1 Heq; destruct (tr_slot_inj tp P Hwf k0 _ k1 _ (tr_op_slot_lt_S tp P c0 s0 isB Hc0 Hs0) (tr_op_slot_lt_S tp P c1 s isB1 Hc1 Hs) Heq) as [_ El];
                  clear - El Hc0 Hc1 Hs0 Hs Hnes; unfold tr_opA_loc, tr_opB_loc, tr_opA0_loc, tr_opA1_loc, tr_opB0_loc, tr_opB1_loc, tr_op_base in El;
                  destruct isB, isB1; destruct c0 as [|[|?]], c1 as [|[|?]]; cbn in El; lia);
            assert (Hne_raw : forall k1 x, In x (tr_raw_stage_slots tp r) -> tr_slot tp k0 (if isB then tr_opB_loc tp c0 s0 else tr_opA_loc tp c0 s0) <> tr_slot tp k1 x)
              by (intros k1 x Hx Heq; destruct (tr_slot_inj tp P Hwf k0 _ k1 x (tr_op_slot_lt_S tp P c0 s0 isB Hc0 Hs0) (tr_raw_slot_lt_S tp P r x Hr Hx) Heq) as [_ El];
                  pose proof (tr_op_slot_bounds tp P c0 s0 isB Hc0 Hs0) as Hb1; pose proof (tr_raw_slot_bounds tp P r x Hr Hx) as Hb2; clear - El Hb1 Hb2; cbv zeta in *; destruct isB; lia);
            destruct isB; cbv iota in Hne_op, Hne_raw |- *;
              rewrite (proj1 (R3oth _ (Hne_op 1 1 false ltac:(clear; lia)) (Hne_op 1 1 true ltac:(clear; lia)) (Hne_raw 1))),
                      (proj1 (R2oth _ (Hne_op 1 0 false ltac:(clear; lia)) (Hne_op 1 0 true ltac:(clear; lia)) (Hne_raw 1))),
                      (proj1 (R1oth _ (Hne_op 0 1 false ltac:(clear; lia)) (Hne_op 0 1 true ltac:(clear; lia)) (Hne_raw 0))),
                      (proj1 (R0oth _ (Hne_op 0 0 false ltac:(clear; lia)) (Hne_op 0 0 true ltac:(clear; lia)) (Hne_raw 0))); reflexivity.
        * intros k0 x Hk0 Hx; destruct k0 as [|[|?]]; try (clear - Hk0 HNC2; lia);
            [rewrite (proj1 (Hsl_cta0_R3 x (tr_raw_slot_lt_S tp P r x Hr Hx))), (proj1 (R1raw x Hx)), (proj1 (R0raw x Hx)); reflexivity
            |rewrite (proj1 (R3raw x Hx)), (proj1 (R2raw x Hx)); destruct (Hcta1_ne_0 x (tr_raw_slot_lt_S tp P r x Hr Hx)) as (N1 & N2 & N3 & N4 & N5); rewrite (proj1 (Hsl_cta1_R1 _ N1 N2 N3 N4 N5)); reflexivity].
        * intros k0 r0 x Hk0 Hr0 Hner Hx;
            assert (Hne_op : forall k1 c1 (isB1 : bool), c1 < 2 -> tr_slot tp k0 x <> tr_slot tp k1 (if isB1 then tr_opB_loc tp c1 s else tr_opA_loc tp c1 s))
              by (intros k1 c1 isB1 Hc1 Heq; destruct (tr_slot_inj tp P Hwf k0 x k1 _ (tr_raw_slot_lt_S tp P r0 x Hr0 Hx) (tr_op_slot_lt_S tp P c1 s isB1 Hc1 Hs) Heq) as [_ El];
                  pose proof (tr_raw_slot_bounds tp P r0 x Hr0 Hx) as Hb1; pose proof (tr_op_slot_bounds tp P c1 s isB1 Hc1 Hs) as Hb2; clear - El Hb1 Hb2; cbv zeta in *; destruct isB1; lia);
            assert (Hne_raw : forall k1 x1, In x1 (tr_raw_stage_slots tp r) -> tr_slot tp k0 x <> tr_slot tp k1 x1)
              by (intros k1 x1 Hx1 Heq; destruct (tr_slot_inj tp P Hwf k0 x k1 x1 (tr_raw_slot_lt_S tp P r0 x Hr0 Hx) (tr_raw_slot_lt_S tp P r x1 Hr Hx1) Heq) as [_ El];
                  clear - El Hx Hx1 Hcl Hr0 Hr Hner; unfold tr_raw_stage_slots, tr_rawA_loc, tr_rawB0_loc, tr_rawB1_loc in Hx, Hx1; rewrite Hcl in Hx, Hx1;
                  destruct Hx as [<-|[<-|[<-|[]]]]; destruct Hx1 as [<-|[<-|[<-|[]]]]; lia);
            destruct (R3oth _ (Hne_op 1 1 false ltac:(clear; lia)) (Hne_op 1 1 true ltac:(clear; lia)) (Hne_raw 1)) as [-> ->];
            destruct (R2oth _ (Hne_op 1 0 false ltac:(clear; lia)) (Hne_op 1 0 true ltac:(clear; lia)) (Hne_raw 1)) as [-> ->];
            destruct (R1oth _ (Hne_op 0 1 false ltac:(clear; lia)) (Hne_op 0 1 true ltac:(clear; lia)) (Hne_raw 0)) as [-> ->];
            exact (R0oth _ (Hne_op 0 0 false ltac:(clear; lia)) (Hne_op 0 0 true ltac:(clear; lia)) (Hne_raw 0)).
        * intros k0 x f0 n0 Hk0 Hx Hin; destruct k0 as [|[|?]]; try (clear - Hk0 HNC2; lia).
          -- rewrite (proj2 (Hsl_cta0_R3 x (tr_raw_slot_lt_S tp P r x Hr Hx))) in Hin;
               destruct (proj2 (proj2 (proj2 (R1raw x Hx))) f0 n0 Hin) as [Hin0 | [-> Hle]];
               [destruct (proj2 (proj2 (proj2 (R0raw x Hx))) f0 n0 Hin0) as [Hin2 | [-> Hle]];
                [rewrite K2rf, K1rf in Hin2; destruct (proj1 (tlk_raw_slot _ _ _ _ Hlk 0 r x ltac:(clear - HNC2; lia) Hr Hx) f0 n0 Hin2) as (c0 & Hc0 & -> & Hlf);
                 exists c0; split_and; [exact Hc0 | reflexivity | rewrite <- K1f, <- K2f in Hlf; exact (Nat.le_trans _ _ _ Hlf (Hfn_mono3 (tr_role 0 c0)))]
                |exists 0; split_and; [clear; lia | reflexivity | rewrite R3fno, R2fno, R1fno, <- R0fn by (cbv; discriminate); exact Hle]]
               |exists 1; split_and; [clear; lia | reflexivity | rewrite R3fno, R2fno, <- R1fn by (cbv; discriminate); exact Hle]].
          -- destruct (proj2 (proj2 (proj2 (R3raw x Hx))) f0 n0 Hin) as [Hin2 | [-> Hle]];
               [destruct (proj2 (proj2 (proj2 (R2raw x Hx))) f0 n0 Hin2) as [Hin1 | [-> Hle]];
                [destruct (Hcta1_ne_0 x (tr_raw_slot_lt_S tp P r x Hr Hx)) as (N1 & N2 & N3 & N4 & N5);
                 rewrite (proj2 (Hsl_cta1_R1 _ N1 N2 N3 N4 N5)), K2rf, K1rf in Hin1;
                 destruct (proj1 (tlk_raw_slot _ _ _ _ Hlk 1 r x ltac:(clear - HNC2; lia) Hr Hx) f0 n0 Hin1) as (c0 & Hc0 & -> & Hlf);
                 exists c0; split_and; [exact Hc0 | reflexivity | rewrite <- K1f, <- K2f in Hlf; exact (Nat.le_trans _ _ _ Hlf (Hfn_mono3 (tr_role 1 c0)))]
                |exists 0; split_and; [clear; lia | reflexivity | rewrite R3fno, <- R2fn by (cbv; discriminate); exact Hle]]
               |exists 1; split_and; [clear; lia | reflexivity | rewrite <- R3fn; exact Hle]].
        * intro q0; exact (Nat.le_trans _ _ _ (R0own q0) (Nat.le_trans _ _ _ (R1own q0) (Nat.le_trans _ _ _ (R2own q0) (R3own q0)))).
      - (* 1-CTA: mempty 0 r ALREADY closed after (0, 1)! *)
        assert (HNC1 : NC = 1) by (unfold NC, tr_n_ctas; rewrite Hcl; reflexivity).
        destruct (proj2 (R1me0 mbe0_1 Embe0_R0) ltac:(unfold tr_empty_arrivals; rewrite Hcl; lia))
          as ((mbe0_f & Embe0_f & F0f1 & F0f2 & F0f3 & F0f4 & F0f5 & F0f6 & F0f7) & _ & R1d0m & R1d0ph & R1d0a & R1d0f & R1d0mf).
        assert (Hfn_mono1 : forall q0, kn_fence ks2 q0 <= kn_fence ksR1 q0).
        { intro q0;
            destruct (Nat.eqb_spec q0 (tr_role 0 1)) as [->|H1]; [rewrite R1fn, (R0fno _ Hr01_ne) in R1fn_le; exact R1fn_le|];
            rewrite (R1fno q0 H1);
            destruct (Nat.eqb_spec q0 (tr_role 0 0)) as [->|H0]; [rewrite <- R0fn; exact R0fn_le | rewrite (R0fno q0 H0); apply Nat.le_refl]. }
        assert (Hdone0_1 :
          count_of (kn_done ksR1 (tr_mempty tp 0 r)) (FPhase (tr_mempty tp 0 r)) = S q /\
          count_of (kn_done ksR1 (tr_mempty tp 0 r)) (FPhase (tr_mfull tp 0 r)) = S q /\
          ep00 <= count_of (kn_done ksR1 (tr_mempty tp 0 r)) (FAcc (tr_role 0 0)) /\
          fn00 <= count_of (kn_done ksR1 (tr_mempty tp 0 r)) (FFence (tr_role 0 0)) /\
          ep01 <= count_of (kn_done ksR1 (tr_mempty tp 0 r)) (FAcc (tr_role 0 1)) /\
          fn01 <= count_of (kn_done ksR1 (tr_mempty tp 0 r)) (FFence (tr_role 0 1))).
        { destruct HksR1 as (_ & _ & _ & Hle1 & _);
            pose proof (know_le_count _ _ (FPhase (tr_mempty tp 0 r)) (Hle1 (tr_mempty tp 0 r))) as Hube;
            pose proof (know_le_count _ _ (FPhase (tr_mfull tp 0 r)) (Hle1 (tr_mempty tp 0 r))) as Hubf;
            cbn [cur_bound] in Hube, Hubf; unfold phase_of in Hube, Hubf;
            rewrite Embe0_f, F0f2 in Hube;
            rewrite (proj1 (R1mbo _ (tr_mfull_neq_mempty tp P Hwf 0 r 0 r Hr Hr) (fun H => match eq_sym H with end))), Embf0_R0, F0ph in Hubf;
            split_and;
            [apply Nat.le_antisymm; [exact Hube | exact R1d0ph]
            |apply Nat.le_antisymm; [exact Hubf | exact R1d0mf]
            |eapply Nat.le_trans; [exact R0n0a | apply R1d0m]
            |eapply Nat.le_trans; [exact R0n0f | apply R1d0m]
            |exact R1d0a
            |exact R1d0f]. }
        exists (trR0 ++ trR1), stR1, ksR1, pR1; split_and; try assumption;
          try exact (wgmma_q_eq_trans st2 stR0 stR1 R1wq R0wq);
          try (rewrite R1nr, R0nr; exact B1);
          try (rewrite R1ns, R0ns; exact B2);
          try (rewrite R1th, R0th; exact B3);
          try (rewrite R1ki, R0ki, K2i; exact K1i).
        * eapply tr_ksched_trans; [exact HkR0 | exact HkR1].
        * intros k0 Hk0; replace k0 with 0 by lia; rewrite HpR1; unfold set_prog;
            rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite HpR0; unfold set_prog;
            rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact (Hp2_p 0 ltac:(lia)).
        * intros k0 c0 Hk0 Hc0; replace k0 with 0 by lia; destruct c0 as [|[|?]]; try lia;
            [rewrite HpR1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite HpR0; unfold set_prog; rewrite Nat.eqb_refl; reflexivity
            |rewrite HpR1; unfold set_prog; rewrite Nat.eqb_refl; reflexivity].
        * intros r0 Hr0; rewrite HpR1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); rewrite HpR0; unfold set_prog;
            rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); exact (Hp2_oob r0 Hr0).
        * intros e v Hf; apply R1envf, R0envf; exact Hf.
        * intros q0 f;
            apply (Nat.le_trans _ (count_of (kn_all ksR0 q0) f));
              [destruct (Nat.eqb_spec q0 (tr_role 0 0)) as [->|H0]; [apply R0ka | rewrite (proj1 (R0ko q0 H0)); apply Nat.le_refl]|];
            destruct (Nat.eqb_spec q0 (tr_role 0 1)) as [->|H1]; [apply R1ka | rewrite (proj1 (R1ko q0 H1)); apply Nat.le_refl].
        * intros q0 f;
            apply (Nat.le_trans _ (count_of (kn_lead ksR0 q0) f));
              [destruct (Nat.eqb_spec q0 (tr_role 0 0)) as [->|H0]; [apply R0kl | rewrite (proj2 (R0ko q0 H0)); apply Nat.le_refl]|];
            destruct (Nat.eqb_spec q0 (tr_role 0 1)) as [->|H1]; [apply R1kl | rewrite (proj2 (R1ko q0 H1)); apply Nat.le_refl].
        * intros k0 c0 Hk0 Hc0; replace k0 with 0 by (clear - Hk0 HNC1; lia); destruct c0 as [|[|?]]; try (clear - Hc0; lia);
            [rewrite (proj1 (R1ko (tr_role 0 0) ltac:(cbv; discriminate))); exact R0kmf | exact R1kmf].
        * intros k0 r0 Hk0 Hr0; replace k0 with 0 by lia;
            rewrite (proj1 (R1mbo _ (tr_mfull_neq_mempty tp P Hwf 0 r0 0 r Hr0 Hr) (fun H => match eq_sym H with end))),
                    (proj1 (R0mbo _ (tr_mfull_neq_mempty tp P Hwf 0 r0 0 r Hr0 Hr) (fun H => match eq_sym H with end))); reflexivity.
        * intros k0 r0 Hk0 Hr0 Hner; replace k0 with 0 by lia;
            assert (Hn0 : tr_mempty tp 0 r0 <> tr_mempty tp 0 r) by (intro Heq; destruct (tr_mempty_inj tp P Hwf 0 r0 0 r Hr0 Hr Heq); contradiction);
            destruct (R1mbo _ Hn0 (fun H => match eq_sym H with end)) as (X1 & _ & X2);
            destruct (R0mbo _ Hn0 (fun H => match eq_sym H with end)) as (Y1 & _ & Y2); split; [exact (eq_trans X1 Y1) | exact (eq_trans X2 Y2)].
        * intros k0 Hk0; replace k0 with 0 by lia; destruct Hdone0_1 as (D1 & D2 & A00 & F00 & A01 & F01);
            exists mbe0_f; split_and; try assumption; try (intro; discriminate).
          intros x Hx; destruct (Hraw2 0 x ltac:(clear - HNC1; lia) Hx) as (_ & _ & Hrd2_nil & _); split.
          -- unfold knows_readers; apply forallb_forall; intros [rr re] Hin; cbn [fst snd];
               destruct (proj1 (proj2 (proj2 (R1raw x Hx))) rr re Hin) as [Hin0 | [-> Hle]];
               [destruct (proj1 (proj2 (proj2 (R0raw x Hx))) rr re Hin0) as [Hin2 | [-> Hle]]; [rewrite Hrd2_nil in Hin2; destruct Hin2 | unfold knows; apply Nat.leb_le; exact (Nat.le_trans _ _ _ Hle A00)]
               |unfold knows; apply Nat.leb_le; exact (Nat.le_trans _ _ _ Hle A01)].
          -- unfold knows_read_fences; apply forallb_forall; intros [f0 n0] Hin; cbn [fst snd];
               destruct (proj2 (proj2 (proj2 (R1raw x Hx))) f0 n0 Hin) as [Hin0 | [-> Hle]];
               [destruct (proj2 (proj2 (proj2 (R0raw x Hx))) f0 n0 Hin0) as [Hin2 | [-> Hle]];
                [rewrite K2rf, K1rf in Hin2; destruct (proj1 (tlk_raw_slot _ _ _ _ Hlk 0 r x ltac:(clear - HNC1; lia) Hr Hx) f0 n0 Hin2) as (c0 & Hc0 & -> & Hlf);
                 unfold knows; apply Nat.leb_le; destruct c0 as [|[|?]]; try (clear - Hc0; lia);
                 [rewrite <- K1f, <- K2f in Hlf; exact (Nat.le_trans _ _ _ Hlf (Nat.le_trans _ _ _ R0fn_le F00))
                 |rewrite <- K1f, <- K2f, <- (R0fno _ Hr01_ne) in Hlf; exact (Nat.le_trans _ _ _ Hlf (Nat.le_trans _ _ _ R1fn_le F01))]
                |unfold knows; apply Nat.leb_le; exact (Nat.le_trans _ _ _ Hle F00)]
               |unfold knows; apply Nat.leb_le; exact (Nat.le_trans _ _ _ Hle F01)].
        * intros k0 c0 isB Hk0 Hc0 ls_; unfold ls_; clear ls_; replace k0 with 0 by (clear - Hk0 HNC1; lia); destruct c0 as [|[|?]]; try (clear - Hc0; lia).
          -- destruct isB; cbv iota.
             ++ rewrite (proj1 (R1oth _ (Hdisj_op 0 0 true 0 1 false ltac:(clear - HNC1; lia) ltac:(clear; lia) ltac:(clear - HNC1; lia) ltac:(clear; lia) ltac:(clear; right; left; lia))
                                        (Hdisj_op 0 0 true 0 1 true ltac:(clear - HNC1; lia) ltac:(clear; lia) ltac:(clear - HNC1; lia) ltac:(clear; lia) ltac:(clear; right; left; lia))
                                        (fun x Hx => Hdisj_op_raw 0 0 true 0 x ltac:(clear - HNC1; lia) ltac:(clear; lia) ltac:(clear - HNC1; lia) Hx))),
                        R1pxo by (first [apply (Hdisj_op _ _ true _ _ false) | apply (Hdisj_op _ _ true _ _ true)]; try (clear - HNC1; lia); clear; first [left; lia | right; left; lia]);
                  rewrite R1fno, <- R0fn by (cbv; discriminate);
                  destruct R0wB as (we & Ew & Hle); split_and; [exists we; split; [exact Ew | exact (Nat.le_trans _ _ _ Hle (Nat.le_trans _ _ _ R0ep (R1own _)))] | exact R0rB | exists fn00; split; [exact R0pxB | apply Nat.le_refl]].
             ++ rewrite (proj1 (R1oth _ (Hdisj_op 0 0 false 0 1 false ltac:(clear - HNC1; lia) ltac:(clear; lia) ltac:(clear - HNC1; lia) ltac:(clear; lia) ltac:(clear; right; left; lia))
                                        (Hdisj_op 0 0 false 0 1 true ltac:(clear - HNC1; lia) ltac:(clear; lia) ltac:(clear - HNC1; lia) ltac:(clear; lia) ltac:(clear; right; left; lia))
                                        (fun x Hx => Hdisj_op_raw 0 0 false 0 x ltac:(clear - HNC1; lia) ltac:(clear; lia) ltac:(clear - HNC1; lia) Hx))),
                        R1pxo by (first [apply (Hdisj_op _ _ false _ _ false) | apply (Hdisj_op _ _ false _ _ true)]; try (clear - HNC1; lia); clear; first [left; lia | right; left; lia]);
                  rewrite R1fno, <- R0fn by (cbv; discriminate);
                  destruct R0wA as (we & Ew & Hle); split_and; [exists we; split; [exact Ew | exact (Nat.le_trans _ _ _ Hle (Nat.le_trans _ _ _ R0ep (R1own _)))] | exact R0rA | exists fn00; split; [exact R0pxA | apply Nat.le_refl]].
          -- rewrite <- R1fn; destruct isB; cbv iota;
               [destruct R1wB as (we & Ew & Hle); split_and; [exists we; split; [exact Ew | exact (Nat.le_trans _ _ _ Hle R1ep)] | exact R1rB | exists fn01; split; [exact R1pxB | apply Nat.le_refl]]
               |destruct R1wA as (we & Ew & Hle); split_and; [exists we; split; [exact Ew | exact (Nat.le_trans _ _ _ Hle R1ep)] | exact R1rA | exists fn01; split; [exact R1pxA | apply Nat.le_refl]]].
        * intros k0 c0 s0 isB Hk0 Hc0 Hs0 Hnes ls_; unfold ls_; clear ls_; replace k0 with 0 by (clear - Hk0 HNC1; lia);
            assert (Hne_op : forall c1 (isB1 : bool), c1 < 2 -> tr_slot tp 0 (if isB then tr_opB_loc tp c0 s0 else tr_opA_loc tp c0 s0) <> tr_slot tp 0 (if isB1 then tr_opB_loc tp c1 s else tr_opA_loc tp c1 s))
              by (intros c1 isB1 Hc1 Heq; destruct (tr_slot_inj tp P Hwf 0 _ 0 _ (tr_op_slot_lt_S tp P c0 s0 isB Hc0 Hs0) (tr_op_slot_lt_S tp P c1 s isB1 Hc1 Hs) Heq) as [_ El];
                  clear - El Hc0 Hc1 Hs0 Hs Hnes; unfold tr_opA_loc, tr_opB_loc, tr_opA0_loc, tr_opA1_loc, tr_opB0_loc, tr_opB1_loc, tr_op_base in El;
                  destruct isB, isB1; destruct c0 as [|[|?]], c1 as [|[|?]]; cbn in El; lia);
            assert (Hne_raw : forall x, In x (tr_raw_stage_slots tp r) -> tr_slot tp 0 (if isB then tr_opB_loc tp c0 s0 else tr_opA_loc tp c0 s0) <> tr_slot tp 0 x)
              by (intros x Hx Heq; destruct (tr_slot_inj tp P Hwf 0 _ 0 x (tr_op_slot_lt_S tp P c0 s0 isB Hc0 Hs0) (tr_raw_slot_lt_S tp P r x Hr Hx) Heq) as [_ El];
                  pose proof (tr_op_slot_bounds tp P c0 s0 isB Hc0 Hs0) as Hb1; pose proof (tr_raw_slot_bounds tp P r x Hr Hx) as Hb2; clear - El Hb1 Hb2; cbv zeta in *; destruct isB; lia);
            destruct isB; cbv iota in Hne_op, Hne_raw |- *;
              rewrite (proj1 (R1oth _ (Hne_op 1 false ltac:(clear; lia)) (Hne_op 1 true ltac:(clear; lia)) Hne_raw)),
                      (proj1 (R0oth _ (Hne_op 0 false ltac:(clear; lia)) (Hne_op 0 true ltac:(clear; lia)) Hne_raw)); reflexivity.
        * intros k0 x Hk0 Hx; replace k0 with 0 by (clear - Hk0 HNC1; lia); rewrite (proj1 (R1raw x Hx)), (proj1 (R0raw x Hx)); reflexivity.
        * intros k0 r0 x Hk0 Hr0 Hner Hx; replace k0 with 0 by (clear - Hk0 HNC1; lia);
            assert (Hne_op : forall c1 (isB1 : bool), c1 < 2 -> tr_slot tp 0 x <> tr_slot tp 0 (if isB1 then tr_opB_loc tp c1 s else tr_opA_loc tp c1 s))
              by (intros c1 isB1 Hc1 Heq; destruct (tr_slot_inj tp P Hwf 0 x 0 _ (tr_raw_slot_lt_S tp P r0 x Hr0 Hx) (tr_op_slot_lt_S tp P c1 s isB1 Hc1 Hs) Heq) as [_ El];
                  pose proof (tr_raw_slot_bounds tp P r0 x Hr0 Hx) as Hb1; pose proof (tr_op_slot_bounds tp P c1 s isB1 Hc1 Hs) as Hb2; clear - El Hb1 Hb2; cbv zeta in *; destruct isB1; lia);
            assert (Hne_raw : forall x1, In x1 (tr_raw_stage_slots tp r) -> tr_slot tp 0 x <> tr_slot tp 0 x1)
              by (intros x1 Hx1 Heq; destruct (tr_slot_inj tp P Hwf 0 x 0 x1 (tr_raw_slot_lt_S tp P r0 x Hr0 Hx) (tr_raw_slot_lt_S tp P r x1 Hr Hx1) Heq) as [_ El];
                  clear - El Hx Hx1 Hcl Hr0 Hr Hner; unfold tr_raw_stage_slots, tr_rawA_loc, tr_rawB0_loc, tr_rawB1_loc in Hx, Hx1; rewrite Hcl in Hx, Hx1;
                  destruct Hx as [<-|[<-|[]]]; destruct Hx1 as [<-|[<-|[]]]; lia);
            destruct (R1oth _ (Hne_op 1 false ltac:(clear; lia)) (Hne_op 1 true ltac:(clear; lia)) Hne_raw) as [-> ->];
            exact (R0oth _ (Hne_op 0 false ltac:(clear; lia)) (Hne_op 0 true ltac:(clear; lia)) Hne_raw).
        * intros k0 x f0 n0 Hk0 Hx Hin; assert (Ek0 : k0 = 0) by (clear - Hk0 HNC1; lia); subst k0;
            destruct (proj2 (proj2 (proj2 (R1raw x Hx))) f0 n0 Hin) as [Hin0 | [-> Hle]];
            [destruct (proj2 (proj2 (proj2 (R0raw x Hx))) f0 n0 Hin0) as [Hin2 | [-> Hle]];
             [rewrite K2rf, K1rf in Hin2; destruct (proj1 (tlk_raw_slot _ _ _ _ Hlk 0 r x ltac:(clear - HNC1; lia) Hr Hx) f0 n0 Hin2) as (c0 & Hc0 & -> & Hlf);
              exists c0; split_and; [exact Hc0 | reflexivity | rewrite <- K1f, <- K2f in Hlf; exact (Nat.le_trans _ _ _ Hlf (Hfn_mono1 (tr_role 0 c0)))]
             |exists 0; split_and; [clear; lia | reflexivity | rewrite R1fno, <- R0fn by (cbv; discriminate); exact Hle]]
            |exists 1; split_and; [clear; lia | reflexivity | rewrite <- R1fn; exact Hle]].
        * intro q0; exact (Nat.le_trans _ _ _ (R0own q0) (R1own q0)). }
    destruct Hround_all as (tr3 & st3 & ks3 & p3 & Hk3 & Hi3 & Hks3 & Hp3_p & Hp3_c & Hp3_oob &
      C1 & C2 & C3 & C4 & C5 & C6 & C7 & K3i & K3a & K3l & K3kmf & Cfull & Cempty_o & Cempty_r &
      Cop_s & Cop_o & Craw_r & Craw_o & K3fm & K3rf_r & Cown & Cwq).
    assert (Hwq_st3 : forall k c, k < NC -> c < 2 ->
      rs_wgmma_pending_smem (es_roles st3 (tr_role k c)) = [] /\
      Forall2 (fun grp stg =>
        Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp))
        (rs_wgmma_queue (es_roles st3 (tr_role k c))) prev_q).
    { intros k c Hk Hc; destruct (Cwq (tr_role k c)) as [X1 X2]; rewrite X1, X2; exact (Bwq k c Hk Hc). }
    (* 4. Post-round tr_bar1 k + WGMMA issue/commit/promo across CTAs *)
    destruct (tr_know_chunk_cons_wg_cta 0 t ck st3 ks3 p3 (tr_cons_from_chunk 0 0 t (S ck)) (tr_cons_from_chunk 0 1 t (S ck))
                ltac:(destruct tr_HNC; lia) Ht Hck Hi3 Hks3 C1 C2 C3
                (fun c Hc => Hwq_st3 0 c ltac:(destruct tr_HNC; lia) Hc)
                (fun c isB Hc => let '(conj Hw (conj _ Hpx)) := Cop_s 0 c isB ltac:(destruct tr_HNC; lia) Hc in conj Hw Hpx)
                (Hp3_c 0 0 ltac:(destruct tr_HNC; lia) ltac:(lia)) (Hp3_c 0 1 ltac:(destruct tr_HNC; lia) ltac:(lia)))
      as (tr4a & st4a & ks4a & p4a & Hk4a & Hi4a & Hks4a & Hp4a_0 & Hp4a_1 & Hp4a_o & D1a & D2a & D3a & D4a & D5a & D6a & D7a & D8a & Dwqa & Dwqoa & K4aa & K4al & K4ab & K4ad & K4an & K4ae & K4ai & K4arf & K4af & K4apx & Down_a & Downo_a).
    assert (Hwg_all : exists tr4 st4 ks4 p4,
      tr_ksched tp st3 ks3 p3 tr4 st4 ks4 p4 /\
      tr_inv tp P st4 p4 /\ ks_ok st4 ks4 /\
      (forall k, k < NC -> p4 (tr_prod k) = tr_prod_from_chunk k (S g)) /\
      (forall k c, k < NC -> c < 2 -> p4 (tr_role k c) = tr_cons_from_chunk k c t (S ck)) /\
      (forall r0, NC * tr_n_roles_cta <= r0 -> p4 r0 = []) /\
      es_n_roles st4 = NC * tr_n_roles_cta /\ es_n_slots st4 = NC * S_ /\
      es_role_threads st4 = tr_threads /\ es_mbars st4 = es_mbars st3 /\ es_unfenced st4 = [] /\
      (forall s0, sl_writer (es_slots st4 s0) = sl_writer (es_slots st3 s0) /\ sl_proxy (es_slots st4 s0) = sl_proxy (es_slots st3 s0)) /\
      (forall s0, (forall k c0 stg x, k < NC -> c0 < 2 -> tr_do_promo tp C ck = true ->
                     In stg (prev_q ++ [s]) -> In x (tr_op_wgmma_slots tp c0 stg) -> s0 <> tr_slot tp k x) ->
                  sl_readers (es_slots st4 s0) = sl_readers (es_slots st3 s0)) /\
      (forall s0 rr re, In (rr, re) (sl_readers (es_slots st4 s0)) ->
        In (rr, re) (sl_readers (es_slots st3 s0)) \/
        (tr_do_promo tp C ck = true /\
         exists k c1 stg x, k < NC /\ c1 < 2 /\ In stg (prev_q ++ [s]) /\
           s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c1 stg) /\
           rr = tr_role k c1 /\ re <= own_epoch st4 rr)) /\
      (forall k c, k < NC -> c < 2 ->
        rs_wgmma_pending_smem (es_roles st4 (tr_role k c)) = [] /\
        Forall2 (fun grp stg =>
          Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp))
          (rs_wgmma_queue (es_roles st4 (tr_role k c))) (tr_expected_wq t (S ck))) /\
      (forall q0 f, count_of (kn_all ks3 q0) f <= count_of (kn_all ks4 q0) f) /\
      (forall q0 f, count_of (kn_lead ks3 q0) f <= count_of (kn_lead ks4 q0) f) /\
      (forall k c1 c2, k < NC -> c1 < 2 -> c2 < 2 -> own_epoch st3 (tr_role k c1) <= count_of (kn_all ks4 (tr_role k c2)) (FAcc (tr_role k c1))) /\
      kn_done ks4 = kn_done ks3 /\ kn_now ks4 = kn_now ks3 /\ kn_env ks4 = kn_env ks3 /\
      kn_init ks4 = kn_init ks3 /\ kn_rf ks4 = kn_rf ks3 /\ kn_fence ks4 = kn_fence ks3 /\ kn_px ks4 = kn_px ks3 /\
      (forall q0, own_epoch st3 q0 <= own_epoch st4 q0)).
    { destruct tr_HNC as [HNC1 | HNC2].
      - exists tr4a, st4a, ks4a, p4a; split_and; try assumption;
          try (rewrite D1a; exact C1); try (rewrite D2a; exact C2); try (rewrite D3a; exact C3); try (rewrite D5a; exact C4).
        + intros k Hk; replace k with 0 by lia; rewrite Hp4a_o by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact (Hp3_p 0 ltac:(lia)).
        + intros k c Hk Hc; replace k with 0 by lia; destruct c as [|[|?]]; [exact Hp4a_0 | exact Hp4a_1 | lia].
        + intros r0 Hr0; rewrite Hp4a_o by (unfold tr_role, tr_n_roles_cta in *; lia); exact (Hp3_oob r0 Hr0).
        + intros s0 Hns; apply D7a; intros c0 stg x Hc0 Hpr Hstg Hx; exact (Hns 0 c0 stg x ltac:(lia) Hc0 Hpr Hstg Hx).
        + intros s0 rr re Hin; destruct (D8a s0 rr re Hin) as [H | (Hpr & c1 & stg & x & Hc1 & Hstg & -> & Hx & -> & Hle)];
            [left; exact H | right; split; [exact Hpr | exists 0, c1, stg, x; split_and; try assumption; try lia; reflexivity]].
        + intros k c Hk Hc; replace k with 0 by lia; exact (Dwqa c Hc).
        + intros k c1 c2 Hk Hc1 Hc2; replace k with 0 by lia; exact (K4ab c1 c2 Hc1 Hc2).
      - assert (Hop1_4a : forall c (isB : bool), c < 2 ->
          let ls := if isB then tr_opB_loc tp c s else tr_opA_loc tp c s in
          (exists we, sl_writer (es_slots st4a (tr_slot tp 1 ls)) = Some (tr_role 1 c, we) /\ we <= own_epoch st4a (tr_role 1 c)) /\
          (exists fn, kn_px ks4a (tr_slot tp 1 ls) = Some (tr_role 1 c, fn) /\ fn <= kn_fence ks4a (tr_role 1 c))).
        { intros c isB Hc ls_; unfold ls_; clear ls_; rewrite (proj1 (D6a _)), K4apx, K4af;
            destruct (Cop_s 1 c isB ltac:(lia) Hc) as [(we & Ew & Hle) (_ & Hpx)]; split;
            [exists we; split; [exact Ew | pose proof (Down_a (tr_role 1 c)); lia] | exact Hpx]. }
        assert (Hwq_4a1 : forall c, c < 2 ->
          rs_wgmma_pending_smem (es_roles st4a (tr_role 1 c)) = [] /\
          Forall2 (fun grp stg =>
            Forall (fun s0 => exists x, s0 = tr_slot tp 1 x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp))
            (rs_wgmma_queue (es_roles st4a (tr_role 1 c))) prev_q).
        { intros c Hc; destruct (Dwqoa (tr_role 1 c) ltac:(unfold tr_role, tr_n_roles_cta; lia) ltac:(unfold tr_role, tr_n_roles_cta; lia)) as [X1 X2];
            rewrite X1, X2; exact (Hwq_st3 1 c ltac:(lia) Hc). }
        destruct (tr_know_chunk_cons_wg_cta 1 t ck st4a ks4a p4a (tr_cons_from_chunk 1 0 t (S ck)) (tr_cons_from_chunk 1 1 t (S ck))
                    ltac:(lia) Ht Hck Hi4a Hks4a ltac:(rewrite D1a; exact C1) ltac:(rewrite D2a; exact C2) ltac:(rewrite D3a; exact C3) Hwq_4a1 Hop1_4a
                    ltac:(rewrite Hp4a_o by (unfold tr_role, tr_n_roles_cta; lia); exact (Hp3_c 1 0 ltac:(lia) ltac:(lia)))
                    ltac:(rewrite Hp4a_o by (unfold tr_role, tr_n_roles_cta; lia); exact (Hp3_c 1 1 ltac:(lia) ltac:(lia))))
          as (tr4b & st4b & ks4b & p4b & Hk4b & Hi4b & Hks4b & Hp4b_0 & Hp4b_1 & Hp4b_o & D1b & D2b & D3b & D4b & D5b & D6b & D7b & D8b & Dwqb & Dwqob & K4ba & K4bl & K4bb & K4bd & K4bn & K4be & K4bi & K4brf & K4bf & K4bpx & Down_b & Downo_b).
        exists (tr4a ++ tr4b), st4b, ks4b, p4b; split_and; try assumption;
          try (rewrite D1b, D1a; exact C1); try (rewrite D2b, D2a; exact C2); try (rewrite D3b, D3a; exact C3);
          try (rewrite D4b; exact D4a); try (rewrite D5b, D5a; exact C4);
          try (rewrite K4bd; exact K4ad); try (rewrite K4bn; exact K4an); try (rewrite K4be; exact K4ae);
          try (rewrite K4bi; exact K4ai); try (rewrite K4brf; exact K4arf); try (rewrite K4bf; exact K4af); try (rewrite K4bpx; exact K4apx).
        + eapply tr_ksched_trans; [exact Hk4a | exact Hk4b].
        + intros k Hk; rewrite Hp4b_o, Hp4a_o by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact (Hp3_p k Hk).
        + intros k c Hk Hc; destruct k as [|[|?]]; try lia;
            [rewrite Hp4b_o by (unfold tr_role, tr_n_roles_cta; lia); destruct c as [|[|?]]; [exact Hp4a_0 | exact Hp4a_1 | lia]
            |destruct c as [|[|?]]; [exact Hp4b_0 | exact Hp4b_1 | lia]].
        + intros r0 Hr0; rewrite Hp4b_o, Hp4a_o by (unfold tr_role, tr_n_roles_cta in *; lia); exact (Hp3_oob r0 Hr0).
        + intro s0; destruct (D6b s0) as [X1 X2]; destruct (D6a s0) as [Y1 Y2]; split; [exact (eq_trans X1 Y1) | exact (eq_trans X2 Y2)].
        + intros s0 Hns; rewrite D7b by (intros c0 stg x Hc0 Hpr Hstg Hx; exact (Hns 1 c0 stg x ltac:(lia) Hc0 Hpr Hstg Hx));
            apply D7a; intros c0 stg x Hc0 Hpr Hstg Hx; exact (Hns 0 c0 stg x ltac:(lia) Hc0 Hpr Hstg Hx).
        + intros s0 rr re Hin; destruct (D8b s0 rr re Hin) as [Hin4a | (Hpr & c1 & stg & x & Hc1 & Hstg & -> & Hx & -> & Hle)];
            [|right; split; [exact Hpr | exists 1, c1, stg, x; split_and; try assumption; try lia; reflexivity]].
          destruct (D8a s0 rr re Hin4a) as [Hin3 | (Hpr & c1 & stg & x & Hc1 & Hstg & -> & Hx & -> & Hle)];
            [left; exact Hin3 | right; split; [exact Hpr | exists 0, c1, stg, x; split_and; try assumption; try lia; try reflexivity; pose proof (Down_b (tr_role 0 c1)); lia]].
        + intros k c Hk Hc; destruct k as [|[|?]]; try lia;
            [destruct (Dwqob (tr_role 0 c) ltac:(unfold tr_role, tr_n_roles_cta; lia) ltac:(unfold tr_role, tr_n_roles_cta; lia)) as [X1 X2];
             rewrite X1, X2; exact (Dwqa c Hc)
            |exact (Dwqb c Hc)].
        + intros q0 f; eapply Nat.le_trans; [apply K4aa | apply K4ba].
        + intros q0 f; eapply Nat.le_trans; [apply K4al | apply K4bl].
        + intros k c1 c2 Hk Hc1 Hc2; destruct k as [|[|?]]; try lia;
            [eapply Nat.le_trans; [exact (K4ab c1 c2 Hc1 Hc2) | apply K4ba]
            |eapply Nat.le_trans; [exact (Down_a (tr_role 1 c1)) | exact (K4bb c1 c2 Hc1 Hc2)]].
        + intro q0; pose proof (Down_a q0); pose proof (Down_b q0); lia. }
    destruct Hwg_all as (tr4 & st4 & ks4 & p4 & Hk4 & Hi4 & Hks4 & Hp4_p & Hp4_c & Hp4_oob &
      D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & Dwq & K4a & K4l & K4b & K4d & K4n & K4e & K4i & K4rf & K4f & K4px & Down).
    (* 5. Assemble tr_lock_inv t (S ck) st4 ks4! *)
    assert (Hka_04 : forall q0 f, count_of (kn_all ks q0) f <= count_of (kn_all ks4 q0) f)
      by (intros q0 f; rewrite <- K1a; eapply Nat.le_trans; [apply K2a | eapply Nat.le_trans; [apply K3a | apply K4a]]).
    assert (Hkl_04 : forall q0 f, count_of (kn_lead ks q0) f <= count_of (kn_lead ks4 q0) f)
      by (intros q0 f; eapply Nat.le_trans; [apply K1lm | eapply Nat.le_trans; [apply K2l | eapply Nat.le_trans; [apply K3l | apply K4l]]]).
    exists (tr1 ++ tr2 ++ tr3 ++ tr4), st4, ks4, p4; split_and; try assumption.
    - eapply tr_ksched_trans; [exact Hk1 | eapply tr_ksched_trans; [exact Hk2 | eapply tr_ksched_trans; [exact Hk3 | exact Hk4]]].
    - constructor; try exact Hks4; try (split_and; assumption); try exact D5.
      + intro s0; rewrite (proj2 (D6 s0)); exact (C5 s0).
      + intros e v Hin; rewrite K4e in Hin; pose proof (C6 e v Hin); pose proof (Down env_r); lia.
      + intros k0 r0 Hk0 Hr0; rewrite K4i, K3i; exact (tlk_inits _ _ _ _ Hlk k0 r0 Hk0 Hr0).
      + intros q0 Hq0 k0 r0 Hk0 Hr0; destruct (tlk_all_mbar _ _ _ _ Hlk q0 Hq0 k0 r0 Hk0 Hr0) as (X1 & X2 & X3 & X4);
          split_and;
          [eapply knows_mbar_mono; [rewrite K4i, K3i; reflexivity | apply Hka_04 | exact X1]
          |eapply knows_mbar_mono; [rewrite K4i, K3i; reflexivity | apply Hka_04 | exact X2]
          |eapply knows_mbar_mono; [rewrite K4i, K3i; reflexivity | apply Hkl_04 | exact X3]
          |eapply knows_mbar_mono; [rewrite K4i, K3i; reflexivity | apply Hkl_04 | exact X4]].
      + intros k0 r0 Hk0 Hr0; rewrite Hg_S, D4, (Cfull k0 r0 Hk0 Hr0), B4; exact (Afull k0 r0 Hk0 Hr0).
      + intros k0 r0 Hk0 Hr0; rewrite Hg_S, D4, K4d; destruct (Nat.eqb_spec r0 r) as [->|Hner].
        * rewrite Hrev_S; destruct (Cempty_r k0 Hk0) as (mb & Emb & E1 & E2 & E3 & E4 & E5 & E6 & E7 & K1 & K2 & K3 & K4 & K5);
            exists mb; split_and; try assumption; intros p' Ep'; injection Ep' as <-; split_and; try assumption;
            [intros x Hx; unfold knows_readers, knows_read_fences; rewrite (D7 _ (fun k1 c1 stg1 x1 _ Hc1 _ Hstg1 Hx1 => Hraw_ne_op_any k0 r x k1 c1 stg1 x1 Hr Hx Hc1 (Hprev_q_lt stg1 Hstg1) Hx1)), K4rf; exact (K4 x Hx)
            |intros Hcl x Hx; unfold knows_readers, knows_read_fences; rewrite (D7 _ (fun k1 c1 stg1 x1 _ Hc1 _ Hstg1 Hx1 => Hraw_ne_op_any (1 - k0) r x k1 c1 stg1 x1 Hr Hx Hc1 (Hprev_q_lt stg1 Hstg1) Hx1)), K4rf; exact (K5 Hcl x Hx)].
        * rewrite (rev_of_S_other SR g r0 ltac:(lia) Hr0 Hner);
            destruct (Cempty_o k0 r0 Hk0 Hr0 Hner) as [-> ->]; rewrite B4, K2d;
            destruct (Aempty k0 r0 Hk0 Hr0) as [-> ->];
            destruct (tlk_empty_ph _ _ _ _ Hlk k0 r0 Hk0 Hr0) as (mb & Emb & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8);
            exists mb; split_and; try assumption; intros p' Ep'; destruct (E8 p' Ep') as (M1 & M2 & M3 & M4 & M5); split_and; try assumption.
          -- intros x Hx; unfold knows_readers, knows_read_fences;
               rewrite (D7 _ (fun k1 c1 stg1 x1 _ Hc1 _ Hstg1 Hx1 => Hraw_ne_op_any k0 r0 x k1 c1 stg1 x1 Hr0 Hx Hc1 (Hprev_q_lt stg1 Hstg1) Hx1)), K4rf,
                       (proj1 (Craw_o k0 r0 x Hk0 Hr0 Hner Hx)), (proj2 (Craw_o k0 r0 x Hk0 Hr0 Hner Hx)),
                       (Bslo _ (fun k1 c1 stg1 x1 _ Hc1 Hstg1 Hx1 => Hraw_ne_op_any k0 r0 x k1 c1 stg1 x1 Hr0 Hx Hc1 (Hwq_ret_lt stg1 Hstg1) Hx1)), Aslo, K2rf, K1rf;
               [exact (M4 x Hx) | intros k1 x1 Hk1_ Hx1 Heq; destruct (tr_slot_inj tp P Hwf k0 x k1 x1 (tr_raw_slot_lt_S tp P r0 x Hr0 Hx) (tr_raw_slot_lt_S tp P r x1 Hr Hx1) Heq) as [_ El];
                unfold tr_raw_stage_slots, tr_rawA_loc, tr_rawB0_loc, tr_rawB1_loc in Hx, Hx1; destruct (tr_clustered tp); [destruct Hx as [<-|[<-|[<-|[]]]]; destruct Hx1 as [<-|[<-|[<-|[]]]]; lia | destruct Hx as [<-|[<-|[]]]; destruct Hx1 as [<-|[<-|[]]]; lia]].
          -- intros Hcl x Hx; assert (Hk1_ : 1 - k0 < NC) by (unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia);
               unfold knows_readers, knows_read_fences;
               rewrite (D7 _ (fun k1 c1 stg1 x1 _ Hc1 _ Hstg1 Hx1 => Hraw_ne_op_any (1 - k0) r0 x k1 c1 stg1 x1 Hr0 Hx Hc1 (Hprev_q_lt stg1 Hstg1) Hx1)), K4rf,
                       (proj1 (Craw_o (1 - k0) r0 x Hk1_ Hr0 Hner Hx)), (proj2 (Craw_o (1 - k0) r0 x Hk1_ Hr0 Hner Hx)),
                       (Bslo _ (fun k1 c1 stg1 x1 _ Hc1 Hstg1 Hx1 => Hraw_ne_op_any (1 - k0) r0 x k1 c1 stg1 x1 Hr0 Hx Hc1 (Hwq_ret_lt stg1 Hstg1) Hx1)), Aslo, K2rf, K1rf;
               [exact (M5 Hcl x Hx) | intros k1 x1 Hk1' Hx1 Heq; destruct (tr_slot_inj tp P Hwf (1 - k0) x k1 x1 (tr_raw_slot_lt_S tp P r0 x Hr0 Hx) (tr_raw_slot_lt_S tp P r x1 Hr Hx1) Heq) as [_ El];
                unfold tr_raw_stage_slots, tr_rawA_loc, tr_rawB0_loc, tr_rawB1_loc in Hx, Hx1; rewrite Hcl in Hx, Hx1; destruct Hx as [<-|[<-|[<-|[]]]]; destruct Hx1 as [<-|[<-|[<-|[]]]]; lia].
      + intros k0 r0 Hk0 Hr0; rewrite Hg_S; destruct (Nat.eqb_spec r0 r) as [->|Hner];
          [rewrite Hrev_S; pose proof (K1lme k0 Hk0); pose proof (K2l (tr_prod k0) (FPhase (tr_mempty tp k0 r))); pose proof (K3l (tr_prod k0) (FPhase (tr_mempty tp k0 r))); pose proof (K4l (tr_prod k0) (FPhase (tr_mempty tp k0 r))); lia
          |rewrite (rev_of_S_other SR g r0 ltac:(lia) Hr0 Hner); pose proof (tlk_prod_know _ _ _ _ Hlk k0 r0 Hk0 Hr0) as Hpk; fold g in Hpk; pose proof (Hkl_04 (tr_prod k0) (FPhase (tr_mempty tp k0 r0))); lia].
      + intros k0 c0 r0 Hk0 Hc0 Hr0; rewrite Hg_S; destruct (Nat.eqb_spec r0 r) as [->|Hner];
          [rewrite Hrev_S; eapply Nat.le_trans; [exact (K3kmf k0 c0 Hk0 Hc0) | apply K4a]
          |rewrite (rev_of_S_other SR g r0 ltac:(lia) Hr0 Hner); eapply Nat.le_trans; [exact (tlk_cons_know _ _ _ _ Hlk k0 c0 r0 Hk0 Hc0 Hr0) | apply Hka_04]].
      + intros k0 r0 x Hk0 Hr0 Hx s0_; unfold s0_; clear s0_; rewrite Hg_S, K4rf, (proj1 (D6 _)); destruct (Nat.eqb_spec r0 r) as [->|Hner].
        * rewrite Hrev_S, (Craw_r k0 x Hk0 Hx); split_and;
            [intros f0 n0 Hin; rewrite K4f; exact (K3rf_r k0 x f0 n0 Hk0 Hx Hin)
            |discriminate
            |intros p' Ep'; injection Ep' as <-; destruct (Hraw2 k0 x Hk0 Hx) as (e & Ew & _ & Ef); exists e; split; [exact Ew | rewrite K4e; exact (C7 e _ Ef)]].
        * rewrite (rev_of_S_other SR g r0 ltac:(lia) Hr0 Hner), (proj1 (Craw_o k0 r0 x Hk0 Hr0 Hner Hx)), (proj2 (Craw_o k0 r0 x Hk0 Hr0 Hner Hx)), K2rf, K1rf;
            assert (Hsl_r0 : es_slots st1 (tr_slot tp k0 x) = es_slots st (tr_slot tp k0 x))
              by (apply Aslo; intros k1 x1 Hk1_ Hx1 Heq; destruct (tr_slot_inj tp P Hwf k0 x k1 x1 (tr_raw_slot_lt_S tp P r0 x Hr0 Hx) (tr_raw_slot_lt_S tp P r x1 Hr Hx1) Heq) as [_ El];
                  unfold tr_raw_stage_slots, tr_rawA_loc, tr_rawB0_loc, tr_rawB1_loc in Hx, Hx1; destruct (tr_clustered tp); [destruct Hx as [<-|[<-|[<-|[]]]]; destruct Hx1 as [<-|[<-|[<-|[]]]]; lia | destruct Hx as [<-|[<-|[]]]; destruct Hx1 as [<-|[<-|[]]]; lia]);
            destruct (tlk_raw_slot _ _ _ _ Hlk k0 r0 x Hk0 Hr0 Hx) as (Hr_rf & Hr_z & Hr_p); split_and.
          -- intros f0 n0 Hin; destruct (Hr_rf f0 n0 Hin) as (c0 & Hc0 & -> & Hlf); exists c0; split_and; [exact Hc0 | reflexivity | rewrite K4f; pose proof (K3fm (tr_role k0 c0)); rewrite K2f, K1f in H; lia].
          -- intro Hz; destruct (Hr_z Hz) as (Z1 & Z2 & Z3);
               rewrite (Bslo _ (fun k1 c1 stg1 x1 _ Hc1 Hstg1 Hx1 => Hraw_ne_op_any k0 r0 x k1 c1 stg1 x1 Hr0 Hx Hc1 (Hwq_ret_lt stg1 Hstg1) Hx1)), Hsl_r0,
                       (D7 _ (fun k1 c1 stg1 x1 _ Hc1 _ Hstg1 Hx1 => Hraw_ne_op_any k0 r0 x k1 c1 stg1 x1 Hr0 Hx Hc1 (Hprev_q_lt stg1 Hstg1) Hx1)),
                       (proj1 (Craw_o k0 r0 x Hk0 Hr0 Hner Hx)),
                       (Bslo _ (fun k1 c1 stg1 x1 _ Hc1 Hstg1 Hx1 => Hraw_ne_op_any k0 r0 x k1 c1 stg1 x1 Hr0 Hx Hc1 (Hwq_ret_lt stg1 Hstg1) Hx1)), Hsl_r0; split_and; assumption.
          -- intros p' Ep'; destruct (Hr_p p' Ep') as (e & Ew & Ef); exists e;
               rewrite (proj1 (B6 _)), Hsl_r0, K4e; split; [exact Ew | apply C7; rewrite K2e; exact (A7 e _ Ef)].
      + intros k0 c0 s0 isB Hk0 Hc0 Hs0 ls_ sl_; unfold sl_, ls_; clear sl_ ls_; rewrite (proj1 (D6 _)); destruct (Nat.eqb_spec s0 s) as [->|Hnes].
        * (* s0 = s: written & bar1'd in this chunk! *)
          destruct (Cop_s k0 c0 isB Hk0 Hc0) as [(we & Ew & Hle) (Hrd3_nil & _)]; split.
          -- intros wr we0 Hw; destruct isB; (cbv iota in Hw, Ew; rewrite Ew in Hw; injection Hw as <- <-; split; [reflexivity | intros c' Hc'; eapply Nat.le_trans; [exact Hle | exact (K4b k0 c0 c' Hk0 Hc0 Hc')]]).
          -- intros rr re Hin; destruct (D8 _ rr re Hin) as [Hin3 | (Hpr & k1 & c1 & stg1 & x1 & Hk1_ & Hc1 & Hstg1 & Heqs & Hx1 & -> & Hle1)];
               [destruct isB; cbv iota in Hin3, Hrd3_nil; rewrite Hrd3_nil in Hin3; destruct Hin3|].
             destruct (tr_slot_inj tp P Hwf k0 _ k1 x1 (tr_op_slot_lt_S tp P c0 s isB Hc0 Hs) (proj2 (tr_op_wgmma_slot_lt tp c1 stg1 x1 Hwf Hc1 (Hprev_q_lt stg1 Hstg1) Hx1)) Heqs) as [<- _].
             exists c1; split_and; try assumption; try reflexivity;
               intros [Hz | [_ Heq]]; [discriminate | exfalso; rewrite Hg_S in Heq; exact (mod_S_neq g OP ltac:(lia) Heq)].
        * (* s0 <> s: untouched by round, and bar1'd before any promo wait! *)
          assert (Hsl3 : es_slots st3 (tr_slot tp k0 (if isB return slot_id then tr_opB_loc tp c0 s0 else tr_opA_loc tp c0 s0)) = es_slots st2 (tr_slot tp k0 (if isB return slot_id then tr_opB_loc tp c0 s0 else tr_opA_loc tp c0 s0)))
            by (exact (Cop_o k0 c0 s0 isB Hk0 Hc0 Hs0 Hnes)).
          assert (Hsl1 : es_slots st1 (tr_slot tp k0 (if isB return slot_id then tr_opB_loc tp c0 s0 else tr_opA_loc tp c0 s0)) = es_slots st (tr_slot tp k0 (if isB return slot_id then tr_opB_loc tp c0 s0 else tr_opA_loc tp c0 s0)))
            by (apply Aslo; intros k1 x1 Hk1_ Hx1 Heq; destruct (tr_slot_inj tp P Hwf k0 _ k1 x1 (tr_op_slot_lt_S tp P c0 s0 isB Hc0 Hs0) (tr_raw_slot_lt_S tp P r x1 Hr Hx1) Heq) as [_ El];
                pose proof (tr_op_slot_bounds tp P c0 s0 isB Hc0 Hs0); pose proof (tr_raw_slot_bounds tp P r x1 Hr Hx1); cbv zeta in *; destruct isB; lia).
          destruct (tlk_op_slot _ _ _ _ Hlk k0 c0 s0 isB Hk0 Hc0 Hs0) as [Ow Or]; split.
          -- intros wr we Hw; rewrite Hsl3, (proj1 (B6 _)), Hsl1 in Hw; destruct (Ow wr we Hw) as [-> Hwe];
               split; [reflexivity | intros c' Hc'; eapply Nat.le_trans; [exact (Hwe c' Hc') | apply Hka_04]].
          -- intros rr re Hin; destruct (D8 _ rr re Hin) as [Hin3 | (Hpr & k1 & c1 & stg1 & x1 & Hk1_ & Hc1 & Hstg1 & Heqs & Hx1 & -> & Hle1)].
             ++ rewrite Hsl3 in Hin3; destruct (Brd _ rr re Hin3) as [Hin1 | (k1 & c1 & stg1 & x1 & Hk1_ & Hc1 & Hstg1 & Heqs & Hx1 & -> & Hle2 & _)].
                ** rewrite Hsl1 in Hin1; destruct (Or rr re Hin1) as (c' & Hc' & -> & Hle & _); exists c';
                     assert (Hle3 : re <= own_epoch st3 (tr_role k0 c'))
                       by (pose proof (Aown (tr_role k0 c')); pose proof (Bown (tr_role k0 c')); pose proof (Cown (tr_role k0 c')); lia);
                     split_and; [exact Hc' | reflexivity | pose proof (Down (tr_role k0 c')); lia | intros _ c2 Hc2; eapply Nat.le_trans; [exact Hle3 | exact (K4b k0 c' c2 Hk0 Hc' Hc2)]].
                ** destruct (tr_slot_inj tp P Hwf k0 _ k1 x1 (tr_op_slot_lt_S tp P c0 s0 isB Hc0 Hs0) (proj2 (tr_op_wgmma_slot_lt tp c1 stg1 x1 Hwf Hc1 (Hwq_ret_lt stg1 Hstg1) Hx1)) Heqs) as [<- _].
                   exists c1; assert (Hle3 : re <= own_epoch st3 (tr_role k0 c1)) by (pose proof (Cown (tr_role k0 c1)); lia);
                     split_and; [exact Hc1 | reflexivity | pose proof (Down (tr_role k0 c1)); lia | intros _ c2 Hc2; eapply Nat.le_trans; [exact Hle3 | exact (K4b k0 c1 c2 Hk0 Hc1 Hc2)]].
             ++ pose proof (Hprev_q_lt stg1 Hstg1) as Hstg1_lt.
                destruct (tr_slot_inj tp P Hwf k0 _ k1 x1 (tr_op_slot_lt_S tp P c0 s0 isB Hc0 Hs0) (proj2 (tr_op_wgmma_slot_lt tp c1 stg1 x1 Hwf Hc1 Hstg1_lt Hx1)) Heqs) as [<- El].
                assert (Hs0_eq : s0 = stg1) by (exact (Hop_loc_eq_stg c0 s0 isB c1 stg1 x1 Hc0 Hs0 Hc1 Hstg1_lt Hx1 El)).
                exists c1; split_and; try assumption; try reflexivity;
                  intros [Hz | [_ Heq]]; [discriminate | exfalso; rewrite Hg_S in Heq].
                assert (Hsp : tr_split tp = true) by (unfold tr_do_promo in Hpr; apply andb_prop in Hpr as [Hsp _]; exact Hsp).
                assert (HOP3 : OP = 3) by (unfold OP; rewrite (tr_HOP tp Hwf), Hsp; reflexivity).
                unfold prev_q in Hstg1; destruct ((ck =? 0) || tr_do_promo tp C (ck - 1)) eqn:E0; cbn [app In] in Hstg1.
                ** destruct Hstg1 as [Estg | []]; subst stg1; apply (mod_S_neq g OP ltac:(lia)); unfold s in Hs0_eq; congruence.
                ** destruct Hstg1 as [Estg | [Estg | []]]; [|subst stg1; apply (mod_S_neq g OP ltac:(lia)); unfold s in Hs0_eq; congruence].
                   assert (Hck1 : 1 <= ck) by (destruct ck; cbn in E0; [discriminate | lia]).
                   apply (mod3_S_sub1_neq g ltac:(unfold g; lia)); rewrite <- HOP3; congruence.
      + intros k0 c0 Hk0 Hc0; destruct (Dwq k0 c0 Hk0 Hc0) as [Hpd Hqf]; split; [exact Hpd | intros _; exact Hqf].
  Qed.

  (** Run [count] consecutive chunks of tile [t] starting at [ck]. *)
  Lemma tr_know_chunks : forall t ck count st ks p,
    t < T -> ck + count <= C ->
    tr_inv tp P st p ->
    tr_lock_inv t ck st ks ->
    (forall k, k < NC -> p (tr_prod k) = tr_prod_from_chunk k (t * C + ck)) ->
    (forall k c, k < NC -> c < 2 -> p (tr_role k c) = tr_cons_from_chunk k c t ck) ->
    (forall r, NC * tr_n_roles_cta <= r -> p r = []) ->
    exists tr st' ks' p',
      tr_ksched tp st ks p tr st' ks' p' /\
      tr_inv tp P st' p' /\
      tr_lock_inv t (ck + count) st' ks' /\
      (forall k, k < NC -> p' (tr_prod k) = tr_prod_from_chunk k (t * C + (ck + count))) /\
      (forall k c, k < NC -> c < 2 -> p' (tr_role k c) = tr_cons_from_chunk k c t (ck + count)) /\
      (forall r, NC * tr_n_roles_cta <= r -> p' r = []).
  Proof.
    intros t ck count; revert ck; induction count as [|cnt IH]; intros ck st ks p Ht Hle Hinv Hlk Hpp Hpc Hoob.
    - replace (ck + 0) with ck by lia; exists [], st, ks, p; split_and; try exact (TrKsNil _ _ _ _); assumption.
    - destruct (tr_know_chunk t ck st ks p Ht ltac:(lia) Hinv Hlk Hpp Hpc Hoob)
        as (tr1 & st1 & ks1 & p1 & Hk1 & Hi1 & Hl1 & Hp1_p & Hp1_c & Hp1_o).
      replace (S (t * C + ck)) with (t * C + S ck) in Hp1_p by lia.
      destruct (IH (S ck) st1 ks1 p1 Ht ltac:(lia) Hi1 Hl1 Hp1_p Hp1_c Hp1_o)
        as (tr2 & st2 & ks2 & p2 & Hk2 & Hi2 & Hl2 & Hp2_p & Hp2_c & Hp2_o).
      replace (ck + S cnt) with (S ck + cnt) by lia.
      exists (tr1 ++ tr2), st2, ks2, p2; split_and; try assumption; eapply tr_ksched_trans; [exact Hk1 | exact Hk2].
  Qed.

  (** ** 6. Tile Drain, Vote, Epilogue, and Tile Loop *)

  (** Helper: [tr_inv] implies every vote slot has [sl_writer = None /\ sl_readers = []]. *)
  Lemma tr_inv_vote_slot_clean : forall st p r_act a rest k c p_par (isB : bool),
    tr_inv tp P st p ->
    r_act < NC * tr_n_roles_cta -> p r_act = a :: rest ->
    k < NC -> c < 2 -> p_par < 2 ->
    let ls := if isB then tr_voteB_loc tp c p_par else tr_voteA_loc tp c p_par in
    sl_writer (es_slots st (tr_slot tp k ls)) = None /\
    sl_readers (es_slots st (tr_slot tp k ls)) = [].
  Proof.
    intros st p r_act a rest k c p_par isB (ppc & cpc & gp & Hbody) Hra Hp Hk Hc Hpp ls.
    destruct gp as [|[|[|?]]].
    - destruct (ti_phase0 _ _ _ _ _ _ _ Hbody eq_refl) as (_ & _ & Hsl & _);
        rewrite Hsl; split; reflexivity.
    - destruct (ti_phase1 _ _ _ _ _ _ _ Hbody eq_refl) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Q10 & _).
      pose proof (Q10 k c p_par isB Hk Hc Hpp) as Q10'; cbv zeta in Q10'; fold ls in Q10'.
      destruct (vote_gen _ _ _ _); [rewrite Q10'; split; reflexivity|].
      destruct Q10' as (stmp & rds & Esl & _); rewrite Esl; split; reflexivity.
    - exfalso; destruct (ti_phase2 _ _ _ _ _ _ _ Hbody eq_refl) as (_ & Hp2 & Hc2 & _).
      destruct (tr_role_decomp tp P r_act Hra) as [(k0 & Hk0 & ->) | (k0 & c0 & Hk0 & Hc0 & ->)].
      + pose proof (ti_progs_prod _ _ _ _ _ _ _ Hbody k0 Hk0) as Hpp0; rewrite (Hp2 k0 Hk0) in Hpp0; cbn in Hpp0; congruence.
      + pose proof (ti_progs_cons _ _ _ _ _ _ _ Hbody k0 c0 Hk0 Hc0) as Hpc0; rewrite (Hc2 k0 c0 Hk0 Hc0) in Hpc0; cbn in Hpc0; congruence.
    - exfalso; pose proof (ti_gphase_bound _ _ _ _ _ _ _ Hbody); destruct (tr_clustered tp); lia.
  Qed.

  (** Helper: [tr_inv] implies consumer [(k, c)]'s private bulk slot is owned only by [(k, c)]. *)
  Lemma tr_inv_bulk_slot_owner : forall st p a rest k c,
    tr_inv tp P st p ->
    k < NC -> c < 2 -> p (tr_role k c) = a :: rest ->
    let bsl := es_slots st (tr_bulk_slot tp k c) in
    (forall wr we, sl_writer bsl = Some (wr, we) -> wr = tr_role k c /\ we <= own_epoch st (tr_role k c)) /\
    (forall rr re, In (rr, re) (sl_readers bsl) -> rr = tr_role k c /\ re <= own_epoch st (tr_role k c)).
  Proof.
    intros st p a rest k c (ppc & cpc & gp & Hbody) Hk Hc Hp bsl.
    destruct gp as [|[|[|?]]].
    - destruct (ti_phase0 _ _ _ _ _ _ _ Hbody eq_refl) as (_ & _ & Hsl & _);
        unfold bsl; rewrite Hsl; split; [intros ? ? H; discriminate | intros ? ? []].
    - destruct (ti_phase1 _ _ _ _ _ _ _ Hbody eq_refl) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Q12 & _).
      destruct (Q12 k c Hk Hc) as (_ & _ & _ & _ & _ & C6 & C7 & _); split; [exact C6 | exact C7].
    - exfalso; destruct (ti_phase2 _ _ _ _ _ _ _ Hbody eq_refl) as (_ & _ & Hc2 & _).
      pose proof (ti_progs_cons _ _ _ _ _ _ _ Hbody k c Hk Hc) as Hpc0; rewrite (Hc2 k c Hk Hc) in Hpc0; cbn in Hpc0; congruence.
    - exfalso; pose proof (ti_gphase_bound _ _ _ _ _ _ _ Hbody); destruct (tr_clustered tp); lia.
  Qed.

  (** Helper: run a single consumer's optional [ActWgmmaWait 0] (when [negb tr_split]) at chunk [C]. *)
  Lemma tr_know_tile_drain_one : forall k c t st ks p tail,
    k < NC -> c < 2 ->
    tr_inv tp P st p ->
    tr_lock_inv t C st ks ->
    p (tr_role k c) = (if negb (tr_split tp) then [ActWgmmaWait (tr_role k c) 0] else []) ++ tail ->
    exists tr st' p',
      tr_ksched tp st ks p tr st' ks p' /\
      tr_inv tp P st' p' /\
      tr_lock_inv t C st' ks /\
      (forall q, p' q = set_prog p (tr_role k c) tail q) /\
      rs_wgmma_queue (es_roles st' (tr_role k c)) = [] /\
      rs_wgmma_pending_smem (es_roles st' (tr_role k c)) = [] /\
      (forall q, q <> tr_role k c ->
        rs_wgmma_queue (es_roles st' q) = rs_wgmma_queue (es_roles st q) /\
        rs_wgmma_pending_smem (es_roles st' q) = rs_wgmma_pending_smem (es_roles st q)).
  Proof.
    intros k c t st ks p tail Hk Hc Hinv Hlk Hpr.
    destruct (tr_split tp) eqn:Hsp; cbn [negb app] in Hpr.
    - destruct (tlk_wq _ _ _ _ Hlk k c Hk Hc) as [Hpd Hqf].
      pose proof (Hqf (or_intror Hsp)) as Hq2.
      assert (Hewq : tr_expected_wq t C = []).
      { unfold tr_expected_wq, tr_do_promo; rewrite Hsp, Nat.eqb_refl, Bool.orb_true_r; cbn [andb];
          rewrite Bool.orb_true_r; reflexivity. }
      rewrite Hewq in Hq2; destruct (rs_wgmma_queue (es_roles st (tr_role k c))) eqn:Hq_nil; [|inversion Hq2].
      exists [], st, p; split_and; try assumption; try exact (TrKsNil _ _ _ _);
        [intro q; unfold set_prog; destruct (Nat.eqb_spec q (tr_role k c)) as [->|]; [exact Hpr | reflexivity]
        |intros q _; split; reflexivity].
    - set (rid := tr_role k c); set (aw := ActWgmmaWait rid 0).
      assert (Hrd : tr_ready tp st p aw (set_prog p rid tail)) by (eapply tr_ready_role; [exact Hpr | reflexivity]).
      destruct (tr_inv_step tp P Hwf Hpok st p aw _ Hinv Hrd) as [Hne Hnext].
      destruct (non_trywait_step_some st aw I Hne) as [st1 Hs1].
      specialize (Hnext st1 Hs1).
      assert (Htc : tr_teach tp st st1 ks aw = ks) by (unfold tr_teach, aw; destruct (tr_clustered tp); reflexivity).
      assert (Hks1 : ks_ok st1 ks) by (pose proof (tr_ks_ok_step tp st aw st1 ks Hs1 (tlk_ks_ok _ _ _ _ Hlk)) as H; rewrite Htc in H; exact H).
      assert (Hret_op : forall s0,
        In s0 (concat (map wg_smem_slots (firstn (length (rs_wgmma_queue (es_roles st rid)) - 0) (rs_wgmma_queue (es_roles st rid))))) ->
        exists stg x, stg < OP /\ s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)).
      { intros s0 Hin; exact (tr_inv_wgmma_queue_all_op st p aw tail k c _ s0 Hinv Hk Hc Hpr Hin). }
      assert (Hstep :
        es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
        es_role_threads st1 = es_role_threads st /\ es_mbars st1 = es_mbars st /\
        es_unfenced st1 = es_unfenced st /\
        (forall s0, sl_writer (es_slots st1 s0) = sl_writer (es_slots st s0) /\
                    sl_proxy (es_slots st1 s0) = sl_proxy (es_slots st s0)) /\
        (forall k0 r0 x0, r0 < SR -> In x0 (tr_raw_stage_slots tp r0) ->
                    es_slots st1 (tr_slot tp k0 x0) = es_slots st (tr_slot tp k0 x0)) /\
        (forall s0 rr re, In (rr, re) (sl_readers (es_slots st1 s0)) ->
          In (rr, re) (sl_readers (es_slots st s0)) \/
          (exists stg x, stg < OP /\ s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg) /\
            rr = rid /\ re = own_epoch st1 rid)) /\
        rs_wgmma_queue (es_roles st1 rid) = [] /\
        rs_wgmma_pending_smem (es_roles st1 rid) = rs_wgmma_pending_smem (es_roles st rid) /\
        (forall q0, q0 <> rid ->
          rs_wgmma_queue (es_roles st1 q0) = rs_wgmma_queue (es_roles st q0) /\
          rs_wgmma_pending_smem (es_roles st1 q0) = rs_wgmma_pending_smem (es_roles st q0)) /\
        (forall q0, own_epoch st q0 <= own_epoch st1 q0)).
      { unfold epoch_step in Hs1; destruct (act_wf st aw); [|discriminate]; unfold aw in Hs1; cbn [epoch_step_core] in Hs1;
          injection Hs1 as Hs1_eq.
        set (rs := es_roles st rid).
        set (vc' := vc_inc rid (rs_vc rs)).
        set (ret_l := concat (map wg_smem_slots (firstn (length (rs_wgmma_queue rs) - 0) (rs_wgmma_queue rs)))).
        set (st_mid := upd_role st rid (mk_role_state vc' (rs_cp_queue rs) (rs_cp_pending rs) (skipn (length (rs_wgmma_queue rs) - 0) (rs_wgmma_queue rs)) (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs) (rs_bulk_queue rs) (rs_bulk_pending rs))).
        destruct (fold_left_wgmma_wait rid (vc' rid) ret_l st_mid) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
        match type of F6 with es_roles ?sf = _ => set (st_f := sf) in *; assert (Hst_eq : st1 = st_f) by (rewrite <- Hs1_eq; reflexivity); rewrite Hst_eq; clear Hst_eq Hs1_eq end.
        split_and; try exact F1; try exact F2; try exact F3; try exact F4; try exact F5; try exact F7.
        - intros k0 r0 x0 Hr0 Hx0; apply F8; intro Hin; destruct (Hret_op _ Hin) as (stg & x & Hstg & Heq & Hx);
            destruct (tr_slot_inj tp P Hwf k0 x0 k x (tr_raw_slot_lt_S tp P r0 x0 Hr0 Hx0) (proj2 (tr_op_wgmma_slot_lt tp c stg x Hwf Hc Hstg Hx)) Heq) as [_ El];
            pose proof (tr_raw_slot_bounds tp P r0 x0 Hr0 Hx0); pose proof (tr_op_wgmma_slot_lt tp c stg x Hwf Hc Hstg Hx); lia.
        - intros s0 rr re Hin; destruct (F9 s0 rr re Hin) as [Hin0 | (Hrr & Hre & Hin_r)]; [left; exact Hin0|].
          destruct (Hret_op s0 Hin_r) as (stg & x & Hstg & -> & Hx); right; exists stg, x; split_and; try assumption; try reflexivity.
          unfold own_epoch; rewrite F6; unfold st_mid; rewrite upd_role_same; exact Hre.
        - rewrite F6; unfold st_mid; rewrite upd_role_same; cbn [rs_wgmma_queue]; rewrite Nat.sub_0_r, skipn_all; reflexivity.
        - rewrite F6; unfold st_mid; rewrite upd_role_same; reflexivity.
        - intros q0 Hq0; rewrite F6; unfold st_mid; rewrite upd_role_other by exact Hq0; split; reflexivity.
        - intro q0; unfold own_epoch; rewrite F6; unfold st_mid;
            destruct (Nat.eqb_spec q0 rid) as [->|Hne0]; [rewrite upd_role_same; cbn [rs_vc]; unfold vc', vc_inc, rs; rewrite Nat.eqb_refl; lia | rewrite upd_role_other by exact Hne0; lia]. }
      destruct Hstep as (M1 & M2 & M3 & M4 & M5 & M6 & Mraw & Mrd & Mq_nil & Mpd_r & Mqo & M7).
      exists [(aw, tr_act_phase tp st aw)], st1, (set_prog p rid tail); split_and; try assumption; try reflexivity.
      + eapply tr_ksched_one_eq; [exact Hrd | exact Hs1 | unfold tr_needs_met, aw; destruct (tr_clustered tp); reflexivity | exact Htc].
      + constructor; try exact Hks1; try (rewrite M1, M2, M3; exact (tlk_meta _ _ _ _ Hlk));
          try (rewrite M5; exact (tlk_unfenced _ _ _ _ Hlk));
          try exact (tlk_inits _ _ _ _ Hlk); try exact (tlk_all_mbar _ _ _ _ Hlk);
          try exact (tlk_prod_know _ _ _ _ Hlk); try exact (tlk_cons_know _ _ _ _ Hlk).
        * intro s0; rewrite (proj2 (M6 s0)); exact (tlk_no_gen _ _ _ _ Hlk s0).
        * intros e v Hin; pose proof (tlk_env_bound _ _ _ _ Hlk e v Hin); pose proof (M7 env_r); lia.
        * intros k0 r0 Hk0 Hr0; rewrite M4; exact (tlk_full_ph _ _ _ _ Hlk k0 r0 Hk0 Hr0).
        * intros k0 r0 Hk0 Hr0; rewrite M4; destruct (tlk_empty_ph _ _ _ _ Hlk k0 r0 Hk0 Hr0) as (mb & Emb & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8);
            exists mb; split_and; try assumption; intros p' Ep'; destruct (E8 p' Ep') as (A1 & A2 & A3 & A4 & A5); split_and; try assumption;
            [intros x Hx; unfold knows_readers; rewrite (Mraw k0 r0 x Hr0 Hx); exact (A4 x Hx)
            |intros Hcl x Hx; unfold knows_readers; rewrite (Mraw (1 - k0) r0 x Hr0 Hx); exact (A5 Hcl x Hx)].
        * intros k0 r0 x Hk0 Hr0 Hx; cbv zeta; rewrite (Mraw k0 r0 x Hr0 Hx); exact (tlk_raw_slot _ _ _ _ Hlk k0 r0 x Hk0 Hr0 Hx).
        * intros k0 c0 s0 isB Hk0 Hc0 Hs0; cbv zeta; rewrite (proj1 (M6 _));
            destruct (tlk_op_slot _ _ _ _ Hlk k0 c0 s0 isB Hk0 Hc0 Hs0) as [Ow Or]; split; [exact Ow|];
            intros rr re Hin; destruct (Mrd _ rr re Hin) as [Hin0 | (stg & x & Hstg & Heq & Hx & -> & ->)].
          -- destruct (Or rr re Hin0) as (c' & Hc' & Err & Hle & Hkn); exists c';
               pose proof (M7 rr); split_and; try assumption; lia.
          -- destruct (tr_slot_inj tp P Hwf k0 _ k x (tr_op_slot_lt_S tp P c0 s0 isB Hc0 Hs0) (proj2 (tr_op_wgmma_slot_lt tp c stg x Hwf Hc Hstg Hx)) Heq) as [<- _];
               exists c; split_and; [exact Hc | reflexivity | lia | intros [Hz | [Hlt _]]; [pose proof tr_HC_pos; lia | lia]].
        * intros k0 c0 Hk0 Hc0; split.
          -- destruct (Nat.eqb_spec (tr_role k0 c0) rid) as [Heq | Hne0];
               [rewrite Heq, Mpd_r; exact (proj1 (tlk_wq _ _ _ _ Hlk k c Hk Hc))
               |rewrite (proj2 (Mqo _ Hne0)); exact (proj1 (tlk_wq _ _ _ _ Hlk k0 c0 Hk0 Hc0))].
          -- intros [Hlt | Htr]; [lia | congruence].
      + rewrite Mpd_r; exact (proj1 (tlk_wq _ _ _ _ Hlk k c Hk Hc)).
  Qed.

End TrKnow.
