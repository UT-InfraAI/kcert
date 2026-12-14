(** * Initial state, counter arithmetic, and Phase-0 preservation for 2-CTA Cluster Direct-RNE (KCert #1702 Part 2)

    Proves:
    - Injectivity/disjointness of doubled-id roles, slots, mbarriers, and barriers;
    - State update and barrier vector-clock monotonicity helpers;
    - [cld_inv_init]: initial state [(cld_st0 cp, cld_progs cp P)] satisfies [cld_inv];
    - [cld_step_phase0]: every [cluster_ready] move in [gphase = 0] is non-error and preserves [cld_inv].

    Definitions and proofs only; no hardware hypothesis, no axiom. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxClusterSched PtxClusterPhases PtxClusterWf.
From Kcert.Analyses.staged Require Import MbarPhaseSound PhasedRingDef ClusterLower ClusterDirectDef ClusterDirectSafe.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Arguments Nat.div _ _ : simpl never.
Local Arguments Nat.modulo _ _ : simpl never.

Section CldSafeInit.
  Variable cp : cld_params.
  Variable P : cld_program.
  Hypothesis Hwf : cld_wf cp.
  Hypothesis Hpok : cld_program_ok cp P.

  Let n := cld_n_roles_cta cp.
  Let S_ := cld_S cp.
  Let M_ := cld_n_mbars_cta cp.
  Let B_ := cld_n_bars_cta cp.
  Let R := cld_R cp.
  Let T := cldp_T P.
  Let C := cldp_C P.
  Let L := cld_layout cp.
  Let env_r := 2 * n.

  (** ** 1. Injectivity & Disjointness Lemmas *)

  Lemma cld_pos : 0 < n /\ 0 < S_ /\ 0 < M_ /\ 0 < B_ /\ 2 <= R /\ 1 <= C /\ 1 <= cld_n_cons cp /\ cld_n_cons cp <= 2.
  Proof.
    destruct Hwf, Hpok; unfold n, S_, M_, B_, R, C, cld_n_roles_cta, cld_n_mbars_cta, cld_n_bars_cta; lia.
  Qed.

  Lemma cld_role_lt : forall k lr, k < 2 -> lr < n -> cld_role cp k lr < 2 * n.
  Proof. intros [|[|?]] lr Hk Hlr; unfold cld_role, n in *; lia. Qed.

  Lemma cld_prod_lt : forall k, k < 2 -> cld_prod cp k < 2 * n.
  Proof. intros [|[|?]] Hk; unfold cld_prod, cld_role, n, cld_n_roles_cta; lia. Qed.

  Lemma cld_slot_lt : forall k x, k < 2 -> x < S_ -> cld_slot cp k x < 2 * S_.
  Proof. intros [|[|?]] x Hk Hx; unfold cld_slot, S_ in *; lia. Qed.

  Lemma cld_role_inj : forall k1 lr1 k2 lr2,
    lr1 < n -> lr2 < n -> cld_role cp k1 lr1 = cld_role cp k2 lr2 -> k1 = k2 /\ lr1 = lr2.
  Proof.
    intros k1 lr1 k2 lr2 H1 H2 Heq. unfold cld_role in Heq. fold n in Heq.
    destruct cld_pos as (Hn & _).
    assert (Hk : k1 = k2).
    { pose proof (f_equal (fun z => z / n) Heq) as Hd. cbn beta in Hd. rewrite !div_shift in Hd by assumption. exact Hd. }
    subst; split; [reflexivity | lia].
  Qed.

  Lemma cld_prod_ne_prod : forall k1 k2, k1 <> k2 -> cld_prod cp k1 <> cld_prod cp k2.
  Proof.
    intros k1 k2 Hne H. unfold cld_prod in H.
    apply cld_role_inj in H; [lia | unfold n, cld_n_roles_cta; lia | unfold n, cld_n_roles_cta; lia].
  Qed.

  Lemma cld_role_ne_prod : forall k1 c k2, c < cld_n_cons cp -> cld_role cp k1 c <> cld_prod cp k2.
  Proof.
    intros k1 c k2 Hc H. unfold cld_prod in H.
    apply cld_role_inj in H; [lia | unfold n, cld_n_roles_cta; lia | unfold n, cld_n_roles_cta; lia].
  Qed.

  Lemma cld_role_ne_role : forall k1 c1 k2 c2,
    c1 < cld_n_cons cp -> c2 < cld_n_cons cp -> (k1 <> k2 \/ c1 <> c2) -> cld_role cp k1 c1 <> cld_role cp k2 c2.
  Proof.
    intros k1 c1 k2 c2 H1 H2 Hne H.
    apply cld_role_inj in H; [lia | unfold n, cld_n_roles_cta; lia | unfold n, cld_n_roles_cta; lia].
  Qed.

  Lemma cld_slot_inj : forall k1 x1 k2 x2,
    x1 < S_ -> x2 < S_ -> cld_slot cp k1 x1 = cld_slot cp k2 x2 -> k1 = k2 /\ x1 = x2.
  Proof.
    intros k1 x1 k2 x2 H1 H2 Heq. unfold cld_slot in Heq. fold S_ in Heq.
    destruct cld_pos as (_ & HS & _).
    assert (Hk : k1 = k2).
    { pose proof (f_equal (fun z => z / S_) Heq) as Hd. cbn beta in Hd. rewrite !div_shift in Hd by assumption. exact Hd. }
    subst; split; [reflexivity | lia].
  Qed.

  Lemma cld_mfull_inj : forall k1 s1 k2 s2,
    s1 < R -> s2 < R -> cld_mfull cp k1 s1 = cld_mfull cp k2 s2 -> k1 = k2 /\ s1 = s2.
  Proof.
    intros k1 s1 k2 s2 H1 H2 Heq. unfold cld_mfull in Heq. fold M_ in Heq.
    destruct cld_pos as (_ & _ & HM & _ & HR & _).
    assert (Hk : k1 = k2).
    { pose proof (f_equal (fun z => z / M_) Heq) as Hd. cbn beta in Hd.
      rewrite !div_shift in Hd by (unfold M_, R, cld_n_mbars_cta in *; lia). exact Hd. }
    subst; split; [reflexivity | lia].
  Qed.

  Lemma cld_mempty_inj : forall k1 s1 k2 s2,
    s1 < R -> s2 < R -> cld_mempty cp k1 s1 = cld_mempty cp k2 s2 -> k1 = k2 /\ s1 = s2.
  Proof.
    intros k1 s1 k2 s2 H1 H2 Heq. unfold cld_mempty in Heq. fold M_ R in Heq.
    destruct cld_pos as (_ & _ & HM & _ & HR & _).
    replace (k1 * M_ + R + s1) with (k1 * M_ + (R + s1)) in Heq by lia.
    replace (k2 * M_ + R + s2) with (k2 * M_ + (R + s2)) in Heq by lia.
    assert (Hk : k1 = k2).
    { pose proof (f_equal (fun z => z / M_) Heq) as Hd. cbn beta in Hd.
      rewrite !div_shift in Hd by (unfold M_, R, cld_n_mbars_cta in *; lia). exact Hd. }
    subst; split; [reflexivity | lia].
  Qed.

  Lemma cld_mfull_ne_mempty : forall k1 s1 k2 s2,
    s1 < R -> s2 < R -> cld_mfull cp k1 s1 <> cld_mempty cp k2 s2.
  Proof.
    intros k1 s1 k2 s2 H1 H2 Heq. unfold cld_mfull, cld_mempty in Heq. fold M_ R in Heq.
    destruct cld_pos as (_ & _ & HM & _ & HR & _).
    replace (k2 * M_ + R + s2) with (k2 * M_ + (R + s2)) in Heq by lia.
    pose proof (f_equal (fun z => z mod M_) Heq) as Hm. cbn beta in Hm.
    rewrite !mod_shift in Hm by (unfold M_, R, cld_n_mbars_cta in *; lia). lia.
  Qed.

  Lemma cld_bar_inj : forall k1 b1 k2 b2,
    b1 < B_ -> b2 < B_ -> cld_bar cp k1 b1 = cld_bar cp k2 b2 -> k1 = k2 /\ b1 = b2.
  Proof.
    intros k1 b1 k2 b2 H1 H2 Heq. unfold cld_bar in Heq. fold B_ in Heq.
    destruct cld_pos as (_ & _ & _ & HB & _).
    assert (Hk : k1 = k2).
    { pose proof (f_equal (fun z => z / B_) Heq) as Hd. cbn beta in Hd. rewrite !div_shift in Hd by assumption. exact Hd. }
    subst; split; [reflexivity | lia].
  Qed.

  Lemma cld_bar0_lt16 : forall k, k < 2 -> cld_bar cp k 0 < 16.
  Proof.
    intros [|[|?]] Hk; destruct cld_pos as (_ & _ & _ & _ & _ & _ & _ & Hhi);
      unfold cld_bar, cld_n_bars_cta; lia.
  Qed.

  Lemma cld_cons_bar_lt16 : forall k c, k < 2 -> c < cld_n_cons cp -> cld_cons_bar cp k c < 16.
  Proof.
    intros [|[|?]] c Hk Hc; destruct cld_pos as (_ & _ & _ & _ & _ & _ & _ & Hhi);
      unfold cld_cons_bar, cld_bar, cld_n_bars_cta; lia.
  Qed.

  Lemma cld_cta_roles_in : forall k r,
    In r (cld_cta_roles cp k) <-> exists lr, lr < n /\ r = cld_role cp k lr.
  Proof.
    intros k r. unfold cld_cta_roles. rewrite in_map_iff. split.
    - intros (lr & <- & Hin). apply in_seq in Hin. exists lr; split; [unfold n; lia | reflexivity].
    - intros (lr & Hlr & ->). exists lr; split; [reflexivity | apply in_seq; unfold n in *; lia].
  Qed.

  Lemma cld_prod_in_cta_roles : forall k, In (cld_prod cp k) (cld_cta_roles cp k).
  Proof.
    intros k. apply cld_cta_roles_in. exists (cld_n_cons cp).
    split; [unfold n, cld_n_roles_cta; lia | reflexivity].
  Qed.

  Lemma cld_cons_in_cta_roles : forall k c, c < cld_n_cons cp -> In (cld_role cp k c) (cld_cta_roles cp k).
  Proof.
    intros k c Hc. apply cld_cta_roles_in. exists c.
    split; [unfold n, cld_n_roles_cta; lia | reflexivity].
  Qed.

  Lemma cld_prod_notin_cta_roles : forall k0 k, k0 <> k -> ~ In (cld_prod cp k0) (cld_cta_roles cp k).
  Proof.
    intros k0 k Hne Hin. apply cld_cta_roles_in in Hin as (lr & Hlr & Heq).
    apply cld_role_inj in Heq; [lia | unfold n, cld_n_roles_cta; lia | exact Hlr].
  Qed.

  Lemma cld_cons_notin_cta_roles : forall k0 c k, c < cld_n_cons cp -> k0 <> k ->
    ~ In (cld_role cp k0 c) (cld_cta_roles cp k).
  Proof.
    intros k0 c k Hc Hne Hin. apply cld_cta_roles_in in Hin as (lr & Hlr & Heq).
    apply cld_role_inj in Heq; [lia | unfold n, cld_n_roles_cta; lia | exact Hlr].
  Qed.

  Lemma cld_cta_roles_nodup : forall k, NoDup (cld_cta_roles cp k).
  Proof.
    intros k. unfold cld_cta_roles.
    apply NoDup_map_inv with (f := fun r => r - k * n).
    rewrite map_map.
    replace (map (fun x => cld_role cp k x - k * n) (seq 0 (cld_n_roles_cta cp)))
      with (seq 0 (cld_n_roles_cta cp)).
    - apply seq_NoDup.
    - induction (seq 0 (cld_n_roles_cta cp)) as [|x xs IH]; [reflexivity|].
      cbn [map]. f_equal; [unfold cld_role, n; lia | exact IH].
  Qed.

  Lemma cld_cta_roles_len : forall k, length (cld_cta_roles cp k) = n.
  Proof. intros k. unfold cld_cta_roles, n. rewrite length_map, length_seq; reflexivity. Qed.

  Lemma cld_role_decomp : forall r, r < 2 * n ->
    (exists k, k < 2 /\ r = cld_prod cp k) \/
    (exists k c, k < 2 /\ c < cld_n_cons cp /\ r = cld_role cp k c).
  Proof.
    intros r Hr. destruct cld_pos as (Hn & _).
    set (k := r / n). set (lr := r mod n).
    assert (Hk : k < 2) by (unfold k; apply Nat.Div0.div_lt_upper_bound; lia).
    assert (Hlr : lr < n) by (unfold lr; apply Nat.mod_upper_bound; lia).
    assert (Heq : r = cld_role cp k lr) by (unfold cld_role, k, lr, n; pose proof (Nat.div_mod r (cld_n_roles_cta cp) ltac:(unfold n in Hn; lia)); lia).
    destruct (Nat.lt_ge_cases lr (cld_n_cons cp)) as [Hlt | Hge].
    - right; exists k, lr; auto.
    - left; exists k; assert (Hlr' : lr = cld_n_cons cp) by (unfold n, cld_n_roles_cta in *; lia); rewrite Hlr' in Heq; auto.
  Qed.

  (** ** 2. State Update & Vector-Clock Helpers *)

  Lemma upd_role_same : forall st r rs, es_roles (upd_role st r rs) r = rs.
  Proof. intros; unfold upd_role; cbn; rewrite Nat.eqb_refl; reflexivity. Qed.

  Lemma upd_role_other : forall st r q rs, q <> r -> es_roles (upd_role st r rs) q = es_roles st q.
  Proof. intros st r q rs H; unfold upd_role; cbn; rewrite (proj2 (Nat.eqb_neq q r) H); reflexivity. Qed.

  Lemma upd_mbar_same : forall st m mb, es_mbars (upd_mbar st m mb) m = Some mb.
  Proof. intros; unfold upd_mbar; cbn; rewrite Nat.eqb_refl; reflexivity. Qed.

  Lemma upd_mbar_other : forall st m m' mb, m' <> m -> es_mbars (upd_mbar st m mb) m' = es_mbars st m'.
  Proof. intros st m m' mb H; unfold upd_mbar; cbn; rewrite (proj2 (Nat.eqb_neq m' m) H); reflexivity. Qed.

  Lemma upd_slot_same : forall st s sl, es_slots (upd_slot st s sl) s = sl.
  Proof. intros; unfold upd_slot; cbn; rewrite Nat.eqb_refl; reflexivity. Qed.

  Lemma upd_slot_other : forall st s s' sl, s' <> s -> es_slots (upd_slot st s sl) s' = es_slots st s'.
  Proof. intros st s s' sl H; unfold upd_slot; cbn; rewrite (proj2 (Nat.eqb_neq s' s) H); reflexivity. Qed.

  Lemma upd_bar_same : forall st b br, es_bars (upd_bar st b br) b = Some br.
  Proof. intros; unfold upd_bar; cbn; rewrite Nat.eqb_refl; reflexivity. Qed.

  Lemma upd_bar_other : forall st b b' br, b' <> b -> es_bars (upd_bar st b br) b' = es_bars st b'.
  Proof. intros st b b' br H; unfold upd_bar; cbn; rewrite (proj2 (Nat.eqb_neq b' b) H); reflexivity. Qed.

  Lemma mbar_visible_to_mono : forall vc1 vc2 r mb,
    (forall q, vc1 q <= vc2 q) ->
    mbar_visible_to vc1 r mb = true ->
    mbar_visible_to vc2 r mb = true.
  Proof.
    intros vc1 vc2 r mb Hle Hv. unfold mbar_visible_to in *.
    destruct (r =? mb_init_role mb); [reflexivity|].
    apply andb_prop in Hv as [Hf Hha]. rewrite Hf; cbn [andb].
    apply vc_happens_after_iff in Hha. apply vc_happens_after_iff.
    specialize (Hle (mb_init_role mb)); lia.
  Qed.

  Lemma slot_vc_dominated_mono : forall vc1 vc2 sl r env0,
    (forall q, vc1 q <= vc2 q) ->
    slot_vc_dominated vc1 sl r env0 ->
    slot_vc_dominated vc2 sl r env0.
  Proof.
    intros vc1 vc2 sl r env0 Hle [Hw Hr]. split.
    - intros e He. specialize (Hw e He). specialize (Hle env0); lia.
    - intros e He. specialize (Hr e He). specialize (Hle r); lia.
  Qed.

  Lemma fold_vc_join_ge : forall ps st acc r q,
    In r ps -> rs_vc (es_roles st r) q <= fold_left (fun a p => vc_join a (rs_vc (es_roles st p))) ps acc q.
  Proof.
    intros ps st acc r q Hin.
    assert (Hmono : forall l a, a q <= fold_left (fun u p => vc_join u (rs_vc (es_roles st p))) l a q).
    { induction l as [|y l IHl]; intros a; cbn [fold_left]; [lia|].
      eapply Nat.le_trans; [apply vc_join_ge_l | apply IHl]. }
    revert acc; induction ps as [|x ps IH]; intros acc; [destruct Hin|].
    cbn [fold_left]. destruct Hin as [<- | Hin].
    - eapply Nat.le_trans; [apply vc_join_ge_r | apply Hmono].
    - apply IH; exact Hin.
  Qed.

  Lemma nat_in_list_false_iff : forall x l, nat_in_list x l = false <-> ~ In x l.
  Proof.
    intros x l; destruct (nat_in_list x l) eqn:E;
      [apply nat_in_list_true_iff in E; split; [discriminate | tauto]
      |split; [intros _ Hin; apply nat_in_list_true_iff in Hin; congruence | intros _; reflexivity]].
  Qed.

  Lemma fold_inc_vc : forall ps st r q,
    NoDup ps ->
    let st1 := fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (vc_inc p (rs_vc (es_roles acc p))))) ps st in
    rs_vc (es_roles st1 r) q =
      if nat_in_list r ps then vc_inc r (rs_vc (es_roles st r)) q else rs_vc (es_roles st r) q.
  Proof.
    induction ps as [|x ps IH]; intros st r q Hnd; [reflexivity|].
    cbn [fold_left]; unfold nat_in_list; cbn [existsb]; fold (nat_in_list r ps).
    inversion Hnd as [|? ? Hnin Hnd']; subst.
    rewrite (IH _ r q Hnd').
    destruct (Nat.eqb_spec r x) as [-> | Hne].
    - cbn [orb]. rewrite (proj2 (nat_in_list_false_iff _ _) Hnin).
      rewrite upd_role_same. reflexivity.
    - cbn [orb]. rewrite upd_role_other by exact Hne. reflexivity.
  Qed.

  Lemma fold_set_vc : forall ps v st r,
    let st2 := fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) v)) ps st in
    rs_vc (es_roles st2 r) = if nat_in_list r ps then v else rs_vc (es_roles st r).
  Proof.
    induction ps as [|x ps IH]; intros v st r; [reflexivity|].
    cbn [fold_left]; unfold nat_in_list; cbn [existsb]; fold (nat_in_list r ps).
    rewrite IH. destruct (nat_in_list r ps) eqn:Hin.
    - rewrite orb_true_r; reflexivity.
    - destruct (Nat.eqb_spec r x) as [-> | Hne]; [cbn [orb]; rewrite upd_role_same; reflexivity | cbn [orb]; rewrite upd_role_other by exact Hne; reflexivity].
  Qed.

  Lemma bar_sync_vc_ge : forall st ps r q,
    NoDup ps ->
    rs_vc (es_roles st r) q <= rs_vc (es_roles (bar_sync_apply st ps) r) q /\
    (In r ps -> forall p0, In p0 ps -> rs_vc (es_roles st p0) q <= rs_vc (es_roles (bar_sync_apply st ps) r) q).
  Proof.
    intros st ps r q Hnd. unfold bar_sync_apply. cbv zeta.
    set (st1 := fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (vc_inc p (rs_vc (es_roles acc p))))) ps (log_sync st ps)).
    set (merged := fold_left (fun acc p => vc_join acc (rs_vc (es_roles st1 p))) ps vc_empty).
    pose proof (fold_set_vc ps merged st1 r) as H2.
    cbn in H2. rewrite H2.
    destruct (nat_in_list r ps) eqn:Hin.
    - apply nat_in_list_true_iff in Hin. split.
      + unfold merged. eapply Nat.le_trans; [|apply fold_vc_join_ge; exact Hin].
        unfold st1. rewrite (fold_inc_vc ps (log_sync st ps) r q Hnd).
        rewrite (proj2 (nat_in_list_true_iff _ _) Hin). apply vc_inc_ge.
      + intros _ p0 Hp0. unfold merged. eapply Nat.le_trans; [|apply fold_vc_join_ge; exact Hp0].
        unfold st1. rewrite (fold_inc_vc ps (log_sync st ps) p0 q Hnd).
        rewrite (proj2 (nat_in_list_true_iff _ _) Hp0). apply vc_inc_ge.
    - split.
      + unfold st1. rewrite (fold_inc_vc ps (log_sync st ps) r q Hnd), Hin. cbn [es_roles log_sync]; lia.
      + intros Hr. apply nat_in_list_true_iff in Hr. congruence.
  Qed.

  Lemma fold_set_vc_keeps_meta : forall (f : epoch_state -> role_id -> vclock) ps st r,
    let st' := fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (f acc p))) ps st in
    es_n_roles st' = es_n_roles st /\
    es_n_slots st' = es_n_slots st /\
    es_role_threads st' = es_role_threads st /\
    es_slots st' = es_slots st /\
    es_mbars st' = es_mbars st /\
    es_mbar_ids st' = es_mbar_ids st /\
    es_bars st' = es_bars st /\
    es_unfenced st' = es_unfenced st /\
    rs_cp_queue (es_roles st' r) = rs_cp_queue (es_roles st r) /\
    rs_wgmma_queue (es_roles st' r) = rs_wgmma_queue (es_roles st r) /\
    rs_wgmma_pending_smem (es_roles st' r) = rs_wgmma_pending_smem (es_roles st r) /\
    rs_wgmma_pending_regs (es_roles st' r) = rs_wgmma_pending_regs (es_roles st r) /\
    rs_bulk_queue (es_roles st' r) = rs_bulk_queue (es_roles st r) /\
    rs_bulk_pending (es_roles st' r) = rs_bulk_pending (es_roles st r) /\
    rs_wgmma_touched_regs (es_roles st' r) = rs_wgmma_touched_regs (es_roles st r).
  Proof.
    intros f ps; induction ps as [|x ps IH]; intros st r; [repeat split|].
    cbn [fold_left].
    destruct (IH (upd_role st x (set_role_vc (es_roles st x) (f st x))) r)
      as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15).
    rewrite A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15.
    destruct (Nat.eqb_spec r x) as [-> | Hne];
      [rewrite ?upd_role_same | rewrite ?upd_role_other by exact Hne];
      repeat split.
  Qed.

  Lemma bar_sync_keeps_meta : forall st ps r,
    let st' := bar_sync_apply st ps in
    es_n_roles st' = es_n_roles st /\
    es_n_slots st' = es_n_slots st /\
    es_role_threads st' = es_role_threads st /\
    es_slots st' = es_slots st /\
    es_mbars st' = es_mbars st /\
    es_mbar_ids st' = es_mbar_ids st /\
    es_bars st' = es_bars st /\
    es_unfenced st' = es_unfenced st /\
    rs_cp_queue (es_roles st' r) = rs_cp_queue (es_roles st r) /\
    rs_wgmma_queue (es_roles st' r) = rs_wgmma_queue (es_roles st r) /\
    rs_wgmma_pending_smem (es_roles st' r) = rs_wgmma_pending_smem (es_roles st r) /\
    rs_wgmma_pending_regs (es_roles st' r) = rs_wgmma_pending_regs (es_roles st r).
  Proof.
    intros st ps r. unfold bar_sync_apply; cbv zeta.
    set (st1 := fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (vc_inc p (rs_vc (es_roles acc p))))) ps (log_sync st ps)).
    set (merged := fold_left (fun acc p => vc_join acc (rs_vc (es_roles st1 p))) ps vc_empty).
    destruct (fold_set_vc_keeps_meta (fun _ _ => merged) ps st1 r)
      as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & _).
    destruct (fold_set_vc_keeps_meta (fun acc p => vc_inc p (rs_vc (es_roles acc p))) ps (log_sync st ps) r)
      as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & _).
    unfold st1 in *. rewrite A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12.
    rewrite B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12.
    repeat split.
  Qed.

  Lemma bar_sync_keeps_bulk_syncs : forall st ps r,
    let st' := bar_sync_apply st ps in
    rs_bulk_queue (es_roles st' r) = rs_bulk_queue (es_roles st r) /\
    rs_bulk_pending (es_roles st' r) = rs_bulk_pending (es_roles st r) /\
    rs_wgmma_touched_regs (es_roles st' r) = rs_wgmma_touched_regs (es_roles st r).
  Proof.
    intros st ps r. unfold bar_sync_apply; cbv zeta.
    set (st1 := fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (vc_inc p (rs_vc (es_roles acc p))))) ps (log_sync st ps)).
    set (merged := fold_left (fun acc p => vc_join acc (rs_vc (es_roles st1 p))) ps vc_empty).
    destruct (fold_set_vc_keeps_meta (fun _ _ => merged) ps st1 r)
      as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A13 & A14 & A15).
    destruct (fold_set_vc_keeps_meta (fun acc p => vc_inc p (rs_vc (es_roles acc p))) ps (log_sync st ps) r)
      as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B13 & B14 & B15).
    unfold st1 in *. rewrite A13, A14, A15, B13, B14, B15. repeat split.
  Qed.

  (** ** 3. Initial State Establishment ([cld_inv_init]) *)

  Definition ppc0 (k : nat) : prod_pc := PPInitSc (cldp_init_sc P k (cld_n_cons cp)).
  Definition cpc0 (k c : nat) : cons_pc := CPInitSc (cldp_init_sc P k c).
  Definition wmap0 (k c : nat) : slot_id -> bool := fun _ => false.

  Lemma cld_progs_at : forall r,
    cld_progs cp P r =
    if r <? 2 * n then cld_role_list cp P (r / n) (r mod n) else [].
  Proof.
    intros r. unfold cld_progs, progs_of_lists.
    destruct (Nat.ltb_spec r (2 * n)) as [Hlt | Hge].
    - exact (cld_nth_role_lists cp P r Hlt).
    - rewrite nth_overflow; [reflexivity | unfold cld_role_lists; rewrite length_map, length_seq; exact Hge].
  Qed.

  Lemma cld_inv_init : cld_inv cp P (cld_st0 cp) (cld_progs cp P).
  Proof.
    exists ppc0, cpc0, wmap0, 0.
    destruct cld_pos as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    constructor; try reflexivity; try lia.
    - intros k Hk. rewrite cld_progs_at.
      pose proof (cld_prod_lt k Hk) as Hlt. rewrite (proj2 (Nat.ltb_lt _ _) Hlt).
      unfold cld_prod, cld_role. rewrite div_shift, mod_shift by (unfold n, cld_n_roles_cta in *; lia).
      unfold cld_role_list, cld_role_init, cld_role_body, prod_pc_acts, ppc0.
      rewrite (cldp_Htail_post_nil cp P Hpok k (cld_n_cons cp) Hk ltac:(unfold cld_n_roles_cta; lia)).
      rewrite Nat.eqb_refl, Nat.ltb_irrefl, app_nil_r, <- !app_assoc. reflexivity.
    - intros k c Hk Hc. rewrite cld_progs_at.
      pose proof (cld_role_lt k c Hk ltac:(unfold n, cld_n_roles_cta; lia)) as Hlt.
      rewrite (proj2 (Nat.ltb_lt _ _) Hlt).
      unfold cld_role. rewrite div_shift, mod_shift by (unfold n, cld_n_roles_cta in *; lia).
      unfold cld_role_list, cld_role_init, cld_role_body, cons_pc_acts, cpc0.
      rewrite (cldp_Htail_post_nil cp P Hpok k c Hk ltac:(unfold cld_n_roles_cta; lia)).
      rewrite (proj2 (Nat.eqb_neq c (cld_n_cons cp)) ltac:(lia)), (proj2 (Nat.ltb_lt _ _) Hc), app_nil_l, app_nil_r, <- !app_assoc.
      reflexivity.
    - intros r Hr. rewrite cld_progs_at. destruct (Nat.ltb_spec r (2 * n)); [lia | reflexivity].
    - intros k Hk. cbn [ppc_wf ppc0]. apply (cldp_Hinit_sc cp P Hpok k (cld_n_cons cp) Hk ltac:(unfold cld_n_roles_cta; lia)).
    - intros k c Hk Hc. cbn [cpc_wf cpc0]. split; [apply (cldp_Hinit_sc cp P Hpok k c Hk ltac:(unfold cld_n_roles_cta; lia)) | reflexivity].
    - intros s0 e Hw; cbn in Hw; discriminate.
    - intros _. repeat split; intros; try (cbn; repeat split; reflexivity); try (left; reflexivity).
  Qed.

  (** ** 4. Transition Helpers from [gphase = 0] to [gphase = 1] *)

  Definition ppc_after_csync0 (k : nat) : prod_pc :=
    match cldp_prod_pre P k with
    | [] => match T with
            | 0 => PPCSyncEnd
            | S _ => PPChunk 0 0 (PCTilePre (cldp_prod_tile_pre P k 0))
            end
    | pre => PPPre pre
    end.

  Definition cpc_after_csync0 (k c : nat) : cons_pc :=
    match cldp_cons_pre P k c with
    | [] => match T with
            | 0 => CPCSyncEnd
            | S _ => CPChunk 0 0 (CCTilePre (cldp_cons_tile_pre P k c 0))
            end
    | pre => CPPre pre
    end.

  Lemma prod_pc_acts_after_csync0 : forall k,
    prod_pc_acts cp P k (ppc_after_csync0 k) = cld_prod_body cp P k ++ [csync L].
  Proof.
    intros k. unfold ppc_after_csync0, cld_prod_body.
    destruct (cldp_prod_pre P k) as [|a rem] eqn:Epre.
    - cbn [app]. destruct T as [|T'] eqn:ET; unfold T in ET.
      + rewrite ET. reflexivity.
      + cbn [prod_pc_acts pchunk_acts]. rewrite ET. cbn [seq flat_map].
        replace (S T' - 1) with T' by lia. rewrite !app_assoc. reflexivity.
    - cbn [prod_pc_acts]. rewrite !app_assoc. reflexivity.
  Qed.

  Lemma cons_pc_acts_after_csync0 : forall k c,
    cons_pc_acts cp P k c (cpc_after_csync0 k c) = cld_cons_body cp P k c ++ [csync L].
  Proof.
    intros k c. unfold cpc_after_csync0, cld_cons_body.
    destruct (cldp_cons_pre P k c) as [|a rem] eqn:Epre.
    - cbn [app]. destruct T as [|T'] eqn:ET; unfold T in ET.
      + rewrite ET. reflexivity.
      + cbn [cons_pc_acts cchunk_acts]. unfold ctile_tail. rewrite ET. cbn [seq flat_map].
        replace (S T' - 1) with T' by lia. rewrite <- !app_assoc. reflexivity.
    - cbn [cons_pc_acts]. rewrite !app_assoc. reflexivity.
  Qed.

  Lemma ppc_wf_after_csync0 : forall k, k < 2 -> ppc_wf cp P k (ppc_after_csync0 k).
  Proof.
    intros k Hk. unfold ppc_after_csync0.
    pose proof (cldp_Hprod_pre cp P Hpok k Hk) as Hpre.
    destruct (cldp_prod_pre P k) as [|a rem] eqn:Epre.
    - destruct T as [|T'] eqn:ET; unfold T in ET; [exact I|].
      destruct cld_pos as (_ & _ & _ & _ & _ & HC & _).
      cbn [ppc_wf]. repeat split; try lia.
      apply (cldp_Hprod_tile_pre cp P Hpok k 0 Hk ltac:(lia)).
    - cbn [ppc_wf]. exact Hpre.
  Qed.

  Lemma cpc_wf_after_csync0 : forall k c, k < 2 -> c < cld_n_cons cp ->
    cpc_wf cp P k c (cpc_after_csync0 k c) (wmap0 k c).
  Proof.
    intros k c Hk Hc. unfold cpc_after_csync0.
    pose proof (cldp_Hcons_pre cp P Hpok k c Hk Hc) as Hpre.
    destruct (cldp_cons_pre P k c) as [|a rem] eqn:Epre.
    - destruct T as [|T'] eqn:ET; unfold T in ET; [exact I|].
      destruct cld_pos as (_ & _ & _ & _ & _ & HC & _).
      cbn [cpc_wf]. repeat split; try lia.
      + replace (cldp_T P - 0) with (cldp_T P) by lia.
        exact (cldp_Hcons_epi cp P Hpok k c Hk Hc).
      + apply (cldp_Hcons_tile_pre cp P Hpok k c 0 Hk Hc ltac:(lia)).
    - cbn [cpc_wf]. split; [exact Hpre | reflexivity].
  Qed.

  Lemma ppc_after_csync0_g0 : forall k,
    ppc_g P (ppc_after_csync0 k) = 0 /\
    ppc_past_wait (ppc_after_csync0 k) = false /\
    ppc_past_exp (ppc_after_csync0 k) = false /\
    (forall s x, ppc_own_issued cp P k s x (ppc_after_csync0 k) = false) /\
    (forall s x, ppc_peer_issued cp P k s x (ppc_after_csync0 k) = false) /\
    (forall s, ppc_own_legs_cur cp P k s (ppc_after_csync0 k) = 0) /\
    (forall s, ppc_peer_legs_cur cp P k s (ppc_after_csync0 k) = 0) /\
    ppc_in_init (ppc_after_csync0 k) = false /\
    ppc_after_csync0 k <> PPDone.
  Proof.
    intros k. unfold ppc_after_csync0.
    destruct (cldp_prod_pre P k); [destruct T as [|T'] eqn:ET|];
      repeat split; try reflexivity; try discriminate; cbn [ppc_g]; unfold T in *; rewrite ?ET; lia.
  Qed.

  Lemma cpc_after_csync0_zeros : forall k c s,
    c_entered cp P (cpc_after_csync0 k c) s = 0 /\
    c_drained cp P (cpc_after_csync0 k c) s = 0 /\
    c_arrL cp P (cpc_after_csync0 k c) s = 0 /\
    c_arrR cp P (cpc_after_csync0 k c) s = 0 /\
    cons_queued_stages cp P (cpc_after_csync0 k c) = [] /\
    cons_pending_stage cp P (cpc_after_csync0 k c) = None /\
    cons_bulk_phase (cpc_after_csync0 k c) = None /\
    cpc_in_init (cpc_after_csync0 k c) = false /\
    cpc_after_csync0 k c <> CPDone.
  Proof.
    intros k c s. destruct cld_pos as (_ & _ & _ & _ & HR & _).
    unfold cpc_after_csync0.
    destruct (cldp_cons_pre P k c); [destruct T as [|T'] eqn:ET|];
      repeat split; try reflexivity; try discriminate;
      cbn [c_entered c_drained c_arrL c_arrR]; unfold T in *; rewrite ?ET;
      try (rewrite Nat.mul_0_l, Nat.add_0_r; apply rev_of_0; exact HR);
      try (rewrite Nat.mul_0_l; apply rev_of_0; exact HR).
  Qed.

  Lemma sum_cons_zero : sum_cons cp (fun _ => 0) = 0.
  Proof.
    unfold sum_cons. induction (seq 0 (cld_n_cons cp)) as [|x xs IH]; cbn; [reflexivity | exact IH].
  Qed.

  Definition norm_ppc_init (pc : prod_pc) : prod_pc :=
    match pc with PPInitSc [] => PPMbar 0 false | other => other end.

  Lemma norm_ppc_init_acts : forall k pc,
    prod_pc_acts cp P k (norm_ppc_init pc) = prod_pc_acts cp P k pc.
  Proof.
    intros k pc. destruct pc as [[|a rem] | | | | | | | |]; try reflexivity.
    cbn [norm_ppc_init prod_pc_acts]. unfold cld_mbar_init_acts.
    destruct cld_pos as (_ & _ & _ & _ & HR & _).
    destruct R as [|R'] eqn:ER; unfold R in ER; [lia|].
    rewrite ER. cbn [seq flat_map app]. replace (S R' - 1) with R' by lia.
    rewrite <- !app_assoc. reflexivity.
  Qed.

  Lemma ppc_init_next_mbar_acts : forall k idx,
    S idx < R ->
    prod_pc_acts cp P k (PPMbar (S idx) false) =
    flat_map (fun s =>
      [ActMbarInit (cld_prod cp k) (cld_mfull cp k s) 1;
       ActMbarInit (cld_prod cp k) (cld_mempty cp k s) (cld_empty_arrivals cp)]) (seq (S idx) (R - S idx)) ++
    [ActFenceMbarInit (cld_prod cp k); cld_bar0 cp k; csync L] ++ cld_prod_body cp P k ++ [csync L].
  Proof.
    intros k idx Hlt. cbn [prod_pc_acts].
    replace (R - S idx) with (S (R - S (S idx))) by lia.
    cbn [seq flat_map app]. rewrite <- ?app_assoc. reflexivity.
  Qed.

  (** ** 5. Phase-0 Step Preservation ([cld_step_phase0]) *)

  Lemma step_scalar_phase0 : forall st p ppc cpc wmap a,
    cld_inv_body cp P st p ppc cpc wmap 0 ->
    forall r, r < 2 * n -> is_sc_r r a = true ->
    exists st', epoch_step st a = Some st' /\
      es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
      es_role_threads st' = es_role_threads st /\
      es_slots st' = es_slots st /\ es_mbars st' = es_mbars st /\
      es_mbar_ids st' = es_mbar_ids st /\ es_bars st' = es_bars st /\
      es_syncs st' = es_syncs st /\ es_unfenced st' = es_unfenced st /\
      (forall q, rs_vc (es_roles st' q) = rs_vc (es_roles st q) /\
        rs_wgmma_queue (es_roles st' q) = rs_wgmma_queue (es_roles st q) /\
        rs_wgmma_pending_smem (es_roles st' q) = rs_wgmma_pending_smem (es_roles st q) /\
        rs_wgmma_pending_regs (es_roles st' q) = rs_wgmma_pending_regs (es_roles st q) /\
        rs_bulk_queue (es_roles st' q) = rs_bulk_queue (es_roles st q) /\
        rs_bulk_pending (es_roles st' q) = rs_bulk_pending (es_roles st q)).
  Proof.
    intros st p ppc cpc wmap a HI r Hr Hsc.
    destruct (ci_phase0 _ _ _ _ _ _ _ _ HI eq_refl) as (_ & _ & _ & _ & Hq & _).
    destruct (Hq r Hr) as (Hq1 & _ & Hq3 & _).
    assert (Hwf_a : act_wf st a = true).
    { destruct a; cbn [is_sc_r] in Hsc; try discriminate; apply Nat.eqb_eq in Hsc; subst;
        apply (cld_act_wf_simple cp st _ Hwf (ci_n_roles _ _ _ _ _ _ _ _ HI) (ci_n_slots _ _ _ _ _ _ _ _ HI) (ci_threads _ _ _ _ _ _ _ _ HI));
        exact Hr. }
    destruct a; cbn [is_sc_r] in Hsc; try discriminate; apply Nat.eqb_eq in Hsc; subst;
      unfold epoch_step; rewrite Hwf_a; cbn [epoch_step_core];
      unfold reg_in_flight; rewrite Hq1, Hq3; cbn.
    - exists st. repeat split; reflexivity.
    - eexists. split; [reflexivity | repeat split; try reflexivity;
        (destruct (Nat.eqb_spec q r) as [-> | Hne];
        [rewrite upd_role_same; cbn; rewrite ?Hq1, ?Hq3; reflexivity
        | rewrite upd_role_other by exact Hne; reflexivity])].
  Qed.

  Lemma step_some_not_err : forall st a st',
    epoch_step st a = Some st' -> epoch_step_outcome st a <> StepErr.
  Proof.
    intros st a st' H. unfold epoch_step_outcome, epoch_step in *.
    destruct (act_wf st a) eqn:E; [|discriminate]. cbn [negb].
    destruct a; try (rewrite H; discriminate).
    cbn [epoch_step_core] in H.
    destruct (es_mbars st m); [|discriminate].
    destruct (mbar_visible_to _ _ _); [|discriminate].
    destruct (Bool.eqb _ _); [discriminate|].
    destruct (mb_phase _); [discriminate|].
    destruct (mb_completed_vcs _ _); discriminate.
  Qed.

  (** Unified helper for initializing one mbarrier ([mfull] or [mempty]) in phase 0. *)
  Lemma cld_step_mbar_init_phase0 : forall st p ppc cpc wmap k idx (is_e : bool) pc_next rest,
    cld_inv_body cp P st p ppc cpc wmap 0 ->
    k < 2 -> idx < R ->
    prod_init_done (ppc k) idx is_e = false ->
    prod_fenced_init (ppc k) = false ->
    prod_past_bar0 (ppc k) = false ->
    ppc_in_init pc_next = true ->
    ppc_wf cp P k pc_next ->
    prod_fenced_init pc_next = false ->
    prod_past_bar0 pc_next = false ->
    (forall s e, s < R ->
      prod_init_done pc_next s e =
        if (s =? idx) && Bool.eqb e is_e then true else prod_init_done (ppc k) s e) ->
    prod_pc_acts cp P k pc_next = rest ->
    let m := if is_e then cld_mempty cp k idx else cld_mfull cp k idx in
    let cnt := if is_e then cld_empty_arrivals cp else 1 in
    let a := ActMbarInit (cld_prod cp k) m cnt in
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> cld_inv cp P st' (set_prog p (cld_prod cp k) rest)).
  Proof.
    intros st p ppc cpc wmap k idx is_e pc_next rest HI Hk Hidx Hnot Hnf Hnb0 Hnext_in Hnext_wf Hnext_nf Hnext_nb0 Hdone Hrest m cnt a.
    destruct cld_pos as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    pose proof (ci_phase0 _ _ _ _ _ _ _ _ HI eq_refl) as
      (Hpinit & Hcinit & Hslots & Hunf & Hqueues & Hmb & Hmb_other & Hbar_sync & Hbars).
    assert (Hwf_a : act_wf st a = true).
    { apply (cld_act_wf_simple cp st a Hwf (ci_n_roles _ _ _ _ _ _ _ _ HI) (ci_n_slots _ _ _ _ _ _ _ _ HI) (ci_threads _ _ _ _ _ _ _ _ HI)).
      apply cld_prod_lt; exact Hk. }
    assert (Hcnt_ne0 : cnt <> 0) by (unfold cnt, cld_empty_arrivals; destruct is_e; lia).
    assert (Hnone : es_mbars st m = None).
    { destruct (Hmb k idx Hk Hidx) as [Hf He]. unfold m; destruct is_e; rewrite Hnot in *; assumption. }
    assert (Hstep : epoch_step st a =
      Some (upd_mbar (upd_role st (cld_prod cp k)
        (set_role_vc (es_roles st (cld_prod cp k)) (vc_inc (cld_prod cp k) (rs_vc (es_roles st (cld_prod cp k))))))
        m (mk_mbar_record cnt (cld_prod cp k) (vc_inc (cld_prod cp k) (rs_vc (es_roles st (cld_prod cp k)))) false 0 0 0 0 0 vc_empty [] (fun _ => None)))).
    { unfold epoch_step; rewrite Hwf_a; unfold a; cbn [epoch_step_core].
      rewrite (proj2 (Nat.eqb_neq _ _) Hcnt_ne0), Hnone. reflexivity. }
    split; [eapply step_some_not_err; exact Hstep|].
    intros st' Hs'; rewrite Hstep in Hs'; injection Hs' as <-.
    set (ppc' := fun k0 => if k0 =? k then pc_next else ppc k0).
    exists ppc', cpc, wmap, 0.
    constructor; try (cbn; apply (ci_n_roles _ _ _ _ _ _ _ _ HI));
      try (cbn; apply (ci_n_slots _ _ _ _ _ _ _ _ HI));
      try (cbn; apply (ci_threads _ _ _ _ _ _ _ _ HI)); try lia.
    - intros k0 Hk0. unfold set_prog, ppc'.
      destruct (Nat.eqb_spec k0 k) as [-> | Hne].
      + rewrite Nat.eqb_refl. symmetry; exact Hrest.
      + rewrite (proj2 (Nat.eqb_neq _ _)) by (first [apply cld_prod_ne_prod; lia | apply cld_role_ne_prod; lia | apply not_eq_sym, cld_role_ne_prod; lia | apply cld_role_ne_role; lia]).
        apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0).
    - intros k0 c Hk0 Hc. unfold set_prog.
      rewrite (proj2 (Nat.eqb_neq _ _)) by (first [apply cld_prod_ne_prod; lia | apply cld_role_ne_prod; lia | apply not_eq_sym, cld_role_ne_prod; lia | apply cld_role_ne_role; lia]).
      apply (ci_progs_cons _ _ _ _ _ _ _ _ HI k0 c Hk0 Hc).
    - intros r0 Hr0. unfold set_prog.
      rewrite (proj2 (Nat.eqb_neq _ _)) by (pose proof (cld_prod_lt k Hk); lia).
      apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0).
    - intros k0 Hk0; unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [exact Hnext_wf | apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI k0 Hk0)].
    - apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI).
    - intros s0 e Hw; cbn in Hw; rewrite Hslots in Hw; discriminate.
    - intros _. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]].
      + intros k0 Hk0; unfold ppc'; destruct (Nat.eqb_spec k0 k); [exact Hnext_in | apply Hpinit; exact Hk0].
      + exact Hcinit.
      + intros s; cbn; apply Hslots.
      + cbn; exact Hunf.
      + intros r0 Hr0; cbn [es_roles upd_mbar]. destruct (Nat.eqb_spec r0 (cld_prod cp k)) as [-> | Hne];
          [rewrite upd_role_same; cbn; apply Hqueues; exact Hr0 | rewrite upd_role_other by exact Hne; apply Hqueues; exact Hr0].
      + intros k0 s Hk0 Hs. unfold ppc'. destruct (Hmb k0 s Hk0 Hs) as [Hf He].
        assert (Haux : forall (e : bool),
          (if prod_init_done (if k0 =? k then pc_next else ppc k0) s e
           then exists vc, es_mbars (upd_mbar (upd_role st (cld_prod cp k)
                  (set_role_vc (es_roles st (cld_prod cp k)) (vc_inc (cld_prod cp k) (rs_vc (es_roles st (cld_prod cp k)))))) m
                  (mk_mbar_record cnt (cld_prod cp k) (vc_inc (cld_prod cp k) (rs_vc (es_roles st (cld_prod cp k)))) false 0 0 0 0 0 vc_empty [] (fun _ => None)))
                  (if e then cld_mempty cp k0 s else cld_mfull cp k0 s) =
                Some (mk_mbar_record (if e then cld_empty_arrivals cp else 1) (cld_prod cp k0) vc (prod_fenced_init (if k0 =? k then pc_next else ppc k0)) 0 0 0 0 0 vc_empty [] (fun _ => None)) /\
                vc (cld_prod cp k0) <= rs_vc (es_roles (upd_mbar (upd_role st (cld_prod cp k)
                  (set_role_vc (es_roles st (cld_prod cp k)) (vc_inc (cld_prod cp k) (rs_vc (es_roles st (cld_prod cp k)))))) m
                  (mk_mbar_record cnt (cld_prod cp k) (vc_inc (cld_prod cp k) (rs_vc (es_roles st (cld_prod cp k)))) false 0 0 0 0 0 vc_empty [] (fun _ => None))) (cld_prod cp k0)) (cld_prod cp k0) /\
                (forall c, c < cld_n_cons cp -> cons_past_bar0 (cpc k0 c) = true ->
                  vc (cld_prod cp k0) <= rs_vc (es_roles (upd_mbar (upd_role st (cld_prod cp k)
                  (set_role_vc (es_roles st (cld_prod cp k)) (vc_inc (cld_prod cp k) (rs_vc (es_roles st (cld_prod cp k)))))) m
                  (mk_mbar_record cnt (cld_prod cp k) (vc_inc (cld_prod cp k) (rs_vc (es_roles st (cld_prod cp k)))) false 0 0 0 0 0 vc_empty [] (fun _ => None))) (cld_role cp k0 c)) (cld_prod cp k0))
           else es_mbars (upd_mbar (upd_role st (cld_prod cp k)
                  (set_role_vc (es_roles st (cld_prod cp k)) (vc_inc (cld_prod cp k) (rs_vc (es_roles st (cld_prod cp k)))))) m
                  (mk_mbar_record cnt (cld_prod cp k) (vc_inc (cld_prod cp k) (rs_vc (es_roles st (cld_prod cp k)))) false 0 0 0 0 0 vc_empty [] (fun _ => None)))
                  (if e then cld_mempty cp k0 s else cld_mfull cp k0 s) = None)).
        { intros e.
          assert (Hold : if prod_init_done (ppc k0) s e
            then exists vc, es_mbars st (if e then cld_mempty cp k0 s else cld_mfull cp k0 s) =
                 Some (mk_mbar_record (if e then cld_empty_arrivals cp else 1) (cld_prod cp k0) vc (prod_fenced_init (ppc k0)) 0 0 0 0 0 vc_empty [] (fun _ => None)) /\
                 vc (cld_prod cp k0) <= rs_vc (es_roles st (cld_prod cp k0)) (cld_prod cp k0) /\
                 (forall c, c < cld_n_cons cp -> cons_past_bar0 (cpc k0 c) = true ->
                   vc (cld_prod cp k0) <= rs_vc (es_roles st (cld_role cp k0 c)) (cld_prod cp k0))
            else es_mbars st (if e then cld_mempty cp k0 s else cld_mfull cp k0 s) = None)
            by (destruct e; [exact He | exact Hf]).
          destruct (Nat.eqb_spec k0 k) as [-> | Hne].
          - rewrite Hdone by exact Hs. rewrite Hnext_nf. rewrite Hnf in Hold.
            destruct (Nat.eqb_spec s idx) as [-> | Hsne]; destruct (Bool.eqb_spec e is_e) as [-> | Hene]; cbn [andb].
            + eexists. split; [unfold m, cnt; rewrite upd_mbar_same; reflexivity|].
              split; [cbn [es_roles upd_mbar]; rewrite upd_role_same; cbn; lia|].
              intros c Hc Hpast. rewrite (Hbar_sync k c Hk Hc), Hnb0 in Hpast. discriminate.
            + assert (Hmn : (if e then cld_mempty cp k idx else cld_mfull cp k idx) <> m).
              { unfold m; destruct e, is_e; try congruence; [apply not_eq_sym, cld_mfull_ne_mempty | apply cld_mfull_ne_mempty]; exact Hidx. }
              rewrite upd_mbar_other by exact Hmn.
              destruct (prod_init_done (ppc k) idx e); [|exact Hold].
              destruct Hold as (vc & Hmv & Hvp & Hvc). exists vc; split; [exact Hmv|].
              split; [cbn [es_roles upd_mbar]; rewrite upd_role_same; cbn; pose proof (vc_inc_ge (cld_prod cp k) (rs_vc (es_roles st (cld_prod cp k))) (cld_prod cp k)); lia|].
              intros c Hc Hpast. rewrite (Hbar_sync k c Hk Hc), Hnb0 in Hpast; discriminate.
            + assert (Hmn : (if is_e then cld_mempty cp k s else cld_mfull cp k s) <> m).
              { unfold m; destruct is_e; intro H;
                [apply cld_mempty_inj in H; lia | apply cld_mfull_inj in H; lia]. }
              rewrite upd_mbar_other by exact Hmn.
              destruct (prod_init_done (ppc k) s is_e); [|exact Hold].
              destruct Hold as (vc & Hmv & Hvp & Hvc). exists vc; split; [exact Hmv|].
              split; [cbn [es_roles upd_mbar]; rewrite upd_role_same; cbn; pose proof (vc_inc_ge (cld_prod cp k) (rs_vc (es_roles st (cld_prod cp k))) (cld_prod cp k)); lia|].
              intros c Hc Hpast. rewrite (Hbar_sync k c Hk Hc), Hnb0 in Hpast; discriminate.
            + assert (Hmn : (if e then cld_mempty cp k s else cld_mfull cp k s) <> m).
              { unfold m; destruct e, is_e; try congruence; [apply not_eq_sym, cld_mfull_ne_mempty | apply cld_mfull_ne_mempty]; assumption. }
              rewrite upd_mbar_other by exact Hmn.
              destruct (prod_init_done (ppc k) s e); [|exact Hold].
              destruct Hold as (vc & Hmv & Hvp & Hvc). exists vc; split; [exact Hmv|].
              split; [cbn [es_roles upd_mbar]; rewrite upd_role_same; cbn; pose proof (vc_inc_ge (cld_prod cp k) (rs_vc (es_roles st (cld_prod cp k))) (cld_prod cp k)); lia|].
              intros c Hc Hpast. rewrite (Hbar_sync k c Hk Hc), Hnb0 in Hpast; discriminate.
          - assert (Hmn : (if e then cld_mempty cp k0 s else cld_mfull cp k0 s) <> m).
            { unfold m; destruct e, is_e; intro H;
              try (apply cld_mempty_inj in H; lia); try (apply cld_mfull_inj in H; lia);
              try (eapply cld_mfull_ne_mempty; [exact Hidx | exact Hs | symmetry; exact H]);
              try (eapply cld_mfull_ne_mempty; [exact Hs | exact Hidx | exact H]). }
            rewrite upd_mbar_other by exact Hmn.
            destruct (prod_init_done (ppc k0) s e); [|exact Hold].
            destruct Hold as (vc & Hmv & Hvp & Hvc). exists vc; split; [exact Hmv|].
            split; [cbn [es_roles upd_mbar]; rewrite upd_role_other by (apply cld_prod_ne_prod; exact Hne); exact Hvp|].
            intros c Hc Hpast; cbn [es_roles upd_mbar]; rewrite upd_role_other by (apply cld_role_ne_prod; exact Hc); exact (Hvc c Hc Hpast). }
        split; [exact (Haux false) | exact (Haux true)].
      + intros m0 Hm0. rewrite upd_mbar_other; [apply Hmb_other; exact Hm0|].
        unfold m; destruct is_e; destruct (Hm0 k idx Hk Hidx); assumption.
      + intros k0 c Hk0 Hc; unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> | Hne];
          [rewrite Hnext_nb0, (Hbar_sync k c Hk Hc), Hnb0; reflexivity | exact (Hbar_sync k0 c Hk0 Hc)].
      + exact Hbars.
  Qed.

  Lemma cld_step_phase0 : forall st p ppc cpc wmap a p',
    cld_inv_body cp P st p ppc cpc wmap 0 ->
    cluster_ready st p a p' ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> cld_inv cp P st' p').
  Proof.
    intros st p ppc cpc wmap a p' HI Hrd.
    destruct cld_pos as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    pose proof (ci_phase0 _ _ _ _ _ _ _ _ HI eq_refl) as
      (Hpinit & Hcinit & Hslots & Hunf & Hqueues & Hmb & Hmb_other & Hbar_sync & Hbars).
    destruct Hrd as [r a0 rest Hpr Har | b ps th Hne Hall | ps th Hne Hall | m mb Hm Hlt Htx].
    - (* CReadyRole *)
      assert (Hr_lt : r < 2 * n).
      { destruct (Nat.lt_ge_cases r (2 * n)) as [Hlt | Hge]; [exact Hlt|].
        rewrite (ci_progs_oob _ _ _ _ _ _ _ _ HI r Hge) in Hpr; discriminate. }
      destruct (cld_role_decomp r Hr_lt) as [[k [Hk ->]] | [k [c [Hk [Hc ->]]]]].
      + (* Producer k in phase 0 *)
        rewrite (ci_progs_prod _ _ _ _ _ _ _ _ HI k Hk) in Hpr.
        pose proof (Hpinit k Hk) as Hin.
        pose proof (ci_ppc_wf _ _ _ _ _ _ _ _ HI k Hk) as Hpwf.
        destruct (ppc k) as [[|a1 rem] | idx is_e | | | | | | |] eqn:Epc;
          try discriminate Hin.
        * (* PPInitSc [] -> init mfull 0 *)
          rewrite <- norm_ppc_init_acts in Hpr. cbn [norm_ppc_init prod_pc_acts] in Hpr.
          injection Hpr as <- <-.
          apply (cld_step_mbar_init_phase0 st p ppc cpc wmap k 0 false (PPMbar 0 true) _ HI Hk ltac:(lia));
            rewrite ?Epc; cbn [prod_init_done prod_fenced_init prod_past_bar0 ppc_in_init ppc_wf];
            try reflexivity; try lia; intros s e Hs; destruct s, e; reflexivity.
        * (* PPInitSc (a1 :: rem) -> scalar *)
          cbn [prod_pc_acts] in Hpr. injection Hpr as <- <-.
          cbn [ppc_wf] in Hpwf. cbn [forallb] in Hpwf. apply andb_prop in Hpwf as [Ha1 Hrem].
          destruct (step_scalar_phase0 st p ppc cpc wmap a1 HI (cld_prod cp k) (cld_prod_lt k Hk) Ha1)
            as (st1 & Hst1 & Enr & Ens & Eth & Esl & Emb & Emid & Ebr & Esy & Eunf & Erol).
          split; [eapply step_some_not_err; exact Hst1|].
          intros st' Hs'; rewrite Hst1 in Hs'; injection Hs' as <-.
          set (ppc' := fun k0 => if k0 =? k then PPInitSc rem else ppc k0).
          exists ppc', cpc, wmap, 0.
          constructor; try (rewrite ?Enr, ?Ens, ?Eth; first [apply (ci_n_roles _ _ _ _ _ _ _ _ HI) | apply (ci_n_slots _ _ _ _ _ _ _ _ HI) | apply (ci_threads _ _ _ _ _ _ _ _ HI)]); try lia.
          -- intros k0 Hk0; unfold set_prog, ppc'; destruct (Nat.eqb_spec k0 k) as [-> | Hne];
               [rewrite Nat.eqb_refl; reflexivity | rewrite (proj2 (Nat.eqb_neq _ _)) by (first [apply cld_prod_ne_prod; lia | apply cld_role_ne_prod; lia | apply not_eq_sym, cld_role_ne_prod; lia | apply cld_role_ne_role; lia]); apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0)].
          -- intros k0 c Hk0 Hc; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (first [apply cld_prod_ne_prod; lia | apply cld_role_ne_prod; lia | apply not_eq_sym, cld_role_ne_prod; lia | apply cld_role_ne_role; lia]); apply (ci_progs_cons _ _ _ _ _ _ _ _ HI k0 c Hk0 Hc).
          -- intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (pose proof (cld_prod_lt k Hk); lia); apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0).
          -- intros k0 Hk0; unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [exact Hrem | apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI k0 Hk0)].
          -- apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI).
          -- intros s0 e Hw; rewrite Esl, Hslots in Hw; discriminate.
          -- intros _. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]];
               try (rewrite ?Esl, ?Emb, ?Ebr, ?Eunf; assumption).
             ++ intros k0 Hk0; unfold ppc'; destruct (Nat.eqb_spec k0 k); [reflexivity | apply Hpinit; exact Hk0].
             ++ intros r0 Hr0; destruct (Erol r0) as (_ & Q1 & Q2 & Q3 & Q4 & Q5); rewrite Q1, Q2, Q3, Q4, Q5; apply Hqueues; exact Hr0.
             ++ intros k0 s Hk0 Hs; rewrite Emb. unfold ppc'.
                destruct (Hmb k0 s Hk0 Hs) as [Hf He].
                destruct (Nat.eqb_spec k0 k) as [-> | Hne]; [rewrite Epc in Hf, He; cbn in Hf, He; split; assumption|].
                split; [destruct (prod_init_done (ppc k0) s false); [destruct Hf as (vc & H1 & H2 & H3); exists vc; split; [exact H1 | split; [rewrite (proj1 (Erol _)); exact H2 | intros c Hc Hp; rewrite (proj1 (Erol _)); exact (H3 c Hc Hp)]] | exact Hf]
                       |destruct (prod_init_done (ppc k0) s true); [destruct He as (vc & H1 & H2 & H3); exists vc; split; [exact H1 | split; [rewrite (proj1 (Erol _)); exact H2 | intros c Hc Hp; rewrite (proj1 (Erol _)); exact (H3 c Hc Hp)]] | exact He]].
             ++ intros k0 c Hk0 Hc; unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> | Hne]; [rewrite (Hbar_sync k c Hk Hc), Epc; reflexivity | exact (Hbar_sync k0 c Hk0 Hc)].
        * (* PPMbar idx is_e *)
          cbn [ppc_wf] in Hpwf. destruct is_e.
          -- (* init mempty idx *)
             cbn [prod_pc_acts] in Hpr. injection Hpr as <- <-.
             destruct (Nat.lt_ge_cases (S idx) R) as [Hlt' | Hge'].
             ++ apply (cld_step_mbar_init_phase0 st p ppc cpc wmap k idx true (PPMbar (S idx) false) _ HI Hk Hpwf);
                  rewrite ?Epc; cbn [prod_init_done prod_fenced_init prod_past_bar0 ppc_in_init ppc_wf];
                  try reflexivity; try lia.
                ** rewrite Nat.ltb_irrefl, Nat.eqb_refl; reflexivity.
                ** intros s e Hs. destruct (Nat.eqb_spec s idx) as [-> | Hne]; destruct e; cbn [Bool.eqb andb negb].
                   --- rewrite (proj2 (Nat.ltb_lt _ _)) by lia; reflexivity.
                   --- rewrite (proj2 (Nat.ltb_lt _ _)) by lia; rewrite ?Nat.eqb_refl; cbn; rewrite ?orb_true_r; reflexivity.
                   --- destruct (Nat.ltb_spec s idx); [rewrite (proj2 (Nat.ltb_lt _ _)) by lia; reflexivity | rewrite (proj2 (Nat.ltb_ge _ _)) by lia; rewrite ?andb_false_r; reflexivity].
                   --- destruct (Nat.ltb_spec s idx); [rewrite (proj2 (Nat.ltb_lt _ _)) by lia; reflexivity | rewrite (proj2 (Nat.ltb_ge _ _)) by lia; rewrite ?andb_false_r, ?orb_false_r; reflexivity].
                ** exact (ppc_init_next_mbar_acts k idx Hlt').
             ++ apply (cld_step_mbar_init_phase0 st p ppc cpc wmap k idx true PPFence _ HI Hk Hpwf);
                  rewrite ?Epc; cbn [prod_init_done prod_fenced_init prod_past_bar0 ppc_in_init ppc_wf];
                  try reflexivity; try lia.
                ** rewrite Nat.ltb_irrefl, Nat.eqb_refl; reflexivity.
                ** intros s e Hs. destruct (Nat.eqb_spec s idx) as [-> | Hne]; destruct e; cbn [Bool.eqb andb negb];
                     try reflexivity;
                     try (rewrite (proj2 (Nat.ltb_lt _ _)) by lia; reflexivity);
                     try (rewrite ?Nat.eqb_refl; cbn; rewrite ?orb_true_r; reflexivity).
                ** replace (cld_R cp - S idx) with 0 by (unfold R in *; lia). reflexivity.
          -- (* init mfull idx *)
             cbn [prod_pc_acts] in Hpr. injection Hpr as <- <-.
             apply (cld_step_mbar_init_phase0 st p ppc cpc wmap k idx false (PPMbar idx true) _ HI Hk Hpwf);
               rewrite ?Epc; cbn [prod_init_done prod_fenced_init prod_past_bar0 ppc_in_init ppc_wf];
               try reflexivity; try lia.
             ++ rewrite Nat.ltb_irrefl, Nat.eqb_refl; reflexivity.
             ++ intros s e Hs. destruct (Nat.eqb_spec s idx) as [-> | Hne]; destruct e; cbn [Bool.eqb andb negb];
                  rewrite ?Nat.eqb_refl, ?Nat.ltb_irrefl, ?andb_false_r, ?orb_false_r, ?orb_true_r; try reflexivity;
                  try (rewrite (proj2 (Nat.eqb_neq s idx) Hne); cbn; rewrite ?andb_false_r, ?orb_false_r; reflexivity).
        * (* PPFence *)
          cbn [prod_pc_acts] in Hpr. injection Hpr as <- <-.
          assert (Hwf_a : act_wf st (ActFenceMbarInit (cld_prod cp k)) = true).
          { apply (cld_act_wf_simple cp st _ Hwf (ci_n_roles _ _ _ _ _ _ _ _ HI) (ci_n_slots _ _ _ _ _ _ _ _ HI) (ci_threads _ _ _ _ _ _ _ _ HI)).
            apply cld_prod_lt; exact Hk. }
          assert (Hstep : epoch_step st (ActFenceMbarInit (cld_prod cp k)) = epoch_step_core st (ActFenceMbarInit (cld_prod cp k)))
            by (unfold epoch_step; rewrite Hwf_a; reflexivity).
          split; [eapply step_some_not_err; rewrite Hstep; cbn [epoch_step_core]; reflexivity|].
          intros st' Hs'; rewrite Hstep in Hs'; cbn [epoch_step_core] in Hs'; injection Hs' as <-.
          set (ppc' := fun k0 => if k0 =? k then PPBar0 else ppc k0).
          exists ppc', cpc, wmap, 0.
          constructor; try (cbn; apply (ci_n_roles _ _ _ _ _ _ _ _ HI));
            try (cbn; apply (ci_n_slots _ _ _ _ _ _ _ _ HI));
            try (cbn; apply (ci_threads _ _ _ _ _ _ _ _ HI)); try lia.
          -- intros k0 Hk0; unfold set_prog, ppc'; destruct (Nat.eqb_spec k0 k) as [-> | Hne];
               [rewrite Nat.eqb_refl; reflexivity | rewrite (proj2 (Nat.eqb_neq _ _)) by (first [apply cld_prod_ne_prod; lia | apply cld_role_ne_prod; lia | apply not_eq_sym, cld_role_ne_prod; lia | apply cld_role_ne_role; lia]); apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0)].
          -- intros k0 c Hk0 Hc; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (first [apply cld_prod_ne_prod; lia | apply cld_role_ne_prod; lia | apply not_eq_sym, cld_role_ne_prod; lia | apply cld_role_ne_role; lia]); apply (ci_progs_cons _ _ _ _ _ _ _ _ HI k0 c Hk0 Hc).
          -- intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (pose proof (cld_prod_lt k Hk); lia); apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0).
          -- intros k0 Hk0; unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> |]; [exact I | apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI k0 Hk0)].
          -- apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI).
          -- intros s0 e Hw; cbn in Hw; rewrite Hslots in Hw; discriminate.
          -- intros _. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]; try assumption.
             ++ intros k0 Hk0; unfold ppc'; destruct (Nat.eqb_spec k0 k); [reflexivity | apply Hpinit; exact Hk0].
             ++ intros k0 s Hk0 Hs; unfold ppc'; cbn [es_mbars es_roles].
                destruct (Hmb k0 s Hk0 Hs) as [Hf He].
                destruct (Nat.eqb_spec k0 k) as [-> | Hne].
                ** rewrite Epc in Hf, He. cbn [prod_init_done prod_fenced_init] in *.
                   destruct Hf as (vcf & Hmf & _ & _). destruct He as (vce & Hme & _ & _).
                   split; [rewrite Hmf, Nat.eqb_refl; eexists; split; [reflexivity | split; [lia | intros c Hc Hp; rewrite (Hbar_sync k c Hk Hc), Epc in Hp; discriminate]]
                          |rewrite Hme, Nat.eqb_refl; eexists; split; [reflexivity | split; [lia | intros c Hc Hp; rewrite (Hbar_sync k c Hk Hc), Epc in Hp; discriminate]]].
                ** split.
                   --- destruct (prod_init_done (ppc k0) s false).
                       +++ destruct Hf as (vc & Hmv & Hvp & Hvc). rewrite Hmv.
                           rewrite (proj2 (Nat.eqb_neq _ _)) by (first [apply cld_prod_ne_prod; lia | apply cld_role_ne_prod; lia | apply not_eq_sym, cld_role_ne_prod; lia | apply cld_role_ne_role; lia]).
                           exists vc; auto.
                       +++ rewrite Hf; reflexivity.
                   --- destruct (prod_init_done (ppc k0) s true).
                       +++ destruct He as (vc & Hmv & Hvp & Hvc). rewrite Hmv.
                           rewrite (proj2 (Nat.eqb_neq _ _)) by (first [apply cld_prod_ne_prod; lia | apply cld_role_ne_prod; lia | apply not_eq_sym, cld_role_ne_prod; lia | apply cld_role_ne_role; lia]).
                           exists vc; auto.
                       +++ rewrite He; reflexivity.
             ++ intros m0 Hm0; cbn [es_mbars]; rewrite Hmb_other by exact Hm0; reflexivity.
             ++ intros k0 c Hk0 Hc; unfold ppc'; destruct (Nat.eqb_spec k0 k) as [-> | Hne]; [rewrite (Hbar_sync k c Hk Hc), Epc; reflexivity | exact (Hbar_sync k0 c Hk0 Hc)].
        * cbn [prod_pc_acts] in Hpr; injection Hpr as <- _; cbn in Har; discriminate.
        * cbn [prod_pc_acts] in Hpr; injection Hpr as <- _; cbn in Har; discriminate.
      + (* Consumer (k, c) in phase 0 *)
        rewrite (ci_progs_cons _ _ _ _ _ _ _ _ HI k c Hk Hc) in Hpr.
        pose proof (Hcinit k c Hk Hc) as Hin.
        pose proof (ci_cpc_wf _ _ _ _ _ _ _ _ HI k c Hk Hc) as Hcwf.
        destruct (cpc k c) as [[|a1 rem] | | | | | | |] eqn:Epc; try discriminate Hin.
        * cbn [cons_pc_acts] in Hpr; injection Hpr as <- _; cbn in Har; discriminate.
        * (* CPInitSc (a1 :: rem) -> scalar *)
          cbn [cons_pc_acts] in Hpr; injection Hpr as <- <-.
          cbn [cpc_wf] in Hcwf; destruct Hcwf as [Hsc Hwm]. cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha1 Hrem].
          destruct (step_scalar_phase0 st p ppc cpc wmap a1 HI (cld_role cp k c) (cld_role_lt k c Hk ltac:(unfold n, cld_n_roles_cta; lia)) Ha1)
            as (st1 & Hst1 & Enr & Ens & Eth & Esl & Emb & Emid & Ebr & Esy & Eunf & Erol).
          split; [eapply step_some_not_err; exact Hst1|].
          intros st' Hs'; rewrite Hst1 in Hs'; injection Hs' as <-.
          set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then CPInitSc rem else cpc k0 c0).
          exists ppc, cpc', wmap, 0.
          constructor; try (rewrite ?Enr, ?Ens, ?Eth; first [apply (ci_n_roles _ _ _ _ _ _ _ _ HI) | apply (ci_n_slots _ _ _ _ _ _ _ _ HI) | apply (ci_threads _ _ _ _ _ _ _ _ HI)]); try lia.
          -- intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (first [apply cld_prod_ne_prod; lia | apply cld_role_ne_prod; lia | apply not_eq_sym, cld_role_ne_prod; lia | apply cld_role_ne_role; lia]); apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0).
          -- intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'.
             destruct (Nat.eqb_spec k0 k) as [-> | Hkne]; destruct (Nat.eqb_spec c0 c) as [-> | Hcne]; cbn [andb];
               try (rewrite Nat.eqb_refl; reflexivity);
               rewrite (proj2 (Nat.eqb_neq _ _)) by (first [apply cld_prod_ne_prod; lia | apply cld_role_ne_prod; lia | apply not_eq_sym, cld_role_ne_prod; lia | apply cld_role_ne_role; lia]);
               apply (ci_progs_cons _ _ _ _ _ _ _ _ HI); assumption.
          -- intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (pose proof (cld_role_lt k c Hk ltac:(unfold n, cld_n_roles_cta; lia)); lia); apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hr0).
          -- apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI).
          -- intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn [andb];
               [cbn [cpc_wf]; split; [exact Hrem | exact Hwm] | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI) | apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI)]; assumption.
          -- intros s0 e Hw; rewrite Esl, Hslots in Hw; discriminate.
          -- intros _. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]];
               try (rewrite ?Esl, ?Emb, ?Ebr, ?Eunf; assumption).
             ++ intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k); destruct (Nat.eqb_spec c0 c); cbn; [reflexivity | apply Hcinit | apply Hcinit | apply Hcinit]; assumption.
             ++ intros r0 Hr0; destruct (Erol r0) as (_ & Q1 & Q2 & Q3 & Q4 & Q5); rewrite Q1, Q2, Q3, Q4, Q5; apply Hqueues; exact Hr0.
             ++ intros k0 s Hk0 Hs; rewrite Emb. destruct (Hmb k0 s Hk0 Hs) as [Hf He].
                split; [destruct (prod_init_done (ppc k0) s false); [destruct Hf as (vc & H1 & H2 & H3); exists vc; split; [exact H1 | split; [rewrite (proj1 (Erol _)); exact H2 | intros c0 Hc0 Hp; rewrite (proj1 (Erol _)); unfold cpc' in Hp; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn in Hp; try discriminate; apply H3; assumption]] | exact Hf]
                       |destruct (prod_init_done (ppc k0) s true); [destruct He as (vc & H1 & H2 & H3); exists vc; split; [exact H1 | split; [rewrite (proj1 (Erol _)); exact H2 | intros c0 Hc0 Hp; rewrite (proj1 (Erol _)); unfold cpc' in Hp; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn in Hp; try discriminate; apply H3; assumption]] | exact He]].
             ++ intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |]; destruct (Nat.eqb_spec c0 c) as [-> |]; cbn;
                  [rewrite <- (Hbar_sync k c Hk Hc), Epc; reflexivity | apply Hbar_sync | apply Hbar_sync | apply Hbar_sync]; assumption.
        * cbn [cons_pc_acts] in Hpr; injection Hpr as <- _; cbn in Har; discriminate.
        * cbn [cons_pc_acts] in Hpr; injection Hpr as <- _; cbn in Har; discriminate.
    - (* CReadyBar in phase 0: must be cld_bar0 cp k *)
      assert (Hr0_ex : exists r0, In r0 ps) by (destruct ps as [|r0 ?]; [contradiction | exists r0; left; reflexivity]).
      destruct Hr0_ex as [r0 Hin_r0].
      destruct (Hall r0 Hin_r0) as [rest0 Hr0].
      assert (Hr0_lt : r0 < 2 * n).
      { destruct (Nat.lt_ge_cases r0 (2 * n)) as [Hlt | Hge]; [exact Hlt|].
        rewrite (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hge) in Hr0; discriminate. }
      assert (Hbar_id : exists k, k < 2 /\ b = cld_bar cp k 0 /\ ps = cld_cta_roles cp k /\ th = cld_cta_threads cp).
      { destruct (cld_role_decomp r0 Hr0_lt) as [[k [Hk ->]] | [k [c [Hk [Hc ->]]]]].
        - rewrite (ci_progs_prod _ _ _ _ _ _ _ _ HI k Hk) in Hr0.
          pose proof (Hpinit k Hk) as Hin.
          destruct (ppc k) as [[|a1 rem] | idx is_e | | | | | | |] eqn:Epc; try discriminate Hin.
          + rewrite <- norm_ppc_init_acts in Hr0; cbn in Hr0; discriminate.
          + pose proof (ci_ppc_wf _ _ _ _ _ _ _ _ HI k Hk) as Hsc; rewrite Epc in Hsc; cbn in Hsc; apply andb_prop in Hsc as [Ha1 _].
            cbn [prod_pc_acts] in Hr0; injection Hr0 as E1 _; rewrite E1 in Ha1; cbn in Ha1; discriminate.
          + destruct is_e; cbn in Hr0; discriminate.
          + cbn in Hr0; discriminate.
          + cbn [prod_pc_acts] in Hr0; unfold cld_bar0 in Hr0; injection Hr0 as <- <- <- _. exists k; auto.
          + cbn in Hr0; discriminate.
        - rewrite (ci_progs_cons _ _ _ _ _ _ _ _ HI k c Hk Hc) in Hr0.
          pose proof (Hcinit k c Hk Hc) as Hin.
          destruct (cpc k c) as [[|a1 rem] | | | | | | |] eqn:Epc; try discriminate Hin.
          + cbn [cons_pc_acts] in Hr0; unfold cld_bar0 in Hr0; injection Hr0 as <- <- <- _. exists k; auto.
          + pose proof (ci_cpc_wf _ _ _ _ _ _ _ _ HI k c Hk Hc) as Hsc; rewrite Epc in Hsc; destruct Hsc as [Hsc _]; cbn in Hsc; apply andb_prop in Hsc as [Ha1 _].
            cbn [cons_pc_acts] in Hr0; injection Hr0 as E1 _; rewrite E1 in Ha1; cbn in Ha1; discriminate.
          + cbn [cons_pc_acts] in Hr0; unfold cld_bar0 in Hr0; injection Hr0 as <- <- <- _. exists k; auto.
          + cbn in Hr0; discriminate. }
      destruct Hbar_id as (k & Hk & -> & -> & ->).
      assert (Hprod_at : ppc k = PPBar0).
      { destruct (Hall (cld_prod cp k) (cld_prod_in_cta_roles k)) as [restp Hrp].
        rewrite (ci_progs_prod _ _ _ _ _ _ _ _ HI k Hk) in Hrp.
        pose proof (Hpinit k Hk) as Hin.
        destruct (ppc k) as [[|a1 rem] | idx is_e | | | | | | |] eqn:Epc; try discriminate Hin; try reflexivity.
        - rewrite <- norm_ppc_init_acts in Hrp; cbn in Hrp; discriminate.
        - pose proof (ci_ppc_wf _ _ _ _ _ _ _ _ HI k Hk) as Hsc; rewrite Epc in Hsc; cbn in Hsc; apply andb_prop in Hsc as [Ha1 _].
          cbn [prod_pc_acts] in Hrp; injection Hrp as E1 _; rewrite E1 in Ha1; cbn in Ha1; discriminate.
        - destruct is_e; cbn in Hrp; discriminate.
        - cbn in Hrp; discriminate.
        - cbn in Hrp; discriminate. }
      assert (Hcons_at : forall c, c < cld_n_cons cp -> cpc k c = CPInitSc [] \/ cpc k c = CPBar0).
      { intros c Hc.
        destruct (Hall (cld_role cp k c) (cld_cons_in_cta_roles k c Hc)) as [restc Hrc].
        rewrite (ci_progs_cons _ _ _ _ _ _ _ _ HI k c Hk Hc) in Hrc.
        pose proof (Hcinit k c Hk Hc) as Hin.
        destruct (cpc k c) as [[|a1 rem] | | | | | | |] eqn:Epc; try discriminate Hin; auto.
        - pose proof (ci_cpc_wf _ _ _ _ _ _ _ _ HI k c Hk Hc) as Hsc; rewrite Epc in Hsc; destruct Hsc as [Hsc _]; cbn in Hsc; apply andb_prop in Hsc as [Ha1 _].
          cbn [cons_pc_acts] in Hrc; injection Hrc as E1 _; rewrite E1 in Ha1; cbn in Ha1; discriminate.
        - cbn in Hrc; discriminate. }
      assert (Hwf_a : act_wf st (cld_bar0 cp k) = true).
      { apply (cld_act_wf_simple cp st _ Hwf (ci_n_roles _ _ _ _ _ _ _ _ HI) (ci_n_slots _ _ _ _ _ _ _ _ HI) (ci_threads _ _ _ _ _ _ _ _ HI)).
        repeat split.
        - intro H0; pose proof (cld_cta_roles_len k); rewrite H0 in *; cbn in *; lia.
        - apply Forall_forall; intros r Hr; apply cld_cta_roles_in in Hr as (lr & Hlr & ->); apply cld_role_lt; assumption.
        - apply cld_cta_roles_nodup.
        - rewrite cld_cta_roles_len; reflexivity.
        - apply cld_bar0_lt16; exact Hk. }
      assert (Hbar_ok : bar_ok st (cld_bar cp k 0) (cld_cta_roles cp k) (cld_cta_threads cp) = true).
      { unfold bar_ok. destruct (Hbars (cld_bar cp k 0)) as [Hnone | (k1 & Hk1 & Heqb & Hsome)].
        - rewrite Hnone; reflexivity.
        - apply cld_bar_inj in Heqb; [destruct Heqb as [<- _] | unfold B_, cld_n_bars_cta; lia | unfold B_, cld_n_bars_cta; lia].
          rewrite Hsome. unfold bar_rec_matches; cbn [fst snd]; rewrite role_set_eqb_refl, Nat.eqb_refl; reflexivity. }
      assert (Hstep : epoch_step st (cld_bar0 cp k) = Some (bar_sync_apply (bar_bind st (cld_bar cp k 0) (cld_cta_roles cp k) (cld_cta_threads cp)) (cld_cta_roles cp k))).
      { unfold epoch_step; rewrite Hwf_a; unfold cld_bar0; cbn [epoch_step_core].
        rewrite Hbar_ok. destruct (cld_cta_roles cp k) eqn:Ecr; [pose proof (cld_cta_roles_len k); rewrite Ecr in *; cbn in *; lia | reflexivity]. }
      split; [eapply step_some_not_err; exact Hstep|].
      intros st' Hs'; unfold cld_bar0 in Hstep; rewrite Hstep in Hs'; injection Hs' as <-.
      set (st_b := bar_bind st (cld_bar cp k 0) (cld_cta_roles cp k) (cld_cta_threads cp)).
      set (ppc' := fun k0 => if k0 =? k then PPCSync0 else ppc k0).
      set (cpc' := fun k0 c => if k0 =? k then CPCSync0 else cpc k0 c).
      exists ppc', cpc', wmap, 0.
      assert (Hstb_meta : es_n_roles st_b = es_n_roles st /\ es_n_slots st_b = es_n_slots st /\
        es_role_threads st_b = es_role_threads st /\ es_roles st_b = es_roles st /\
        es_slots st_b = es_slots st /\ es_mbars st_b = es_mbars st /\ es_unfenced st_b = es_unfenced st).
      { unfold st_b, bar_bind; destruct (es_bars st (cld_bar cp k 0)); repeat split. }
      destruct Hstb_meta as (B1 & B2 & B3 & B4 & B5 & B6 & B7).
      constructor;
        try (fold st_b; destruct (bar_sync_keeps_meta st_b (cld_cta_roles cp k) 0) as (M1 & M2 & M3 & _); rewrite ?M1, ?M2, ?M3, ?B1, ?B2, ?B3;
             first [apply (ci_n_roles _ _ _ _ _ _ _ _ HI) | apply (ci_n_slots _ _ _ _ _ _ _ _ HI) | apply (ci_threads _ _ _ _ _ _ _ _ HI)]);
        try lia.
      + intros k0 Hk0; unfold pass_barrier, ppc'.
        destruct (Nat.eqb_spec k0 k) as [-> | Hnek].
        * rewrite (proj2 (nat_in_list_true_iff _ _) (cld_prod_in_cta_roles k)).
          rewrite (ci_progs_prod _ _ _ _ _ _ _ _ HI k Hk), Hprod_at; reflexivity.
        * rewrite (proj2 (nat_in_list_false_iff _ _) (cld_prod_notin_cta_roles k0 k Hnek)).
          apply (ci_progs_prod _ _ _ _ _ _ _ _ HI k0 Hk0).
      + intros k0 c Hk0 Hc; unfold pass_barrier, cpc'.
        destruct (Nat.eqb_spec k0 k) as [-> | Hnek].
        * rewrite (proj2 (nat_in_list_true_iff _ _) (cld_cons_in_cta_roles k c Hc)).
          rewrite (ci_progs_cons _ _ _ _ _ _ _ _ HI k c Hk Hc).
          destruct (Hcons_at c Hc) as [-> | ->]; reflexivity.
        * rewrite (proj2 (nat_in_list_false_iff _ _) (cld_cons_notin_cta_roles k0 c k Hc Hnek)).
          apply (ci_progs_cons _ _ _ _ _ _ _ _ HI k0 c Hk0 Hc).
      + intros r1 Hr1; unfold pass_barrier.
        rewrite (proj2 (nat_in_list_false_iff _ _)) by (intro Hin; apply cld_cta_roles_in in Hin as (lr & Hlr & ->); pose proof (cld_role_lt k lr Hk Hlr); lia).
        apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r1 Hr1).
      + intros k0 Hk0; unfold ppc'; destruct (Nat.eqb_spec k0 k); [exact I | apply (ci_ppc_wf _ _ _ _ _ _ _ _ HI k0 Hk0)].
      + intros k0 c Hk0 Hc; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [-> |].
        * pose proof (ci_cpc_wf _ _ _ _ _ _ _ _ HI k c Hk Hc) as Hwfc.
          destruct (Hcons_at c Hc) as [Ec | Ec]; rewrite Ec in Hwfc; cbn [cpc_wf] in *; tauto.
        * apply (ci_cpc_wf _ _ _ _ _ _ _ _ HI k0 c Hk0 Hc).
      + intros s0 e Hw; destruct (bar_sync_keeps_meta st_b (cld_cta_roles cp k) 0) as (_ & _ & _ & M4 & _); rewrite M4, B5, Hslots in Hw; discriminate.
      + intros _. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]].
        * intros k0 Hk0; unfold ppc'; destruct (Nat.eqb_spec k0 k); [reflexivity | apply Hpinit; exact Hk0].
        * intros k0 c Hk0 Hc; unfold cpc'; destruct (Nat.eqb_spec k0 k); [reflexivity | apply Hcinit; assumption].
        * intros s; destruct (bar_sync_keeps_meta st_b (cld_cta_roles cp k) 0) as (_ & _ & _ & M4 & _); rewrite M4, B5; apply Hslots.
        * destruct (bar_sync_keeps_meta st_b (cld_cta_roles cp k) 0) as (_ & _ & _ & _ & _ & _ & _ & M8 & _); rewrite M8, B7; exact Hunf.
        * intros r1 Hr1; destruct (bar_sync_keeps_meta st_b (cld_cta_roles cp k) r1) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & M10 & M11 & M12);
            destruct (bar_sync_keeps_bulk_syncs st_b (cld_cta_roles cp k) r1) as (Mb1 & Mb2 & _);
            rewrite M10, M11, M12, Mb1, Mb2, B4; apply Hqueues; exact Hr1.
        * intros k0 s Hk0 Hs; destruct (bar_sync_keeps_meta st_b (cld_cta_roles cp k) 0) as (_ & _ & _ & _ & M5 & _); rewrite M5, B6.
          unfold ppc', cpc'. destruct (Hmb k0 s Hk0 Hs) as [Hf He].
          pose proof (fun r q => bar_sync_vc_ge st_b (cld_cta_roles cp k) r q (cld_cta_roles_nodup k)) as Hvcg.
          destruct (Nat.eqb_spec k0 k) as [-> | Hnek].
          -- rewrite Hprod_at in Hf, He. cbn [prod_init_done prod_fenced_init] in *.
             destruct Hf as (vcf & Hmf & Hvpf & _). destruct He as (vce & Hme & Hvpe & _).
             split.
             ++ exists vcf; repeat split; [exact Hmf| |].
                ** pose proof (proj1 (Hvcg (cld_prod cp k) (cld_prod cp k))) as Hg; rewrite B4 in Hg; lia.
                ** intros c Hc _. pose proof (proj2 (Hvcg (cld_role cp k c) (cld_prod cp k))) as Hg.
                   rewrite B4 in Hg.
                   specialize (Hg (cld_cons_in_cta_roles k c Hc) (cld_prod cp k) (cld_prod_in_cta_roles k)).
                   lia.
             ++ exists vce; repeat split; [exact Hme| |].
                ** pose proof (proj1 (Hvcg (cld_prod cp k) (cld_prod cp k))) as Hg; rewrite B4 in Hg; lia.
                ** intros c Hc _. pose proof (proj2 (Hvcg (cld_role cp k c) (cld_prod cp k))) as Hg.
                   rewrite B4 in Hg.
                   specialize (Hg (cld_cons_in_cta_roles k c Hc) (cld_prod cp k) (cld_prod_in_cta_roles k)).
                   lia.
          -- split.
             ++ destruct (prod_init_done (ppc k0) s false); [|exact Hf].
                destruct Hf as (vc & H1 & H2 & H3); exists vc; repeat split; [exact H1| |].
                ** pose proof (proj1 (Hvcg (cld_prod cp k0) (cld_prod cp k0))) as Hg; rewrite B4 in Hg; lia.
                ** intros c Hc Hp; pose proof (proj1 (Hvcg (cld_role cp k0 c) (cld_prod cp k0))) as Hg; rewrite B4 in Hg; pose proof (H3 c Hc Hp); lia.
             ++ destruct (prod_init_done (ppc k0) s true); [|exact He].
                destruct He as (vc & H1 & H2 & H3); exists vc; repeat split; [exact H1| |].
                ** pose proof (proj1 (Hvcg (cld_prod cp k0) (cld_prod cp k0))) as Hg; rewrite B4 in Hg; lia.
                ** intros c Hc Hp; pose proof (proj1 (Hvcg (cld_role cp k0 c) (cld_prod cp k0))) as Hg; rewrite B4 in Hg; pose proof (H3 c Hc Hp); lia.
        * intros m0 Hm0; destruct (bar_sync_keeps_meta st_b (cld_cta_roles cp k) 0) as (_ & _ & _ & _ & M5 & _); rewrite M5, B6; apply Hmb_other; exact Hm0.
        * intros k0 c Hk0 Hc; unfold ppc', cpc'; destruct (Nat.eqb_spec k0 k); [reflexivity | exact (Hbar_sync k0 c Hk0 Hc)].
        * intros b0; destruct (bar_sync_keeps_meta st_b (cld_cta_roles cp k) 0) as (_ & _ & _ & _ & _ & _ & M7 & _); rewrite M7.
          unfold st_b, bar_bind; destruct (es_bars st (cld_bar cp k 0)); [exact (Hbars b0)|].
          destruct (Nat.eqb_spec b0 (cld_bar cp k 0)) as [-> | Hbne];
            [right; exists k; rewrite upd_bar_same; auto | rewrite upd_bar_other by exact Hbne; exact (Hbars b0)].
    - (* CReadyCluster in phase 0 -> transition to gphase = 1! *)
      assert (Hr0_ex : exists r0, In r0 ps) by (destruct ps as [|r0 ?]; [contradiction | exists r0; left; reflexivity]).
      destruct Hr0_ex as [r0 Hin_r0].
      destruct (Hall r0 Hin_r0) as [rest0 Hr0].
      assert (Hr0_lt : r0 < 2 * n).
      { destruct (Nat.lt_ge_cases r0 (2 * n)) as [Hlt | Hge]; [exact Hlt|].
        rewrite (ci_progs_oob _ _ _ _ _ _ _ _ HI r0 Hge) in Hr0; discriminate. }
      assert (Hcs_eq : ps = PtxClusterWf.all_roles L /\ th = cl_T L).
      { destruct (cld_role_decomp r0 Hr0_lt) as [[k [Hk ->]] | [k [c [Hk [Hc ->]]]]].
        - rewrite (ci_progs_prod _ _ _ _ _ _ _ _ HI k Hk) in Hr0.
          pose proof (Hpinit k Hk) as Hin.
          destruct (ppc k) as [[|a1 rem] | idx is_e | | | | | | |] eqn:Epc; try discriminate Hin.
          + rewrite <- norm_ppc_init_acts in Hr0; cbn in Hr0; discriminate.
          + pose proof (ci_ppc_wf _ _ _ _ _ _ _ _ HI k Hk) as Hsc; rewrite Epc in Hsc; cbn in Hsc; apply andb_prop in Hsc as [Ha1 _].
            cbn [prod_pc_acts] in Hr0; injection Hr0 as E1 _; rewrite E1 in Ha1; cbn in Ha1; discriminate.
          + destruct is_e; cbn in Hr0; discriminate.
          + cbn in Hr0; discriminate.
          + cbn in Hr0; discriminate.
          + cbn [prod_pc_acts] in Hr0; unfold csync in Hr0; injection Hr0 as <- <- _. auto.
        - rewrite (ci_progs_cons _ _ _ _ _ _ _ _ HI k c Hk Hc) in Hr0.
          pose proof (Hcinit k c Hk Hc) as Hin.
          destruct (cpc k c) as [[|a1 rem] | | | | | | |] eqn:Epc; try discriminate Hin.
          + cbn in Hr0; discriminate.
          + pose proof (ci_cpc_wf _ _ _ _ _ _ _ _ HI k c Hk Hc) as Hsc; rewrite Epc in Hsc; destruct Hsc as [Hsc _]; cbn in Hsc; apply andb_prop in Hsc as [Ha1 _].
            cbn [cons_pc_acts] in Hr0; injection Hr0 as E1 _; rewrite E1 in Ha1; cbn in Ha1; discriminate.
          + cbn in Hr0; discriminate.
          + cbn [cons_pc_acts] in Hr0; unfold csync in Hr0; injection Hr0 as <- <- _. auto. }
      destruct Hcs_eq as [-> ->].
      assert (Hall_prod : forall k, k < 2 -> ppc k = PPCSync0).
      { intros k Hk.
        destruct (Hall (cld_prod cp k) (proj2 (in_all_roles L _) (cld_prod_lt k Hk))) as [restp Hrp].
        rewrite (ci_progs_prod _ _ _ _ _ _ _ _ HI k Hk) in Hrp.
        pose proof (Hpinit k Hk) as Hin.
        destruct (ppc k) as [[|a1 rem] | idx is_e | | | | | | |] eqn:Epc; try discriminate Hin; try reflexivity.
        - rewrite <- norm_ppc_init_acts in Hrp; cbn in Hrp; discriminate.
        - pose proof (ci_ppc_wf _ _ _ _ _ _ _ _ HI k Hk) as Hsc; rewrite Epc in Hsc; cbn in Hsc; apply andb_prop in Hsc as [Ha1 _].
          cbn [prod_pc_acts] in Hrp; injection Hrp as E1 _; rewrite E1 in Ha1; cbn in Ha1; discriminate.
        - destruct is_e; cbn in Hrp; discriminate.
        - cbn in Hrp; discriminate.
        - cbn in Hrp; discriminate. }
      assert (Hall_cons : forall k c, k < 2 -> c < cld_n_cons cp -> cpc k c = CPCSync0).
      { intros k c Hk Hc.
        destruct (Hall (cld_role cp k c) (proj2 (in_all_roles L _) (cld_role_lt k c Hk ltac:(unfold n, cld_n_roles_cta; lia)))) as [restc Hrc].
        rewrite (ci_progs_cons _ _ _ _ _ _ _ _ HI k c Hk Hc) in Hrc.
        pose proof (Hcinit k c Hk Hc) as Hin.
        destruct (cpc k c) as [[|a1 rem] | | | | | | |] eqn:Epc; try discriminate Hin; try reflexivity.
        - cbn in Hrc; discriminate.
        - pose proof (ci_cpc_wf _ _ _ _ _ _ _ _ HI k c Hk Hc) as Hsc; rewrite Epc in Hsc; destruct Hsc as [Hsc _]; cbn in Hsc; apply andb_prop in Hsc as [Ha1 _].
          cbn [cons_pc_acts] in Hrc; injection Hrc as E1 _; rewrite E1 in Ha1; cbn in Ha1; discriminate.
        - cbn in Hrc; discriminate. }
      assert (Hwf_a : act_wf st (csync L) = true).
      { unfold csync.
        apply (cld_act_wf_simple cp st _ Hwf (ci_n_roles _ _ _ _ _ _ _ _ HI) (ci_n_slots _ _ _ _ _ _ _ _ HI) (ci_threads _ _ _ _ _ _ _ _ HI)).
        repeat split.
        - apply Forall_forall; intros r Hr; apply in_all_roles in Hr; exact Hr.
        - unfold PtxClusterWf.all_roles; apply seq_NoDup.
        - unfold PtxClusterWf.all_roles; rewrite length_seq; reflexivity.
        - unfold PtxClusterWf.all_roles; rewrite length_seq; cbn [cl_n cl_T L cld_layout]; unfold cld_cta_threads; lia. }
      assert (Hquiet : tma_quiet st = true).
      { unfold tma_quiet; rewrite forallb_forall; intros m0 _.
        destruct (es_mbars st m0) as [mb0|] eqn:Em0; [|reflexivity].
        destruct (Nat.lt_ge_cases m0 (2 * M_)) as [Hltm | Hgem].
        - set (km := m0 / M_). set (lm := m0 mod M_).
          assert (Hkm : km < 2) by (unfold km; apply Nat.Div0.div_lt_upper_bound; lia).
          assert (Hlm : lm < M_) by (unfold lm; apply Nat.mod_upper_bound; lia).
          assert (Heqm : m0 = km * M_ + lm) by (unfold km, lm; pose proof (Nat.div_mod m0 M_ ltac:(lia)); lia).
          destruct (Nat.lt_ge_cases lm R) as [Hlr | Hgr].
          + destruct (Hmb km lm Hkm Hlr) as [Hf _]. rewrite Hall_prod in Hf by exact Hkm.
            cbn in Hf; destruct Hf as (vc & Hmv & _).
            replace (cld_mfull cp km lm) with m0 in Hmv by (unfold cld_mfull; fold M_; lia).
            rewrite Hmv in Em0; injection Em0 as <-; reflexivity.
          + destruct (Hmb km (lm - R) Hkm ltac:(unfold M_, R, cld_n_mbars_cta in *; lia)) as [_ He].
            rewrite Hall_prod in He by exact Hkm. cbn in He; destruct He as (vc & Hmv & _).
            replace (cld_mempty cp km (lm - R)) with m0 in Hmv by (unfold cld_mempty; fold M_ R; lia).
            rewrite Hmv in Em0; injection Em0 as <-; reflexivity.
        - exfalso. rewrite Hmb_other in Em0; [discriminate|].
          intros k0 s0 Hk0 Hs0; destruct k0 as [|[|?]]; try lia; split; unfold cld_mfull, cld_mempty; unfold M_, R, cld_n_mbars_cta in *; lia. }
      assert (Hstep : epoch_step st (csync L) = Some (bar_sync_apply st (PtxClusterWf.all_roles L))).
      { unfold epoch_step; rewrite Hwf_a; unfold csync; cbn [epoch_step_core].
        rewrite Hquiet. destruct (PtxClusterWf.all_roles L) eqn:Ecr; [unfold PtxClusterWf.all_roles in Ecr; cbn [cl_n L cld_layout] in Ecr; destruct (2 * cld_n_roles_cta cp) eqn:E2n; [unfold n in Hn; lia | cbn in Ecr; discriminate] | reflexivity]. }
      split; [eapply step_some_not_err; exact Hstep|].
      intros st' Hs'; unfold csync in Hstep; rewrite Hstep in Hs'; injection Hs' as <-.
      exists ppc_after_csync0, cpc_after_csync0, wmap0, 1.
      pose proof (bar_sync_keeps_meta st (PtxClusterWf.all_roles L)) as Hbm.
      pose proof (bar_sync_keeps_bulk_syncs st (PtxClusterWf.all_roles L)) as Hbb.
      pose proof (fun r q => bar_sync_vc_ge st (PtxClusterWf.all_roles L) r q (seq_NoDup _ _)) as Hvcg.
      constructor;
        try (destruct (Hbm 0) as (M1 & M2 & M3 & _); rewrite ?M1, ?M2, ?M3;
             first [apply (ci_n_roles _ _ _ _ _ _ _ _ HI) | apply (ci_n_slots _ _ _ _ _ _ _ _ HI) | apply (ci_threads _ _ _ _ _ _ _ _ HI)]);
        try lia.
      + intros k Hk; unfold pass_barrier.
        rewrite (proj2 (nat_in_list_true_iff _ _) (proj2 (in_all_roles L _) (cld_prod_lt k Hk))).
        rewrite (ci_progs_prod _ _ _ _ _ _ _ _ HI k Hk), Hall_prod by exact Hk.
        cbn [prod_pc_acts tl]. symmetry; apply prod_pc_acts_after_csync0.
      + intros k c Hk Hc; unfold pass_barrier.
        rewrite (proj2 (nat_in_list_true_iff _ _) (proj2 (in_all_roles L _) (cld_role_lt k c Hk ltac:(unfold n, cld_n_roles_cta; lia)))).
        rewrite (ci_progs_cons _ _ _ _ _ _ _ _ HI k c Hk Hc), Hall_cons by assumption.
        cbn [cons_pc_acts tl]. symmetry; apply cons_pc_acts_after_csync0.
      + intros r1 Hr1; unfold pass_barrier.
        rewrite (proj2 (nat_in_list_false_iff _ _)) by (intro Hin; apply in_all_roles in Hin; cbn [cl_n L cld_layout] in Hin; fold n in Hin; lia).
        apply (ci_progs_oob _ _ _ _ _ _ _ _ HI r1 Hr1).
      + exact ppc_wf_after_csync0.
      + exact cpc_wf_after_csync0.
      + intros s0 e Hw; destruct (Hbm 0) as (_ & _ & _ & M4 & _); rewrite M4, Hslots in Hw; discriminate.
      + intros _. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]].
        * intros k Hk; destruct (ppc_after_csync0_g0 k) as (_ & _ & _ & _ & _ & _ & _ & H1 & H2); auto.
        * intros k c Hk Hc; destruct (cpc_after_csync0_zeros k c 0) as (_ & _ & _ & _ & _ & _ & _ & H1 & H2); auto.
        * intros m0 Hm0; destruct (Hbm 0) as (_ & _ & _ & _ & M5 & _); rewrite M5; apply Hmb_other; exact Hm0.
        * (* Empty mbarriers at start of phase 1 *)
          intros k s Hk Hs; destruct (Hbm 0) as (_ & _ & _ & _ & M5 & _); rewrite M5.
          destruct (Hmb k s Hk Hs) as [_ He]; rewrite Hall_prod in He by exact Hk; cbn in He.
          destruct He as (vc & Hme & Hvp & _).
          eexists; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try exact Hme; try reflexivity; try lia.
          -- intros r Hr; unfold mbar_visible_to; cbn [mb_init_role mb_fenced_init mb_init_vc].
             destruct (r =? cld_prod cp k); [reflexivity|]. cbn [andb]; apply vc_happens_after_iff.
             pose proof (proj2 (Hvcg r (cld_prod cp k)) (proj2 (in_all_roles L _) Hr) (cld_prod cp k) (proj2 (in_all_roles L _) (cld_prod_lt k Hk))); lia.
          -- intros c Hc; destruct (cpc_after_csync0_zeros k c s) as (_ & _ & H1 & _); destruct (cpc_after_csync0_zeros (1-k) c s) as (_ & _ & _ & H2 & _); cbn [mb_phase]; lia.
          -- cbn [mb_arrived mb_phase]. unfold sum_cons. symmetry.
             induction (seq 0 (cld_n_cons cp)) as [|c cs IH]; cbn [fold_right]; [reflexivity|].
             destruct (cpc_after_csync0_zeros k c s) as (_ & _ & H1 & _); destruct (cpc_after_csync0_zeros (1-k) c s) as (_ & _ & _ & H2 & _).
             rewrite H1, H2, IH; reflexivity.
          -- cbn [mb_arrived]; unfold cld_empty_arrivals; lia.
          -- unfold p_started; destruct (ppc_after_csync0_g0 k) as (Hg & Hpw & _); rewrite Hg, Hpw, andb_false_r, rev_of_0 by lia; cbn; lia.
          -- intros p' Hp'; cbn in Hp'; lia.
          -- intros c Hc H1; destruct (cpc_after_csync0_zeros k c s) as (_ & _ & Hz & _); rewrite Hz in H1; cbn in H1; discriminate.
          -- intros c Hc H1; destruct (cpc_after_csync0_zeros (1-k) c s) as (_ & _ & _ & Hz & _); rewrite Hz in H1; cbn in H1; discriminate.
          -- intros p' cvc Hp'; cbn in Hp'; lia.
        * (* Full mbarriers at start of phase 1 *)
          intros k s Hk Hs; destruct (Hbm 0) as (_ & _ & _ & _ & M5 & _); rewrite M5.
          destruct (Hmb k s Hk Hs) as [Hf _]; rewrite Hall_prod in Hf by exact Hk; cbn in Hf.
          destruct Hf as (vc & Hmf & Hvp & _).
          destruct (ppc_after_csync0_g0 k) as (Hgk & _ & Hpek & Howk & Hprk & Holk & Hplk & _).
          destruct (ppc_after_csync0_g0 (1 - k)) as (Hgo & _ & _ & _ & Hpro & _ & Hplo & _).
          eexists; repeat (cbv zeta; match goal with |- _ /\ _ => split end); try exact Hmf; try reflexivity; try lia;
            try (unfold p_exp; rewrite Hgk, Hpek, andb_false_r, rev_of_0 by lia; cbn; lia);
            try (intros x _; unfold p_leg_own; rewrite Hgk, Howk, rev_of_0 by lia; cbn; lia);
            try (intros x _; unfold p_leg_peer; rewrite Hgo, Hpro, rev_of_0 by lia; cbn; lia).
          -- intros r Hr; unfold mbar_visible_to; cbn [mb_init_role mb_fenced_init mb_init_vc].
             destruct (r =? cld_prod cp k); [reflexivity|]. cbn [andb]; apply vc_happens_after_iff.
             pose proof (proj2 (Hvcg r (cld_prod cp k)) (proj2 (in_all_roles L _) Hr) (cld_prod cp k) (proj2 (in_all_roles L _) (cld_prod_lt k Hk))); lia.
          -- cbn [mb_issued_tmas mb_phase]; unfold p_own_legs_total, p_peer_legs_total;
               rewrite Hgk, Hgo, Holk, Hplo, !rev_of_0 by lia; reflexivity.
          -- constructor.
          -- intros c Hc; destruct (cpc_after_csync0_zeros k c s) as (Hz & _); rewrite Hz; cbn; lia.
          -- intros p' Hp'; cbn in Hp'; lia.
        * (* Stage slots at start of phase 1 *)
          intros k s x Hk Hs Hx.
          destruct (Hbm 0) as (_ & _ & _ & M4 & M5 & _ & _ & M8 & _).
          repeat (cbv zeta; match goal with |- _ /\ _ => split end).
          -- unfold slot_reads_fenced; rewrite M8, Hunf; reflexivity.
          -- unfold slot_store_fenced; rewrite M4, Hslots; reflexivity.
          -- intros mb0 Hmb0. rewrite M5 in Hmb0.
             destruct (Hmb k s Hk Hs) as [Hf _]; rewrite Hall_prod in Hf by exact Hk; cbn in Hf.
             destruct Hf as (vc & Hmf & _); rewrite Hmf in Hmb0; injection Hmb0 as <-.
             destruct (ppc_after_csync0_g0 k) as (Hgk & _ & _ & Howk & _).
             destruct (ppc_after_csync0_g0 (1 - k)) as (Hgo & _ & _ & _ & Hpro & _).
             assert (Hleg0 : (if nat_in_list x (cld_local_slots cp k s) || nat_in_list x (cld_mc_slots cp k s)
                              then p_leg_own cp P k (ppc_after_csync0 k) s x
                              else p_leg_peer cp P (1 - k) (ppc_after_csync0 (1 - k)) s x) = 0).
             { destruct (_ || _); [unfold p_leg_own; rewrite Hgk, Howk, rev_of_0 by lia | unfold p_leg_peer; rewrite Hgo, Hpro, rev_of_0 by lia]; reflexivity. }
             rewrite Hleg0; cbn [mb_phase]. split; [intro H; discriminate|].
             intros _; split; [intros _; rewrite M4; apply Hslots | intros p' Hp'; discriminate].
        * (* Producer queues empty *)
          intros k Hk; destruct (Hbm (cld_prod cp k)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & M10 & M11 & M12);
            destruct (Hbb (cld_prod cp k)) as (Mb1 & Mb2 & _);
            cbv zeta; rewrite M10, M11, M12, Mb1, Mb2; apply Hqueues; apply cld_prod_lt; exact Hk.
        * (* Consumer queues and private slots *)
          intros k c Hk Hc; destruct (Hbm (cld_role cp k c)) as (_ & _ & _ & M4 & _ & _ & _ & _ & _ & M10 & M11 & M12);
            destruct (Hbb (cld_role cp k c)) as (Mb1 & Mb2 & _);
            destruct (Hqueues (cld_role cp k c) (cld_role_lt k c Hk ltac:(unfold n, cld_n_roles_cta; lia))) as (Q1 & Q2 & Q3 & Q4 & Q5);
            destruct (cpc_after_csync0_zeros k c 0) as (_ & _ & _ & _ & Hqs & Hps & Hbp & _).
          cbv zeta; rewrite M10, M11, M12, Mb1, Mb2, Q1, Q2, Q3, Q4, Q5, Hqs, Hps, Hbp.
          cbv zeta iota; repeat (match goal with |- _ /\ _ => split end); try reflexivity; try (apply Forall2_nil).
          -- intros s0 p0 _ Hp0; destruct (cpc_after_csync0_zeros k c s0) as (Hz & _); lia.
          -- intros t ck rem Hsub; unfold cpc_after_csync0 in Hsub; destruct (cldp_cons_pre P k c); [destruct T; [discriminate|] | discriminate]; discriminate.
          -- intros s0 ph Hs0 Hd; destruct (cpc_after_csync0_zeros k c s0) as (_ & Hz & _); lia.
          -- intros x _; rewrite M4, Hslots; cbn; repeat split; intros; try discriminate; contradiction.
          -- intros x _; rewrite M4, Hslots; cbn; repeat split; intros; try discriminate; contradiction.
        * (* Barriers *)
          intros b0; destruct (Hbm 0) as (_ & _ & _ & _ & _ & _ & M7 & _); rewrite M7.
          destruct (Hbars b0) as [H1 | H2]; [left; exact H1 | right; left; exact H2].
    - (* CReadyTma in phase 0: impossible since all mb_issued_tmas = 0 *)
      exfalso.
      destruct (Nat.lt_ge_cases m (2 * M_)) as [Hltm | Hgem].
      + set (km := m / M_). set (lm := m mod M_).
        assert (Hkm : km < 2) by (unfold km; apply Nat.Div0.div_lt_upper_bound; lia).
        assert (Hlm : lm < M_) by (unfold lm; apply Nat.mod_upper_bound; lia).
        assert (Heqm : m = km * M_ + lm) by (unfold km, lm; pose proof (Nat.div_mod m M_ ltac:(lia)); lia).
        destruct (Nat.lt_ge_cases lm R) as [Hlr | Hgr].
        * destruct (Hmb km lm Hkm Hlr) as [Hf _].
          replace (cld_mfull cp km lm) with m in Hf by (unfold cld_mfull; fold M_; lia).
          destruct (prod_init_done (ppc km) lm false); [destruct Hf as (vc & Hmv & _); rewrite Hmv in Hm; injection Hm as <-; cbn in Hlt; lia | rewrite Hf in Hm; discriminate].
        * destruct (Hmb km (lm - R) Hkm ltac:(unfold M_, R, cld_n_mbars_cta in *; lia)) as [_ He].
          replace (cld_mempty cp km (lm - R)) with m in He by (unfold cld_mempty; fold M_ R; lia).
          destruct (prod_init_done (ppc km) (lm - R) true); [destruct He as (vc & Hmv & _); rewrite Hmv in Hm; injection Hm as <-; cbn in Hlt; lia | rewrite He in Hm; discriminate].
      + rewrite Hmb_other in Hm; [discriminate|].
        intros k0 s0 Hk0 Hs0; destruct k0 as [|[|?]]; try lia; split; unfold cld_mfull, cld_mempty; unfold M_, R, cld_n_mbars_cta in *; lia.
  Qed.
End CldSafeInit.
