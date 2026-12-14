(** * Epilogue, tile loop, closing sync, and top-level soundness for 2-CTA Cluster Direct-RNE
    (KCert #1702 Part 2 / #1706 Wave 3).

    Completes the knowledge proof on top of [ClusterDirectKnowEnd.cksched_chunk]:
    - Consumer-private epilogue items ([CldEpiSc], [CldEpiBulk], [CldEpiCarryWrite],
      [CldEpiCarryRead], [CldEpiConsBar]);
    - Chunk loop, tile loop, and closing [csync L] with [tma_quiet];
    - [cld_program_phased_mc] and [cld_program_sound].

    Definitions and proofs only; no hardware hypothesis, no axiom. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxClusterSched PtxClusterPhases PtxClusterWf.
From Kcert.Analyses.staged Require Import MbarPhaseSound PhasedRingDef ClusterLower
  ClusterDirectDef ClusterDirectSafe ClusterDirectSafeInit ClusterDirectSafeProd
  ClusterDirectSafeCons ClusterDirectSafeEnd ClusterPhaseSoundMc
  ClusterDirectKnow ClusterDirectKnowEnd.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Arguments Nat.div _ _ : simpl never.
Local Arguments Nat.modulo _ _ : simpl never.
Local Ltac split_and := repeat match goal with |- _ /\ _ => split end.

(** ** 1. Epilogue Cleanliness Discipline for Carry Slots *)

Definition cld_epi_item_clean (clean : slot_id -> bool) (it : cld_epi_item) : Prop :=
  match it with
  | CldEpiSc _ => True
  | CldEpiBulk _ _ => True
  | CldEpiCarryWrite s _ _ => clean s = true
  | CldEpiCarryRead s _ _ => clean s = true
  | CldEpiCarryRW _ _ _ _ => False
  | CldEpiConsBar => True
  end.

Definition cld_epi_step_clean (clean : slot_id -> bool) (it : cld_epi_item) : slot_id -> bool :=
  match it with
  | CldEpiSc _ => clean
  | CldEpiBulk _ _ => fun _ => true
  | CldEpiCarryWrite s _ _ => fun x => if x =? s then false else clean x
  | CldEpiCarryRead s _ _ => fun x => if x =? s then false else clean x
  | CldEpiCarryRW _ _ _ _ => clean
  | CldEpiConsBar => fun _ => true
  end.

Fixpoint cld_epi_items_clean (clean : slot_id -> bool) (its : list cld_epi_item) : Prop :=
  match its with
  | [] => True
  | it :: rest => cld_epi_item_clean clean it /\ cld_epi_items_clean (cld_epi_step_clean clean it) rest
  end.

Fixpoint cld_epi_items_after_clean (clean : slot_id -> bool) (its : list cld_epi_item) : slot_id -> bool :=
  match its with
  | [] => clean
  | it :: rest => cld_epi_items_after_clean (cld_epi_step_clean clean it) rest
  end.

Fixpoint cld_tiles_epi_clean (clean : slot_id -> bool) (epi : nat -> list cld_epi_item) (t n : nat) : Prop :=
  match n with
  | 0 => True
  | S n' =>
      cld_epi_items_clean clean (epi t) /\
      cld_tiles_epi_clean (cld_epi_items_after_clean clean (epi t)) epi (S t) n'
  end.

Section CldKnowFinal.
  Variables (cp : cld_params) (P : cld_program).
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

  (** Helper: [lock_k_inv] frame preservation under a single-role epilogue action
      that only modifies role [(k, c)]'s private slots, clocks, or knowledge. *)
  Lemma cld_slot_inj_k : forall k1 x1 k2 x2,
    k1 < 2 -> k2 < 2 -> x1 < cld_S cp -> x2 < cld_S cp ->
    cld_slot cp k1 x1 = cld_slot cp k2 x2 -> k1 = k2 /\ x1 = x2.
  Proof.
    intros k1 x1 k2 x2 Hk1 Hk2 Hx1 Hx2 Heq.
    unfold cld_slot in Heq; destruct k1 as [|[|?]]; destruct k2 as [|[|?]]; lia.
  Qed.

  Lemma cld_role_inj_k : forall k1 c1 k2 c2,
    k1 < 2 -> k2 < 2 -> c1 < cld_n_cons cp -> c2 < cld_n_cons cp ->
    cld_role cp k1 c1 = cld_role cp k2 c2 -> k1 = k2 /\ c1 = c2.
  Proof.
    intros k1 c1 k2 c2 Hk1 Hk2 Hc1 Hc2 Heq.
    unfold cld_role, cld_n_roles_cta in Heq; destruct k1 as [|[|?]]; destruct k2 as [|[|?]]; lia.
  Qed.

  (** Helper: [cld_inv] implies every stage slot has [slot_reads_fenced = true], so
      [fence_reads] never adds to [kn_rf] of any stage slot. *)
  Lemma cld_inv_stage_reads_fenced : forall st p r a tail k0 s0 x,
    cld_inv cp P st p ->
    r < 2 * n -> p r = a :: tail ->
    k0 < 2 -> s0 < R -> In x (cld_stage_slots cp k0 s0) ->
    slot_reads_fenced st (cld_slot cp k0 x) = true.
  Proof.
    intros st p r a tail k0 s0 x (ppc & cpc & wmap & gp & Hbody) Hr Hpr Hk0 Hs0 Hx.
    destruct gp as [|[|[|?]]].
    - destruct (ci_phase0 _ _ _ _ _ _ _ _ Hbody eq_refl) as (_ & _ & _ & Huf & _).
      unfold slot_reads_fenced; rewrite Huf; reflexivity.
    - destruct (ci_phase1 _ _ _ _ _ _ _ _ Hbody eq_refl) as (_ & _ & _ & _ & _ & Hst & _).
      exact (proj1 (Hst k0 s0 x Hk0 Hs0 Hx)).
    - exfalso.
      destruct (ci_phase2 _ _ _ _ _ _ _ _ Hbody eq_refl) as [Hp2 Hc2].
      assert (Hrk : r / n < 2 /\ r mod n < n) by (pose proof (cld_pos cp P Hwf Hpok); unfold n in *; split; [apply Nat.Div0.div_lt_upper_bound; lia | apply Nat.mod_upper_bound; lia]).
      destruct Hrk as [Hrk1 Hrk2].
      assert (Hr_eq : r = cld_role cp (r / n) (r mod n)).
      { unfold cld_role, n; pose proof (Nat.div_mod r (cld_n_roles_cta cp) ltac:(unfold cld_n_roles_cta; lia)); lia. }
      rewrite Hr_eq in Hpr.
      destruct (Nat.ltb_spec (r mod n) (cld_n_cons cp)) as [Hlt | Hge].
      + pose proof (ci_progs_cons _ _ _ _ _ _ _ _ Hbody (r / n) (r mod n) Hrk1 Hlt) as Hcp.
        rewrite Hc2 in Hcp by assumption; cbn [cons_pc_acts] in Hcp; congruence.
      + assert (Heq : r mod n = cld_n_cons cp) by (unfold n, cld_n_roles_cta in *; lia).
        rewrite Heq in Hpr; fold (cld_prod cp (r / n)) in Hpr.
        pose proof (ci_progs_prod _ _ _ _ _ _ _ _ Hbody (r / n) Hrk1) as Hpp.
        rewrite Hp2 in Hpp by assumption; cbn [prod_pc_acts] in Hpp; congruence.
    - pose proof (ci_gphase_bound _ _ _ _ _ _ _ _ Hbody); lia.
  Qed.

  Lemma slot_reads_fenced_existsb_false : forall st r y,
    slot_reads_fenced st y = true ->
    existsb (fun e => (fst e =? r) && (snd e =? y)) (es_unfenced st) = false.
  Proof.
    intros st r y Hrf; unfold slot_reads_fenced in Hrf.
    destruct (existsb (fun e => (fst e =? r) && (snd e =? y)) (es_unfenced st)) eqn:E; [|reflexivity].
    apply existsb_exists in E as ([q s] & Hin & Hb); cbn [fst snd] in Hb; apply andb_prop in Hb as [_ Hs]; apply Nat.eqb_eq in Hs; subst s.
    pose proof (proj1 (forallb_forall _ _) Hrf (q, y) Hin) as Hn; cbn in Hn; rewrite Nat.eqb_refl in Hn; discriminate.
  Qed.

  (** ** 2. Single-role Epilogue Primitives *)

  Lemma cksched_sc_list_lock : forall r l g dr clean st ks p tail,
    cld_inv cp P st p ->
    lock_k_inv cp g dr clean st ks ->
    forallb (is_sc_r r) l = true ->
    p r = l ++ tail ->
    exists tr st' p',
      cksched st ks p tr st' ks p' /\
      cld_inv cp P st' p' /\
      lock_k_inv cp g dr clean st' ks /\
      (forall q, p' q = set_prog p r tail q).
  Proof.
    intros r l g dr clean st ks p tail Hinv Hlk Hsc Hpr.
    destruct (cksched_sc_list cp P Hwf Hpok r l st ks p tail Hinv Hsc Hpr)
      as (tr & st' & p' & Hck & Hinv' & Hp' & Hnr & _ & Hrt & Hsl & Hmb & _ & _ & Hsq & Hown).
    destruct (lk_meta _ _ _ _ _ _ Hlk) as [Hnr0 Hrt0].
    exists tr, st', p'; split_and; try assumption.
    constructor; try (split; congruence);
      try exact (lk_inits _ _ _ _ _ _ Hlk); try exact (lk_all_mbar _ _ _ _ _ _ Hlk);
      try exact (lk_prod_know _ _ _ _ _ _ Hlk); try exact (lk_cons_know _ _ _ _ _ _ Hlk).
    - destruct (lk_ks_ok _ _ _ _ _ _ Hlk) as (K1 & K2 & K3 & K4 & K5 & K6).
      assert (Hcb : forall f, cur_bound st ks f = cur_bound st' ks f)
        by (intros [q|q|m]; cbn; [symmetry; apply Hown | reflexivity | unfold phase_of; rewrite Hmb; reflexivity]).
      repeat split; try exact K5;
        [intro x; eapply know_le_mono with (B1 := cur_bound st ks); [intro f; rewrite <- Hcb; apply Nat.le_refl | apply K1]
        |intro x; eapply know_le_mono with (B1 := cur_bound st ks); [intro f; rewrite <- Hcb; apply Nat.le_refl | apply K2]
        |intro x; eapply know_le_mono with (B1 := cur_bound st ks); [intro f; rewrite <- Hcb; apply Nat.le_refl | apply K3]
        |intro x; eapply know_le_mono with (B1 := cur_bound st ks); [intro f; rewrite <- Hcb; apply Nat.le_refl | apply K4]
        |intros e v Hin; unfold role_env; rewrite Hnr, Hown; exact (K6 e v Hin)].
    - intros e v Hin; rewrite Hown; exact (lk_env_bound _ _ _ _ _ _ Hlk e v Hin).
    - intros k0 s0 Hk0 Hs0; rewrite Hmb; exact (lk_full_ph _ _ _ _ _ _ Hlk k0 s0 Hk0 Hs0).
    - intros k0 s0 Hk0 Hs0; rewrite Hmb; destruct (lk_empty_ph _ _ _ _ _ _ Hlk k0 s0 Hk0 Hs0) as (mb & Emb & M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8);
        exists mb; split_and; try assumption; intros p0 Ep0; destruct (M8 p0 Ep0) as (X1 & X2 & X3 & X4 & X5);
        split_and; try assumption; intros x Hx; unfold knows_readers; rewrite Hsl; [apply X4 | apply X5]; exact Hx.
    - intros k0 s0 x Hk0 Hs0 Hx; cbv zeta; destruct (lk_stage _ _ _ _ _ _ Hlk k0 s0 x Hk0 Hs0 Hx) as [Hrf Hrest];
        rewrite Hsl; split; [exact Hrf|]; destruct (rev_of (cld_R cp) g s0) as [|p0]; [exact Hrest|];
        destruct Hrest as [Hw Hrd]; split; [exact Hw|];
        intros rr re Hin; destruct (Hrd rr re Hin) as (c0 & Hc0 & -> & Hle); exists c0; rewrite Hown; split_and; try assumption; reflexivity.
    - intros k0 c0 Hk0 Hc0; cbv zeta; destruct (lk_queues _ _ _ _ _ _ Hlk k0 c0 Hk0 Hc0) as (Q1 & Q2 & Q3 & Q4);
        destruct (Hsq (cld_role cp k0 c0)) as (S1 & S2 & S3 & S4); rewrite <- S1, <- S2, <- S3, <- S4; split_and; assumption.
    - intros k0 c0 x Hk0 Hc0 Hx; cbv zeta; rewrite Hsl, Hown; exact (lk_priv_owner _ _ _ _ _ _ Hlk k0 c0 x Hk0 Hc0 Hx).
    - intros k0 c0 x Hk0 Hc0 Hx; destruct (lk_bulk_clean _ _ _ _ _ _ Hlk k0 c0 x Hk0 Hc0 Hx) as [Hw Hr];
        split; [unfold knows_writer, role_env in *; rewrite Hnr, Hsl; exact Hw | unfold knows_readers; rewrite Hsl; exact Hr].
    - intros k0 c0 x Hk0 Hc0 Hx Hcl; destruct (lk_carry_clean _ _ _ _ _ _ Hlk k0 c0 x Hk0 Hc0 Hx Hcl) as [Hw Hr];
        split; [unfold knows_writer, role_env in *; rewrite Hnr, Hsl; exact Hw | unfold knows_readers; rewrite Hsl; exact Hr].
  Qed.

  Lemma cksched_cons_bar_one : forall k c g clean st ks p tail,
    k < 2 -> c < cld_n_cons cp ->
    let r := cld_role cp k c in
    cld_inv cp P st p ->
    lock_k_inv cp g true clean st ks ->
    p r = ActBarSync (cld_cons_bar cp k c) [r] 128 :: tail ->
    let clean' := fun k1 c1 x => if (k1 =? k) && (c1 =? c) then true else clean k1 c1 x in
    exists tr st' ks' p',
      cksched st ks p tr st' ks' p' /\
      cld_inv cp P st' p' /\
      lock_k_inv cp g true clean' st' ks' /\
      (forall q0, p' q0 = set_prog p r tail q0) /\
      (forall f, count_of (kn_all ks r) f <= count_of (kn_all ks' r) f) /\
      own_epoch st r <= count_of (kn_all ks' r) (FAcc r) /\
      kn_fence ks r <= count_of (kn_all ks' r) (FFence r) /\
      kn_px ks' = kn_px ks /\ es_slots st' = es_slots st /\ own_epoch st' r = S (own_epoch st r) /\
      (forall q0, q0 <> r -> own_epoch st' q0 = own_epoch st q0).
  Proof.
    intros k c g clean st ks p tail Hk Hc r Hinv Hlk Hpr clean'.
    set (a := ActBarSync (cld_cons_bar cp k c) [r] 128).
    assert (Hrd : cluster_ready st p a (pass_barrier p [r])).
    { eapply CReadyBar; [discriminate | intros q [<- | []]; exists tail; exact Hpr]. }
    destruct (cld_step_preserves cp P Hwf Hpok st p a _ Hinv Hrd) as [Hne Hnext].
    destruct (non_trywait_step_some st a I Hne) as [st1 Hs1].
    specialize (Hnext st1 Hs1).
    set (ks1 := cluster_teach_mc st st1 ks a).
    assert (Hks1 : ks_ok st1 ks1) by (exact (ks_ok_step st a st1 ks Hs1 (lk_ks_ok _ _ _ _ _ _ Hlk))).
    assert (Hsq1 : same_queues st st1) by (eapply step_same_queues; [| exact Hs1]; exact I).
    assert (Hstep : es_n_roles st1 = es_n_roles st /\ es_role_threads st1 = es_role_threads st /\
                    es_mbars st1 = es_mbars st /\ es_slots st1 = es_slots st /\
                    es_roles st1 = es_roles (bar_sync_apply st [r])).
    { unfold epoch_step in Hs1; destruct (act_wf st a); [|discriminate]; unfold a in Hs1; cbn [epoch_step_core] in Hs1;
        destruct (bar_ok _ _ _ _); [|discriminate]; injection Hs1 as <-; unfold bar_sync_apply, log_sync, bar_bind; destruct (es_bars _ _); repeat split; reflexivity. }
    destruct Hstep as (Hnr1_0 & Hrt1_0 & Hmb1 & Hsl1 & Hro1).
    assert (Hnr1 : es_n_roles st1 = 2 * n) by (rewrite Hnr1_0; exact (proj1 (lk_meta _ _ _ _ _ _ Hlk))).
    assert (Hrt1 : es_role_threads st1 = cld_threads) by (rewrite Hrt1_0; exact (proj2 (lk_meta _ _ _ _ _ _ Hlk))).
    assert (Hown_r : own_epoch st1 r = S (own_epoch st r)).
    { unfold own_epoch; rewrite Hro1; unfold bar_sync_apply, log_sync; cbn [fold_left es_roles];
        rewrite !upd_role_same; cbn [rs_vc set_role_vc]; unfold vc_join, vc_inc, vc_empty; rewrite Nat.eqb_refl; lia. }
    assert (Hown_o : forall q0, q0 <> r -> own_epoch st1 q0 = own_epoch st q0).
    { intros q0 Hq0; unfold own_epoch; rewrite Hro1; unfold bar_sync_apply, log_sync; cbn [fold_left es_roles];
        rewrite !upd_role_other by exact Hq0; reflexivity. }
    assert (Hka1 : forall q0, kn_all ks1 q0 = if q0 =? r then know_join (role_gives st ks r) [] else kn_all ks q0).
    { intro q0; unfold ks1, a; cbn [cluster_teach_mc cluster_teach teach set_kn kn_all fold_left nat_in_list existsb]; rewrite orb_false_r; reflexivity. }
    assert (Hkl1 : forall q0, kn_lead ks1 q0 = if q0 =? r then know_join (role_gives st ks r) [] else kn_lead ks q0).
    { intro q0; unfold ks1, a; cbn [cluster_teach_mc cluster_teach teach set_kn kn_lead fold_left nat_in_list existsb]; rewrite orb_false_r; reflexivity. }
    assert (Hle_ka : forall q0 f, count_of (kn_all ks q0) f <= count_of (kn_all ks1 q0) f).
    { intros q0 f; rewrite Hka1; destruct (Nat.eqb_spec q0 r) as [-> | _]; [|lia].
      destruct (lk_ks_ok _ _ _ _ _ _ Hlk) as (_ & _ & _ & _ & Hal & _).
      eapply Nat.le_trans; [apply Hal|]; eapply Nat.le_trans; [|apply count_of_join_ge_l].
      unfold role_gives; eapply Nat.le_trans; [|apply count_of_learn_ge]; apply count_of_learn_ge. }
    assert (Hle_kl : forall q0 f, count_of (kn_lead ks q0) f <= count_of (kn_lead ks1 q0) f).
    { intros q0 f; rewrite Hkl1; destruct (Nat.eqb_spec q0 r) as [-> | _]; [|lia].
      eapply Nat.le_trans; [|apply count_of_join_ge_l].
      unfold role_gives; eapply Nat.le_trans; [|apply count_of_learn_ge]; apply count_of_learn_ge. }
    assert (Hown_in : own_epoch st r <= count_of (kn_all ks1 r) (FAcc r)).
    { rewrite Hka1, Nat.eqb_refl; eapply Nat.le_trans; [|apply count_of_join_ge_l]; unfold role_gives; rewrite count_of_learn_same; lia. }
    assert (Hfn_in : kn_fence ks r <= count_of (kn_all ks1 r) (FFence r)).
    { rewrite Hka1, Nat.eqb_refl; eapply Nat.le_trans; [|apply count_of_join_ge_l]; unfold role_gives;
        eapply Nat.le_trans; [|apply count_of_learn_ge]; rewrite count_of_learn_same; lia. }
    assert (Hp1_eq : forall q0, pass_barrier p [r] q0 = set_prog p r tail q0).
    { intro q0; unfold pass_barrier, set_prog; cbn [nat_in_list existsb]; rewrite orb_false_r;
        destruct (Nat.eqb_spec q0 r) as [-> | _]; [rewrite Hpr; reflexivity | reflexivity]. }
    exists [(a, cluster_act_phase st a)], st1, ks1, (pass_barrier p [r]); split_and; try assumption; try reflexivity.
    - apply cksched_one; [exact Hrd | exact Hs1 | reflexivity].
    - constructor; try exact Hks1; try (split; assumption).
      + intros e v Hin; rewrite Hown_o by (unfold r, cld_role, env_r, n, cld_n_roles_cta; destruct k as [|[|?]]; lia); exact (lk_env_bound _ _ _ _ _ _ Hlk e v Hin).
      + exact (lk_inits _ _ _ _ _ _ Hlk).
      + intros q0 Hq0; destruct (lk_all_mbar _ _ _ _ _ _ Hlk q0 Hq0) as [Ha Hl]; split;
          [eapply all_mbars_known_mono; [intros k0 s0 _ _; split; reflexivity | intros f; apply Hle_ka | exact Ha]
          |eapply all_mbars_known_mono; [intros k0 s0 _ _; split; reflexivity | intros f; apply Hle_kl | exact Hl]].
      + intros k0 s0 Hk0 Hs0; rewrite Hmb1; exact (lk_full_ph _ _ _ _ _ _ Hlk k0 s0 Hk0 Hs0).
      + intros k0 s0 Hk0 Hs0; rewrite Hmb1; destruct (lk_empty_ph _ _ _ _ _ _ Hlk k0 s0 Hk0 Hs0) as (mb & Emb & M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8);
          exists mb; split_and; try assumption; intros p' Ep'; destruct (M8 p' Ep') as (X1 & X2 & X3 & X4 & X5);
          split_and; try assumption; intros x Hx; unfold knows_readers; rewrite Hsl1; [apply X4 | apply X5]; exact Hx.
      + intros k0 s0 Hk0 Hs0; pose proof (lk_prod_know _ _ _ _ _ _ Hlk k0 s0 Hk0 Hs0); pose proof (Hle_kl (cld_prod cp k0) (FPhase (cld_mempty cp k0 s0))); lia.
      + intros k0 c0 s0 Hk0 Hc0 Hs0; destruct (lk_cons_know _ _ _ _ _ _ Hlk k0 c0 s0 Hk0 Hc0 Hs0) as [C1 C2]; split;
          [eapply Nat.le_trans; [exact C1 | apply Hle_ka]
          |intros p' Hp'; destruct (C2 p' Hp') as [D1 D2]; split; (eapply Nat.le_trans; [|apply Hle_ka]); assumption].
      + intros k0 s0 x Hk0 Hs0 Hx; cbv zeta; destruct (lk_stage _ _ _ _ _ _ Hlk k0 s0 x Hk0 Hs0 Hx) as [Hrf Hrest];
          rewrite Hsl1; split; [exact Hrf|]; destruct (rev_of (cld_R cp) g s0) as [|p0]; [exact Hrest|];
          destruct Hrest as [Hw Hrd0]; split; [exact Hw|];
          intros rr re Hin; destruct (Hrd0 rr re Hin) as (c0 & Hc0 & -> & Hle); exists c0; split_and; try assumption; try reflexivity;
          destruct (Nat.eqb_spec (cld_role cp k0 c0) r) as [Heq | Hne0]; [rewrite Heq in *; rewrite Hown_r; lia | rewrite Hown_o by exact Hne0; lia].
      + intros k0 c0 Hk0 Hc0; cbv zeta; destruct (lk_queues _ _ _ _ _ _ Hlk k0 c0 Hk0 Hc0) as (Q1 & Q2 & Q3 & Q4);
          destruct (Hsq1 (cld_role cp k0 c0)) as (S1 & S2 & S3 & S4); rewrite <- S1, <- S2, <- S3, <- S4; split_and; assumption.
      + intros k0 c0 x Hk0 Hc0 Hx; cbv zeta; destruct (lk_priv_owner _ _ _ _ _ _ Hlk k0 c0 x Hk0 Hc0 Hx) as [Pw Pr];
          rewrite Hsl1; split;
          [destruct (sl_writer (es_slots st (cld_slot cp k0 x))) as [[q0 e0]|]; [destruct Pw as [-> Hle]; split; [reflexivity|]; destruct (Nat.eqb_spec (cld_role cp k0 c0) r) as [Heq | Hne0]; [rewrite Heq in *; rewrite Hown_r; lia | rewrite Hown_o by exact Hne0; lia] | exact I]
          |intros q0 e0 Hin; destruct (Pr q0 e0 Hin) as [-> Hle]; split; [reflexivity|]; destruct (Nat.eqb_spec (cld_role cp k0 c0) r) as [Heq | Hne0]; [rewrite Heq in *; rewrite Hown_r; lia | rewrite Hown_o by exact Hne0; lia]].
      + intros k0 c0 x Hk0 Hc0 Hx; destruct (lk_bulk_clean _ _ _ _ _ _ Hlk k0 c0 x Hk0 Hc0 Hx) as [Hw Hr];
          destruct (lk_priv_owner _ _ _ _ _ _ Hlk k0 c0 x Hk0 Hc0 (or_introl Hx)) as [Pw _]; split;
          [unfold knows_writer, role_env in *; rewrite Hnr1, Hsl1; rewrite (proj1 (lk_meta _ _ _ _ _ _ Hlk)) in Hw;
           destruct (sl_writer (es_slots st (cld_slot cp k0 x))) as [[q0 e0]|]; [|reflexivity];
           destruct Pw as [-> _]; fold n in Hw |- *; rewrite (proj2 (Nat.eqb_neq (cld_role cp k0 c0) (2 * n)) ltac:(unfold cld_role, n, cld_n_roles_cta; destruct k0 as [|[|?]]; lia)) in Hw |- *;
           eapply knows_mono; [apply Hle_ka | exact Hw]
          |unfold knows_readers; rewrite Hsl1; eapply (knows_readers_mono st); [apply Hle_ka | exact Hr]].
      + intros k0 c0 x Hk0 Hc0 Hx Hcl; unfold clean' in Hcl.
        destruct (andb (k0 =? k) (c0 =? c)) eqn:Ekc.
        * apply andb_prop in Ekc as [Ek Ec]; apply Nat.eqb_eq in Ek, Ec; subst k0 c0.
          destruct (lk_priv_owner _ _ _ _ _ _ Hlk k c x Hk Hc (or_intror Hx)) as [Pw Pr]; split.
          -- unfold knows_writer, role_env; rewrite Hnr1, Hsl1; destruct (sl_writer (es_slots st (cld_slot cp k x))) as [[q0 e0]|]; [|reflexivity].
             destruct Pw as [-> Hle]; fold r in Hle |- *; rewrite (proj2 (Nat.eqb_neq r (2 * n)) ltac:(unfold r, cld_role, n, cld_n_roles_cta; destruct k as [|[|?]]; lia)).
             unfold knows; apply Nat.leb_le; lia.
          -- unfold knows_readers; rewrite Hsl1; apply forallb_forall; intros [q0 e0] Hin; cbn [fst snd].
             destruct (Pr q0 e0 Hin) as [-> Hle]; fold r in Hle |- *; unfold knows; apply Nat.leb_le; lia.
        * destruct (lk_carry_clean _ _ _ _ _ _ Hlk k0 c0 x Hk0 Hc0 Hx Hcl) as [Hw Hr];
            destruct (lk_priv_owner _ _ _ _ _ _ Hlk k0 c0 x Hk0 Hc0 (or_intror Hx)) as [Pw _]; split;
            [unfold knows_writer, role_env in *; rewrite Hnr1, Hsl1; rewrite (proj1 (lk_meta _ _ _ _ _ _ Hlk)) in Hw;
             destruct (sl_writer (es_slots st (cld_slot cp k0 x))) as [[q0 e0]|]; [|reflexivity];
             destruct Pw as [-> _]; fold n in Hw |- *; rewrite (proj2 (Nat.eqb_neq (cld_role cp k0 c0) (2 * n)) ltac:(unfold cld_role, n, cld_n_roles_cta; destruct k0 as [|[|?]]; lia)) in Hw |- *;
             eapply knows_mono; [apply Hle_ka | exact Hw]
            |unfold knows_readers; rewrite Hsl1; eapply (knows_readers_mono st); [apply Hle_ka | exact Hr]].
    - intro f; apply Hle_ka.
  Qed.

  Lemma cksched_carry_write_one : forall k c g s clean st ks p tail,
    k < 2 -> c < cld_n_cons cp -> In s (cld_carry_slots cp c) ->
    clean k c s = true ->
    let r := cld_role cp k c in
    cld_inv cp P st p ->
    lock_k_inv cp g true clean st ks ->
    p r = ActGenericWrite r (cld_slot cp k s) :: tail ->
    let clean' := fun k1 c1 x => if (k1 =? k) && (c1 =? c) && (x =? s) then false else clean k1 c1 x in
    exists tr st' p',
      cksched st ks p tr st' ks p' /\
      cld_inv cp P st' p' /\
      lock_k_inv cp g true clean' st' ks /\
      (forall q0, p' q0 = set_prog p r tail q0).
  Proof.
    intros k c g s clean st ks p tail Hk Hc Hs Hcl r Hinv Hlk Hpr clean'.
    set (a := ActGenericWrite r (cld_slot cp k s)).
    assert (Hrd : cluster_ready st p a (set_prog p r tail)) by (eapply CReadyRole; [exact Hpr | reflexivity]).
    destruct (cld_step_preserves cp P Hwf Hpok st p a _ Hinv Hrd) as [Hne Hnext].
    destruct (non_trywait_step_some st a I Hne) as [st1 Hs1].
    specialize (Hnext st1 Hs1).
    destruct (lk_carry_clean _ _ _ _ _ _ Hlk k c s Hk Hc Hs Hcl) as [Hkw Hkr].
    assert (Hnm : cluster_needs_met st ks a = true) by (unfold cluster_needs_met, needs_met, a; fold r in Hkw, Hkr; rewrite Hkw, Hkr; reflexivity).
    assert (Hks1 : ks_ok st1 ks) by (exact (ks_ok_step st a st1 ks Hs1 (lk_ks_ok _ _ _ _ _ _ Hlk))).
    assert (Hsq1 : same_queues st st1) by (eapply step_same_queues; [| exact Hs1]; exact I).
    assert (Hstep : st1 = upd_slot (upd_role st r (set_role_vc (es_roles st r) (vc_inc r (rs_vc (es_roles st r)))))
                            (cld_slot cp k s) (mk_slot_record (Some (r, S (own_epoch st r))) [] VisGeneric OwnerNone)).
    { unfold epoch_step in Hs1; destruct (act_wf st a); [|discriminate]; unfold a in Hs1; cbn [epoch_step_core] in Hs1.
      destruct (slot_writable_by _ _); [|discriminate]; injection Hs1 as <-;
        replace (vc_inc r (rs_vc (es_roles st r)) r) with (S (own_epoch st r)) by (unfold vc_inc, own_epoch; rewrite Nat.eqb_refl; reflexivity); reflexivity. }
    assert (Hs_lt : s < cld_S cp) by (destruct (cld_Hcarry_ok cp Hwf c Hc) as (_ & Hf & _); exact (proj1 (Forall_forall _ _) Hf s Hs)).
    assert (Hnr1 : es_n_roles st1 = 2 * n) by (rewrite Hstep; exact (proj1 (lk_meta _ _ _ _ _ _ Hlk))).
    assert (Hrt1 : es_role_threads st1 = cld_threads) by (rewrite Hstep; exact (proj2 (lk_meta _ _ _ _ _ _ Hlk))).
    assert (Hmb1 : es_mbars st1 = es_mbars st) by (rewrite Hstep; reflexivity).
    assert (Hsl_o : forall y, y <> cld_slot cp k s -> es_slots st1 y = es_slots st y)
      by (intros y Hy; rewrite Hstep; unfold upd_slot; cbn [es_slots]; rewrite (proj2 (Nat.eqb_neq _ _) Hy); reflexivity).
    assert (Hsl_s : es_slots st1 (cld_slot cp k s) = mk_slot_record (Some (r, S (own_epoch st r))) [] VisGeneric OwnerNone)
      by (rewrite Hstep; unfold upd_slot; cbn [es_slots]; rewrite Nat.eqb_refl; reflexivity).
    assert (Hown_r : own_epoch st1 r = S (own_epoch st r))
      by (rewrite Hstep; unfold own_epoch, upd_slot, upd_role, set_role_vc, vc_inc; cbn [es_roles]; rewrite Nat.eqb_refl; cbn [rs_vc]; rewrite Nat.eqb_refl; reflexivity).
    assert (Hown_o : forall q0, q0 <> r -> own_epoch st1 q0 = own_epoch st q0)
      by (intros q0 Hq0; rewrite Hstep; unfold own_epoch, upd_slot, upd_role; cbn [es_roles]; rewrite (proj2 (Nat.eqb_neq _ _) Hq0); reflexivity).
    assert (Hne_stg : forall k0 s0 x, k0 < 2 -> s0 < R -> In x (cld_stage_slots cp k0 s0) -> cld_slot cp k0 x <> cld_slot cp k s).
    { intros k0 s0 x Hk0 Hs0 Hx Heq; destruct (cld_slot_inj_k k0 x k s Hk0 Hk (cld_stage_slot_lt cp Hwf k0 s0 x Hk0 Hs0 Hx) Hs_lt Heq) as [<- <-];
        destruct (cld_Hcarry_ok cp Hwf c Hc) as (_ & _ & Hd); exact (proj1 (Hd x Hs) k0 s0 Hk0 Hs0 Hx). }
    assert (Hne_bulk : forall k0 c0 x, k0 < 2 -> c0 < cld_n_cons cp -> In x (cld_bulk_slots cp c0) -> cld_slot cp k0 x <> cld_slot cp k s).
    { intros k0 c0 x Hk0 Hc0 Hx Heq; destruct (cld_Hbulk_ok cp Hwf c0 Hc0) as (_ & Hf & Hd).
      destruct (cld_slot_inj_k k0 x k s Hk0 Hk (proj1 (Forall_forall _ _) Hf x Hx) Hs_lt Heq) as [<- <-].
      exact (proj2 (proj2 (Hd x Hx)) c Hc Hs). }
    exists [(a, cluster_act_phase st a)], st1, (set_prog p r tail); split_and; try assumption; try reflexivity.
    - exact (cksched_one st ks p a st1 (set_prog p r tail) Hrd Hs1 Hnm).
    - constructor; try exact Hks1; try (split; assumption);
        try exact (lk_inits _ _ _ _ _ _ Hlk); try exact (lk_all_mbar _ _ _ _ _ _ Hlk);
        try exact (lk_prod_know _ _ _ _ _ _ Hlk); try exact (lk_cons_know _ _ _ _ _ _ Hlk).
      + intros e v Hin; rewrite Hown_o by (unfold r, cld_role, env_r, n, cld_n_roles_cta; destruct k as [|[|?]]; lia); exact (lk_env_bound _ _ _ _ _ _ Hlk e v Hin).
      + intros k0 s0 Hk0 Hs0; rewrite Hmb1; exact (lk_full_ph _ _ _ _ _ _ Hlk k0 s0 Hk0 Hs0).
      + intros k0 s0 Hk0 Hs0; rewrite Hmb1; destruct (lk_empty_ph _ _ _ _ _ _ Hlk k0 s0 Hk0 Hs0) as (mb & Emb & M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8);
          exists mb; split_and; try assumption; intros p' Ep'; destruct (M8 p' Ep') as (X1 & X2 & X3 & X4 & X5);
          split_and; try assumption; intros x Hx; unfold knows_readers; rewrite Hsl_o by (apply Hne_stg with (s0 := s0); [lia | exact Hs0 | exact Hx]); [apply X4 | apply X5]; exact Hx.
      + intros k0 s0 x Hk0 Hs0 Hx; cbv zeta; destruct (lk_stage _ _ _ _ _ _ Hlk k0 s0 x Hk0 Hs0 Hx) as [Hrf Hrest];
          rewrite Hsl_o by (exact (Hne_stg k0 s0 x Hk0 Hs0 Hx)); split; [exact Hrf|]; destruct (rev_of (cld_R cp) g s0) as [|p0]; [exact Hrest|];
          destruct Hrest as [Hw Hrd0]; split; [exact Hw|];
          intros rr re Hin; destruct (Hrd0 rr re Hin) as (c0 & Hc0 & -> & Hle); exists c0; split_and; try assumption; try reflexivity;
          destruct (Nat.eqb_spec (cld_role cp k0 c0) r) as [Heq | Hne0]; [rewrite Heq in *; rewrite Hown_r; lia | rewrite Hown_o by exact Hne0; lia].
      + intros k0 c0 Hk0 Hc0; cbv zeta; destruct (lk_queues _ _ _ _ _ _ Hlk k0 c0 Hk0 Hc0) as (Q1 & Q2 & Q3 & Q4);
          destruct (Hsq1 (cld_role cp k0 c0)) as (S1 & S2 & S3 & S4); rewrite <- S1, <- S2, <- S3, <- S4; split_and; assumption.
      + intros k0 c0 x Hk0 Hc0 Hx; cbv zeta.
        destruct (Nat.eqb_spec (cld_slot cp k0 x) (cld_slot cp k s)) as [Heq | Hne0].
        * assert (Hx_lt : x < cld_S cp).
          { destruct Hx as [Hb | Hc']; [destruct (cld_Hbulk_ok cp Hwf c0 Hc0) as (_ & Hf & _); exact (proj1 (Forall_forall _ _) Hf x Hb)
                                       |destruct (cld_Hcarry_ok cp Hwf c0 Hc0) as (_ & Hf & _); exact (proj1 (Forall_forall _ _) Hf x Hc')]. }
          destruct (cld_slot_inj_k k0 x k s Hk0 Hk Hx_lt Hs_lt Heq) as [<- <-].
          assert (Hc_eq : c0 = c).
          { destruct Hx as [Hb | Hc']; [exfalso; exact (Hne_bulk k0 c0 x Hk0 Hc0 Hb eq_refl)|].
            destruct (Nat.eqb_spec c0 c) as [-> | Hnec]; [reflexivity|]; exfalso;
              destruct (cld_Hcarry_ok cp Hwf c Hc) as (_ & _ & Hd); exact (proj2 (Hd x Hs) c0 Hc0 Hnec Hc'). }
          subst c0; rewrite Hsl_s; cbn [sl_writer sl_readers]; split; [fold r; split; [reflexivity | lia] | intros ? ? []].
        * rewrite Hsl_o by exact Hne0; destruct (lk_priv_owner _ _ _ _ _ _ Hlk k0 c0 x Hk0 Hc0 Hx) as [Pw Pr]; split;
          [destruct (sl_writer (es_slots st (cld_slot cp k0 x))) as [[q0 e0]|]; [destruct Pw as [-> Hle]; split; [reflexivity|]; destruct (Nat.eqb_spec (cld_role cp k0 c0) r) as [Heq | Hne1]; [rewrite Heq in *; rewrite Hown_r; lia | rewrite Hown_o by exact Hne1; lia] | exact I]
          |intros q0 e0 Hin; destruct (Pr q0 e0 Hin) as [-> Hle]; split; [reflexivity|]; destruct (Nat.eqb_spec (cld_role cp k0 c0) r) as [Heq | Hne1]; [rewrite Heq in *; rewrite Hown_r; lia | rewrite Hown_o by exact Hne1; lia]].
      + intros k0 c0 x Hk0 Hc0 Hx; destruct (lk_bulk_clean _ _ _ _ _ _ Hlk k0 c0 x Hk0 Hc0 Hx) as [Hw Hr];
          split; [unfold knows_writer, role_env in *; rewrite Hnr1, Hsl_o by (exact (Hne_bulk k0 c0 x Hk0 Hc0 Hx)); rewrite (proj1 (lk_meta _ _ _ _ _ _ Hlk)) in Hw; exact Hw
                 |unfold knows_readers; rewrite Hsl_o by (exact (Hne_bulk k0 c0 x Hk0 Hc0 Hx)); exact Hr].
      + intros k0 c0 x Hk0 Hc0 Hx Hcl0; unfold clean' in Hcl0.
        assert (Hne0 : cld_slot cp k0 x <> cld_slot cp k s).
        { intro Heq; destruct (cld_Hcarry_ok cp Hwf c0 Hc0) as (_ & Hf & _);
            destruct (cld_slot_inj_k k0 x k s Hk0 Hk (proj1 (Forall_forall _ _) Hf x Hx) Hs_lt Heq) as [<- <-].
          assert (Hc_eq : c0 = c).
          { destruct (Nat.eqb_spec c0 c) as [-> | Hnec]; [reflexivity|]; exfalso;
              destruct (cld_Hcarry_ok cp Hwf c Hc) as (_ & _ & Hd); exact (proj2 (Hd x Hs) c0 Hc0 Hnec Hx). }
          subst c0; rewrite !Nat.eqb_refl in Hcl0; discriminate. }
        assert (Hcl_old : clean k0 c0 x = true).
        { destruct ((k0 =? k) && (c0 =? c) && (x =? s)); [discriminate | exact Hcl0]. }
        destruct (lk_carry_clean _ _ _ _ _ _ Hlk k0 c0 x Hk0 Hc0 Hx Hcl_old) as [Hw Hr]; split;
          [unfold knows_writer, role_env in *; rewrite Hnr1, Hsl_o by exact Hne0; rewrite (proj1 (lk_meta _ _ _ _ _ _ Hlk)) in Hw; exact Hw
          |unfold knows_readers; rewrite Hsl_o by exact Hne0; exact Hr].
  Qed.

  Lemma cksched_carry_read_one : forall k c g s clean st ks p tail,
    k < 2 -> c < cld_n_cons cp -> In s (cld_carry_slots cp c) ->
    clean k c s = true ->
    let r := cld_role cp k c in
    cld_inv cp P st p ->
    lock_k_inv cp g true clean st ks ->
    p r = ActGenericRead r (cld_slot cp k s) :: tail ->
    let clean' := fun k1 c1 x => if (k1 =? k) && (c1 =? c) && (x =? s) then false else clean k1 c1 x in
    exists tr st' p',
      cksched st ks p tr st' ks p' /\
      cld_inv cp P st' p' /\
      lock_k_inv cp g true clean' st' ks /\
      (forall q0, p' q0 = set_prog p r tail q0).
  Proof.
    intros k c g s clean st ks p tail Hk Hc Hs Hcl r Hinv Hlk Hpr clean'.
    set (a := ActGenericRead r (cld_slot cp k s)).
    assert (Hrd : cluster_ready st p a (set_prog p r tail)) by (eapply CReadyRole; [exact Hpr | reflexivity]).
    destruct (cld_step_preserves cp P Hwf Hpok st p a _ Hinv Hrd) as [Hne Hnext].
    destruct (non_trywait_step_some st a I Hne) as [st1 Hs1].
    specialize (Hnext st1 Hs1).
    destruct (lk_carry_clean _ _ _ _ _ _ Hlk k c s Hk Hc Hs Hcl) as [Hkw Hkr].
    assert (Hnm : cluster_needs_met st ks a = true) by (unfold cluster_needs_met, needs_met, a; fold r in Hkw; exact Hkw).
    assert (Hks1 : ks_ok st1 ks) by (exact (ks_ok_step st a st1 ks Hs1 (lk_ks_ok _ _ _ _ _ _ Hlk))).
    assert (Hsq1 : same_queues st st1) by (eapply step_same_queues; [| exact Hs1]; exact I).
    assert (Hstep : st1 = upd_slot (upd_role (set_unfenced st (unfenced_add r (cld_slot cp k s) (es_unfenced st))) r
                                     (set_role_vc (es_roles st r) (vc_inc r (rs_vc (es_roles st r)))))
                            (cld_slot cp k s)
                            (mk_slot_record (sl_writer (es_slots st (cld_slot cp k s)))
                               (epoch_pair_add r (S (own_epoch st r)) (sl_readers (es_slots st (cld_slot cp k s))))
                               (sl_proxy (es_slots st (cld_slot cp k s))) (sl_owner (es_slots st (cld_slot cp k s))))).
    { unfold epoch_step in Hs1; destruct (act_wf st a); [|discriminate]; unfold a in Hs1; cbn [epoch_step_core] in Hs1.
      destruct (proxy_generic_ok _ && _ && _); [|discriminate]; injection Hs1 as <-;
        replace (vc_inc r (rs_vc (es_roles st r)) r) with (S (own_epoch st r)) by (unfold vc_inc, own_epoch; rewrite Nat.eqb_refl; reflexivity); reflexivity. }
    assert (Hs_lt : s < cld_S cp) by (destruct (cld_Hcarry_ok cp Hwf c Hc) as (_ & Hf & _); exact (proj1 (Forall_forall _ _) Hf s Hs)).
    assert (Hnr1 : es_n_roles st1 = 2 * n) by (rewrite Hstep; exact (proj1 (lk_meta _ _ _ _ _ _ Hlk))).
    assert (Hrt1 : es_role_threads st1 = cld_threads) by (rewrite Hstep; exact (proj2 (lk_meta _ _ _ _ _ _ Hlk))).
    assert (Hmb1 : es_mbars st1 = es_mbars st) by (rewrite Hstep; reflexivity).
    assert (Hsl_o : forall y, y <> cld_slot cp k s -> es_slots st1 y = es_slots st y)
      by (intros y Hy; rewrite Hstep; unfold upd_slot; cbn [es_slots]; rewrite (proj2 (Nat.eqb_neq _ _) Hy); reflexivity).
    assert (Hsl_s : es_slots st1 (cld_slot cp k s) =
      mk_slot_record (sl_writer (es_slots st (cld_slot cp k s)))
        (epoch_pair_add r (S (own_epoch st r)) (sl_readers (es_slots st (cld_slot cp k s))))
        (sl_proxy (es_slots st (cld_slot cp k s))) (sl_owner (es_slots st (cld_slot cp k s))))
      by (rewrite Hstep; unfold upd_slot; cbn [es_slots]; rewrite Nat.eqb_refl; reflexivity).
    assert (Hown_r : own_epoch st1 r = S (own_epoch st r))
      by (rewrite Hstep; unfold own_epoch, upd_slot, upd_role, set_role_vc, vc_inc; cbn [es_roles]; rewrite Nat.eqb_refl; cbn [rs_vc]; rewrite Nat.eqb_refl; reflexivity).
    assert (Hown_o : forall q0, q0 <> r -> own_epoch st1 q0 = own_epoch st q0)
      by (intros q0 Hq0; rewrite Hstep; unfold own_epoch, upd_slot, upd_role; cbn [es_roles]; rewrite (proj2 (Nat.eqb_neq _ _) Hq0); reflexivity).
    assert (Hne_stg : forall k0 s0 x, k0 < 2 -> s0 < R -> In x (cld_stage_slots cp k0 s0) -> cld_slot cp k0 x <> cld_slot cp k s).
    { intros k0 s0 x Hk0 Hs0 Hx Heq; destruct (cld_slot_inj_k k0 x k s Hk0 Hk (cld_stage_slot_lt cp Hwf k0 s0 x Hk0 Hs0 Hx) Hs_lt Heq) as [<- <-];
        destruct (cld_Hcarry_ok cp Hwf c Hc) as (_ & _ & Hd); exact (proj1 (Hd x Hs) k0 s0 Hk0 Hs0 Hx). }
    assert (Hne_bulk : forall k0 c0 x, k0 < 2 -> c0 < cld_n_cons cp -> In x (cld_bulk_slots cp c0) -> cld_slot cp k0 x <> cld_slot cp k s).
    { intros k0 c0 x Hk0 Hc0 Hx Heq; destruct (cld_Hbulk_ok cp Hwf c0 Hc0) as (_ & Hf & Hd).
      destruct (cld_slot_inj_k k0 x k s Hk0 Hk (proj1 (Forall_forall _ _) Hf x Hx) Hs_lt Heq) as [<- <-].
      exact (proj2 (proj2 (Hd x Hx)) c Hc Hs). }
    exists [(a, cluster_act_phase st a)], st1, (set_prog p r tail); split_and; try assumption; try reflexivity.
    - exact (cksched_one st ks p a st1 (set_prog p r tail) Hrd Hs1 Hnm).
    - constructor; try exact Hks1; try (split; assumption);
        try exact (lk_inits _ _ _ _ _ _ Hlk); try exact (lk_all_mbar _ _ _ _ _ _ Hlk);
        try exact (lk_prod_know _ _ _ _ _ _ Hlk); try exact (lk_cons_know _ _ _ _ _ _ Hlk).
      + intros e v Hin; rewrite Hown_o by (unfold r, cld_role, env_r, n, cld_n_roles_cta; destruct k as [|[|?]]; lia); exact (lk_env_bound _ _ _ _ _ _ Hlk e v Hin).
      + intros k0 s0 Hk0 Hs0; rewrite Hmb1; exact (lk_full_ph _ _ _ _ _ _ Hlk k0 s0 Hk0 Hs0).
      + intros k0 s0 Hk0 Hs0; rewrite Hmb1; destruct (lk_empty_ph _ _ _ _ _ _ Hlk k0 s0 Hk0 Hs0) as (mb & Emb & M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8);
          exists mb; split_and; try assumption; intros p' Ep'; destruct (M8 p' Ep') as (X1 & X2 & X3 & X4 & X5);
          split_and; try assumption; intros x Hx; unfold knows_readers; rewrite Hsl_o by (apply Hne_stg with (s0 := s0); [lia | exact Hs0 | exact Hx]); [apply X4 | apply X5]; exact Hx.
      + intros k0 s0 x Hk0 Hs0 Hx; cbv zeta; destruct (lk_stage _ _ _ _ _ _ Hlk k0 s0 x Hk0 Hs0 Hx) as [Hrf Hrest];
          rewrite Hsl_o by (exact (Hne_stg k0 s0 x Hk0 Hs0 Hx)); split; [exact Hrf|]; destruct (rev_of (cld_R cp) g s0) as [|p0]; [exact Hrest|];
          destruct Hrest as [Hw Hrd0]; split; [exact Hw|];
          intros rr re Hin; destruct (Hrd0 rr re Hin) as (c0 & Hc0 & -> & Hle); exists c0; split_and; try assumption; try reflexivity;
          destruct (Nat.eqb_spec (cld_role cp k0 c0) r) as [Heq | Hne0]; [rewrite Heq in *; rewrite Hown_r; lia | rewrite Hown_o by exact Hne0; lia].
      + intros k0 c0 Hk0 Hc0; cbv zeta; destruct (lk_queues _ _ _ _ _ _ Hlk k0 c0 Hk0 Hc0) as (Q1 & Q2 & Q3 & Q4);
          destruct (Hsq1 (cld_role cp k0 c0)) as (S1 & S2 & S3 & S4); rewrite <- S1, <- S2, <- S3, <- S4; split_and; assumption.
      + intros k0 c0 x Hk0 Hc0 Hx; cbv zeta.
        destruct (Nat.eqb_spec (cld_slot cp k0 x) (cld_slot cp k s)) as [Heq | Hne0].
        * assert (Hx_lt : x < cld_S cp).
          { destruct Hx as [Hb | Hc']; [destruct (cld_Hbulk_ok cp Hwf c0 Hc0) as (_ & Hf & _); exact (proj1 (Forall_forall _ _) Hf x Hb)
                                       |destruct (cld_Hcarry_ok cp Hwf c0 Hc0) as (_ & Hf & _); exact (proj1 (Forall_forall _ _) Hf x Hc')]. }
          destruct (cld_slot_inj_k k0 x k s Hk0 Hk Hx_lt Hs_lt Heq) as [<- <-].
          assert (Hc_eq : c0 = c).
          { destruct Hx as [Hb | Hc']; [exfalso; exact (Hne_bulk k0 c0 x Hk0 Hc0 Hb eq_refl)|].
            destruct (Nat.eqb_spec c0 c) as [-> | Hnec]; [reflexivity|]; exfalso;
              destruct (cld_Hcarry_ok cp Hwf c Hc) as (_ & _ & Hd); exact (proj2 (Hd x Hs) c0 Hc0 Hnec Hc'). }
          subst c0; destruct (lk_priv_owner _ _ _ _ _ _ Hlk k0 c x Hk0 Hc (or_intror Hs)) as [Pw Pr];
            rewrite Hsl_s; cbn [sl_writer sl_readers]; fold r in Pw, Pr |- *; split.
          -- destruct (sl_writer (es_slots st (cld_slot cp k0 x))) as [[q0 e0]|]; [destruct Pw as [-> Hle]; split; [reflexivity | lia] | exact I].
          -- intros q0 e0 Hin; apply epoch_pair_add_in in Hin as [[-> ->] | Hin0];
               [split; [reflexivity | lia] | destruct (Pr q0 e0 Hin0) as [-> Hle]; split; [reflexivity | lia]].
        * rewrite Hsl_o by exact Hne0; destruct (lk_priv_owner _ _ _ _ _ _ Hlk k0 c0 x Hk0 Hc0 Hx) as [Pw Pr]; split;
          [destruct (sl_writer (es_slots st (cld_slot cp k0 x))) as [[q0 e0]|]; [destruct Pw as [-> Hle]; split; [reflexivity|]; destruct (Nat.eqb_spec (cld_role cp k0 c0) r) as [Heq | Hne1]; [rewrite Heq in *; rewrite Hown_r; lia | rewrite Hown_o by exact Hne1; lia] | exact I]
          |intros q0 e0 Hin; destruct (Pr q0 e0 Hin) as [-> Hle]; split; [reflexivity|]; destruct (Nat.eqb_spec (cld_role cp k0 c0) r) as [Heq | Hne1]; [rewrite Heq in *; rewrite Hown_r; lia | rewrite Hown_o by exact Hne1; lia]].
      + intros k0 c0 x Hk0 Hc0 Hx; destruct (lk_bulk_clean _ _ _ _ _ _ Hlk k0 c0 x Hk0 Hc0 Hx) as [Hw Hr];
          split; [unfold knows_writer, role_env in *; rewrite Hnr1, Hsl_o by (exact (Hne_bulk k0 c0 x Hk0 Hc0 Hx)); rewrite (proj1 (lk_meta _ _ _ _ _ _ Hlk)) in Hw; exact Hw
                 |unfold knows_readers; rewrite Hsl_o by (exact (Hne_bulk k0 c0 x Hk0 Hc0 Hx)); exact Hr].
      + intros k0 c0 x Hk0 Hc0 Hx Hcl0; unfold clean' in Hcl0.
        assert (Hne0 : cld_slot cp k0 x <> cld_slot cp k s).
        { intro Heq; destruct (cld_Hcarry_ok cp Hwf c0 Hc0) as (_ & Hf & _);
            destruct (cld_slot_inj_k k0 x k s Hk0 Hk (proj1 (Forall_forall _ _) Hf x Hx) Hs_lt Heq) as [<- <-].
          assert (Hc_eq : c0 = c).
          { destruct (Nat.eqb_spec c0 c) as [-> | Hnec]; [reflexivity|]; exfalso;
              destruct (cld_Hcarry_ok cp Hwf c Hc) as (_ & _ & Hd); exact (proj2 (Hd x Hs) c0 Hc0 Hnec Hx). }
          subst c0; rewrite !Nat.eqb_refl in Hcl0; discriminate. }
        assert (Hcl_old : clean k0 c0 x = true).
        { destruct ((k0 =? k) && (c0 =? c) && (x =? s)); [discriminate | exact Hcl0]. }
        destruct (lk_carry_clean _ _ _ _ _ _ Hlk k0 c0 x Hk0 Hc0 Hx Hcl_old) as [Hw Hr]; split;
          [unfold knows_writer, role_env in *; rewrite Hnr1, Hsl_o by exact Hne0; rewrite (proj1 (lk_meta _ _ _ _ _ _ Hlk)) in Hw; exact Hw
          |unfold knows_readers; rewrite Hsl_o by exact Hne0; exact Hr].
  Qed.

  (** Epilogue bulk store: generic writes -> proxy fence -> cons bar -> bulk issue/commit/wait -> cons bar -> post_sc. *)
  Lemma cksched_epi_bulk : forall k c g writes post_sc clean st ks p tail,
    k < 2 -> c < cld_n_cons cp ->
    let r := cld_role cp k c in
    writes <> [] ->
    NoDup (map snd writes) ->
    Forall (fun wp => forallb (is_sc_r r) (fst wp) = true /\ In (snd wp) (cld_bulk_slots cp c)) writes ->
    forallb (is_sc_r r) post_sc = true ->
    cld_inv cp P st p ->
    lock_k_inv cp g true clean st ks ->
    p r = cld_epi_item_acts cp k c (CldEpiBulk writes post_sc) ++ tail ->
    let clean' := fun k1 c1 x => if (k1 =? k) && (c1 =? c) then true else clean k1 c1 x in
    exists tr st' ks' p',
      cksched st ks p tr st' ks' p' /\
      cld_inv cp P st' p' /\
      lock_k_inv cp g true clean' st' ks' /\
      (forall q0, p' q0 = set_prog p r tail q0).
  Proof.
    intros k c g writes post_sc clean st ks p tail Hk Hc r Hwne Hndw Hfw Hpost Hinv Hlk Hpr clean'.
    unfold cld_epi_item_acts in Hpr; fold r in Hpr; rewrite <- !app_assoc in Hpr.
    set (tail_after_w :=
      [ActFenceProxyAsync r false;
       ActBarSync (cld_cons_bar cp k c) [r] 128;
       ActBulkStoreIssue r (map (fun wp => cld_slot cp k (snd wp)) writes);
       ActBulkCommit r;
       ActBulkWait r 0;
       ActBarSync (cld_cons_bar cp k c) [r] 128] ++ post_sc ++ tail).
    assert (Hr_lt : r < 2 * n) by (unfold r, cld_role, n, cld_n_roles_cta; destruct k as [|[|?]]; lia).
    assert (Hbulk_disj : forall x, In x (cld_bulk_slots cp c) ->
      x < cld_S cp /\
      (forall k0 s0 y, k0 < 2 -> s0 < R -> In y (cld_stage_slots cp k0 s0) -> cld_slot cp k0 y <> cld_slot cp k x) /\
      (forall k0 c0 y, k0 < 2 -> c0 < cld_n_cons cp -> In y (cld_carry_slots cp c0) -> cld_slot cp k0 y <> cld_slot cp k x) /\
      (forall k0 c0 y, k0 < 2 -> c0 < cld_n_cons cp -> (k0 <> k \/ c0 <> c) -> In y (cld_bulk_slots cp c0) -> cld_slot cp k0 y <> cld_slot cp k x)).
    { intros x Hx; destruct (cld_Hbulk_ok cp Hwf c Hc) as (_ & Hf & Hd).
      assert (Hx_lt : x < cld_S cp) by (exact (proj1 (Forall_forall _ _) Hf x Hx)); split_and; try exact Hx_lt.
      - intros k0 s0 y Hk0 Hs0 Hy Heq; destruct (cld_slot_inj_k k0 y k x Hk0 Hk (cld_stage_slot_lt cp Hwf k0 s0 y Hk0 Hs0 Hy) Hx_lt Heq) as [<- <-];
          exact (proj1 (Hd y Hx) k0 s0 Hk0 Hs0 Hy).
      - intros k0 c0 y Hk0 Hc0 Hy Heq; destruct (cld_Hcarry_ok cp Hwf c0 Hc0) as (_ & Hfc & _);
          destruct (cld_slot_inj_k k0 y k x Hk0 Hk (proj1 (Forall_forall _ _) Hfc y Hy) Hx_lt Heq) as [<- <-];
          exact (proj2 (proj2 (Hd y Hx)) c0 Hc0 Hy).
      - intros k0 c0 y Hk0 Hc0 Hne Hy Heq; destruct (cld_Hbulk_ok cp Hwf c0 Hc0) as (_ & Hfb & _);
          destruct (cld_slot_inj_k k0 y k x Hk0 Hk (proj1 (Forall_forall _ _) Hfb y Hy) Hx_lt Heq) as [<- <-];
          destruct Hne as [Hnek | Hnec]; [lia | exact (proj1 (proj2 (Hd y Hx)) c0 Hc0 Hnec Hy)]. }
    (* Step 1: Run all generic writes in [writes] *)
    assert (Hwrites_run : forall ws st0 p0,
      NoDup (map snd ws) ->
      Forall (fun wp => forallb (is_sc_r r) (fst wp) = true /\ In (snd wp) (cld_bulk_slots cp c)) ws ->
      cld_inv cp P st0 p0 ->
      ks_ok st0 ks ->
      es_n_roles st0 = 2 * n -> es_role_threads st0 = cld_threads ->
      es_mbars st0 = es_mbars st ->
      same_queues st st0 ->
      (forall q0, q0 <> r -> own_epoch st0 q0 = own_epoch st q0) ->
      own_epoch st r <= own_epoch st0 r ->
      (forall x, In x (map snd ws) -> es_slots st0 (cld_slot cp k x) = es_slots st (cld_slot cp k x)) ->
      p0 r = flat_map (fun wp => fst wp ++ [ActGenericWrite r (cld_slot cp k (snd wp))]) ws ++ tail_after_w ->
      exists tr1 st1 p1,
        cksched st0 ks p0 tr1 st1 ks p1 /\
        cld_inv cp P st1 p1 /\ ks_ok st1 ks /\
        es_n_roles st1 = 2 * n /\ es_role_threads st1 = cld_threads /\
        es_mbars st1 = es_mbars st /\ same_queues st st1 /\
        (forall q0, q0 <> r -> own_epoch st1 q0 = own_epoch st q0) /\
        own_epoch st0 r <= own_epoch st1 r /\
        (forall y, (forall x, In x (map snd ws) -> y <> cld_slot cp k x) -> es_slots st1 y = es_slots st0 y) /\
        (forall x, In x (map snd ws) ->
          exists e, sl_writer (es_slots st1 (cld_slot cp k x)) = Some (r, e) /\ e <= own_epoch st1 r /\
                    sl_readers (es_slots st1 (cld_slot cp k x)) = [] /\
                    sl_proxy (es_slots st1 (cld_slot cp k x)) = VisGeneric) /\
        (forall q0, p1 q0 = set_prog p0 r tail_after_w q0)).
    { induction ws as [|[sc x] rest IH]; intros st0 p0 Hnd0 Hfa0 Hinv0 Hks0 Hnr0 Hrt0 Hmb0 Hsq0 Hown_o0 Hown_r0 Hsl0 Hp0.
      - exists [], st0, p0; split_and; try assumption; try reflexivity;
          [apply CksNil | intros ? [] | intro q0; unfold set_prog; destruct (Nat.eqb_spec q0 r) as [-> | _]; [exact Hp0 | reflexivity]].
      - inversion Hnd0 as [|? ? Hni Hnd_r]; subst.
        inversion Hfa0 as [|? ? [Hsc Hx] Hfa_r]; subst; cbn [fst snd] in Hsc, Hx.
        cbn [flat_map map fst snd] in Hp0; rewrite <- !app_assoc in Hp0.
        destruct (cksched_sc_list cp P Hwf Hpok r sc st0 ks p0
                    (ActGenericWrite r (cld_slot cp k x) :: flat_map (fun wp => fst wp ++ [ActGenericWrite r (cld_slot cp k (snd wp))]) rest ++ tail_after_w)
                    Hinv0 Hsc Hp0)
          as (tr_a & st_a & p_a & Hck_a & Hinv_a & Hpa & Hnr_a & _ & Hrt_a & Hsl_a & Hmb_a & _ & _ & Hsq_a & Hown_a).
        assert (Hks_a : ks_ok st_a ks).
        { destruct Hks0 as (K1 & K2 & K3 & K4 & K5 & K6);
            assert (Hcb : forall f, cur_bound st0 ks f = cur_bound st_a ks f)
              by (intros [q|q|m]; cbn; [symmetry; apply Hown_a | reflexivity | unfold phase_of; rewrite Hmb_a; reflexivity]);
            repeat split; try exact K5;
            [intro z; eapply know_le_mono with (B1 := cur_bound st0 ks); [intro f; rewrite <- Hcb; apply Nat.le_refl | apply K1]
            |intro z; eapply know_le_mono with (B1 := cur_bound st0 ks); [intro f; rewrite <- Hcb; apply Nat.le_refl | apply K2]
            |intro z; eapply know_le_mono with (B1 := cur_bound st0 ks); [intro f; rewrite <- Hcb; apply Nat.le_refl | apply K3]
            |intro z; eapply know_le_mono with (B1 := cur_bound st0 ks); [intro f; rewrite <- Hcb; apply Nat.le_refl | apply K4]
            |intros e v Hin; unfold role_env; rewrite Hnr_a, Hown_a; exact (K6 e v Hin)]. }
        set (aw := ActGenericWrite r (cld_slot cp k x)).
        assert (Hpa_r : p_a r = aw :: flat_map (fun wp => fst wp ++ [ActGenericWrite r (cld_slot cp k (snd wp))]) rest ++ tail_after_w)
          by (rewrite Hpa; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
        assert (Hrd_w : cluster_ready st_a p_a aw (set_prog p_a r (flat_map (fun wp => fst wp ++ [ActGenericWrite r (cld_slot cp k (snd wp))]) rest ++ tail_after_w)))
          by (eapply CReadyRole; [exact Hpa_r | reflexivity]).
        destruct (cld_step_preserves cp P Hwf Hpok st_a p_a aw _ Hinv_a Hrd_w) as [Hne_w Hnext_w].
        destruct (non_trywait_step_some st_a aw I Hne_w) as [st_b Hs_b].
        specialize (Hnext_w st_b Hs_b).
        destruct (lk_bulk_clean _ _ _ _ _ _ Hlk k c x Hk Hc Hx) as [Hkw Hkr].
        assert (Hnm_w : cluster_needs_met st_a ks aw = true).
        { unfold cluster_needs_met, needs_met, aw; unfold knows_writer, knows_readers, role_env in *;
            rewrite Hnr_a, Hnr0, Hsl_a, (Hsl0 x (or_introl eq_refl)); rewrite (proj1 (lk_meta _ _ _ _ _ _ Hlk)) in Hkw; fold r in Hkw, Hkr; fold n in Hkw; rewrite Hkw, Hkr; reflexivity. }
        assert (Hks_b : ks_ok st_b ks) by (exact (ks_ok_step st_a aw st_b ks Hs_b Hks_a)).
        assert (Hsq_b : same_queues st_a st_b) by (eapply step_same_queues; [| exact Hs_b]; exact I).
        assert (Hstep_b : st_b = upd_slot (upd_role st_a r (set_role_vc (es_roles st_a r) (vc_inc r (rs_vc (es_roles st_a r)))))
                                   (cld_slot cp k x) (mk_slot_record (Some (r, S (own_epoch st_a r))) [] VisGeneric OwnerNone)).
        { unfold epoch_step in Hs_b; destruct (act_wf st_a aw); [|discriminate]; unfold aw in Hs_b; cbn [epoch_step_core] in Hs_b;
            destruct (slot_writable_by _ _); [|discriminate]; injection Hs_b as <-;
            replace (vc_inc r (rs_vc (es_roles st_a r)) r) with (S (own_epoch st_a r)) by (unfold vc_inc, own_epoch; rewrite Nat.eqb_refl; reflexivity); reflexivity. }
        assert (Hown_br : own_epoch st_b r = S (own_epoch st0 r))
          by (rewrite Hstep_b; unfold own_epoch, upd_slot, upd_role, set_role_vc, vc_inc; cbn [es_roles]; rewrite Nat.eqb_refl; cbn [rs_vc]; rewrite Nat.eqb_refl; pose proof (Hown_a r); unfold own_epoch in *; lia).
        assert (Hown_bo : forall q0, q0 <> r -> own_epoch st_b q0 = own_epoch st0 q0)
          by (intros q0 Hq0; rewrite Hstep_b; unfold own_epoch, upd_slot, upd_role; cbn [es_roles]; rewrite (proj2 (Nat.eqb_neq _ _) Hq0); apply Hown_a).
        assert (Hsl_bo : forall y, y <> cld_slot cp k x -> es_slots st_b y = es_slots st0 y)
          by (intros y Hy; rewrite Hstep_b; unfold upd_slot, upd_role; cbn [es_slots]; rewrite (proj2 (Nat.eqb_neq _ _) Hy), Hsl_a; reflexivity).
        assert (Hsl_bx : es_slots st_b (cld_slot cp k x) = mk_slot_record (Some (r, S (own_epoch st0 r))) [] VisGeneric OwnerNone)
          by (rewrite Hstep_b; unfold upd_slot; cbn [es_slots]; rewrite Nat.eqb_refl, Hown_a; reflexivity).
        assert (Hsl_rest : forall x', In x' (map snd rest) -> es_slots st_b (cld_slot cp k x') = es_slots st (cld_slot cp k x')).
        { intros x' Hx'; rewrite Hsl_bo; [apply Hsl0; right; exact Hx'|].
          intro Heq; apply Hni; apply in_map_iff in Hx' as ([sc' x''] & <- & Hin');
            destruct (cld_slot_inj_k k x'' k x Hk Hk (proj1 (Hbulk_disj x'' (proj2 (proj1 (Forall_forall _ _) Hfa_r _ Hin')))) (proj1 (Hbulk_disj x Hx)) Heq) as [_ ->];
            apply in_map_iff; exists (sc', x); split; [reflexivity | exact Hin']. }
        destruct (IH st_b (set_prog p_a r (flat_map (fun wp => fst wp ++ [ActGenericWrite r (cld_slot cp k (snd wp))]) rest ++ tail_after_w))
                     Hnd_r Hfa_r Hnext_w Hks_b ltac:(rewrite Hstep_b; unfold upd_slot, upd_role; cbn [es_n_roles]; congruence) ltac:(rewrite Hstep_b; unfold upd_slot, upd_role; cbn [es_role_threads]; congruence)
                     ltac:(rewrite Hstep_b; unfold upd_slot, upd_role; cbn [es_mbars]; congruence) (same_queues_trans _ _ _ Hsq0 (same_queues_trans _ _ _ Hsq_a Hsq_b))
                     ltac:(intros q0 Hq0; rewrite Hown_bo by exact Hq0; apply Hown_o0; exact Hq0)
                     ltac:(lia) Hsl_rest ltac:(unfold set_prog; rewrite Nat.eqb_refl; reflexivity))
          as (tr_r & st_r & p_r & Hck_r & Hinv_r & Hks_r & Hnr_r & Hrt_r & Hmb_r & Hsq_r & Hown_or & Hown_rr & Hsl_ro & Hsl_rw & Hp_r).
        exists (tr_a ++ [(aw, cluster_act_phase st_a aw)] ++ tr_r), st_r, p_r; split_and; try assumption; try lia.
        + eapply cksched_trans; [exact Hck_a | eapply cksched_trans; [exact (cksched_one st_a ks p_a aw st_b _ Hrd_w Hs_b Hnm_w) | exact Hck_r]].
        + intros y Hy; rewrite Hsl_ro by (intros x' Hx'; apply Hy; right; exact Hx'); apply Hsl_bo; apply Hy; left; reflexivity.
        + intros x' [<- | Hx'].
          * cbn [snd]; exists (S (own_epoch st0 r)); rewrite Hsl_ro; [rewrite Hsl_bx; split_and; try reflexivity; lia|].
            intros x1 Hx1 Heq; apply Hni; apply in_map_iff in Hx1 as ([sc1 x1'] & <- & Hin1); cbn [snd] in *.
            destruct (cld_slot_inj_k k x k x1' Hk Hk (proj1 (Hbulk_disj x Hx)) (proj1 (Hbulk_disj x1' (proj2 (proj1 (Forall_forall _ _) Hfa_r _ Hin1)))) Heq) as [_ <-];
              apply in_map_iff; exists (sc1, x); split; [reflexivity | exact Hin1].
          * apply Hsl_rw; exact Hx'.
        + intro q0; rewrite Hp_r; unfold set_prog; destruct (Nat.eqb_spec q0 r) as [-> | Hne]; [reflexivity|].
          rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hne); reflexivity. }
    destruct (Hwrites_run writes st p Hndw Hfw Hinv (lk_ks_ok _ _ _ _ _ _ Hlk) (proj1 (lk_meta _ _ _ _ _ _ Hlk))
                (proj2 (lk_meta _ _ _ _ _ _ Hlk)) eq_refl (same_queues_refl st) (fun _ _ => eq_refl) (Nat.le_refl _)
                (fun _ _ => eq_refl) Hpr)
      as (tr1 & st1 & p1 & Hck1 & Hinv1 & Hks1 & Hnr1 & Hrt1 & Hmb1 & Hsq1 & Hown_o1 & Hown_r1 & Hsl_o1 & Hsl_w1 & Hp1).
    (* Step 2: ActFenceProxyAsync r false *)
    set (af := ActFenceProxyAsync r false).
    set (ss_bulk := map (fun wp => cld_slot cp k (snd wp)) writes).
    set (tail2 := [ActBarSync (cld_cons_bar cp k c) [r] 128; ActBulkStoreIssue r ss_bulk; ActBulkCommit r; ActBulkWait r 0; ActBarSync (cld_cons_bar cp k c) [r] 128] ++ post_sc ++ tail).
    assert (Hp1_r : p1 r = af :: tail2) by (rewrite Hp1; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
    assert (Hrd2 : cluster_ready st1 p1 af (set_prog p1 r tail2)) by (eapply CReadyRole; [exact Hp1_r | reflexivity]).
    destruct (cld_step_preserves cp P Hwf Hpok st1 p1 af _ Hinv1 Hrd2) as [Hne2 Hnext2].
    destruct (non_trywait_step_some st1 af I Hne2) as [st2 Hs2].
    specialize (Hnext2 st2 Hs2).
    set (ks2 := cluster_teach_mc st1 st2 ks af).
    assert (Hks2 : ks_ok st2 ks2) by (exact (ks_ok_step st1 af st2 ks Hs2 Hks1)).
    assert (Hsq2 : same_queues st1 st2) by (eapply step_same_queues; [| exact Hs2]; exact I).
    set (f_px := fun acc s0 =>
      match sl_proxy (es_slots acc s0) with
      | VisGeneric =>
          match sl_writer (es_slots acc s0) with
          | Some (wr, we) =>
              if (wr =? r) && vc_happens_after (rs_vc (es_roles st1 r)) wr we
              then upd_slot acc s0 (mk_slot_record (sl_writer (es_slots acc s0)) (sl_readers (es_slots acc s0)) VisBoth (sl_owner (es_slots acc s0)))
              else acc
          | None => acc
          end
      | _ => acc
      end).
    assert (Hstep2 : st2 = set_unfenced (fold_left f_px (seq 0 (es_n_slots st1)) st1) (unfenced_clear r (es_unfenced st1))).
    { unfold epoch_step in Hs2; destruct (act_wf st1 af); [|discriminate]; unfold af in Hs2; cbn [epoch_step_core] in Hs2; injection Hs2 as <-; reflexivity. }
    assert (Hboth_keep : forall ls' stz y, sl_proxy (es_slots stz y) = VisBoth -> sl_proxy (es_slots (fold_left f_px ls' stz) y) = VisBoth).
    { induction ls' as [|y1 ls' IH']; intros stz y Hpz; cbn [fold_left]; [exact Hpz|].
      apply IH'; unfold f_px; destruct (sl_proxy (es_slots stz y1)), (sl_writer (es_slots stz y1)) as [[wr1 we1]|]; try exact Hpz;
        destruct ((wr1 =? r) && vc_happens_after (rs_vc (es_roles st1 r)) wr1 we1); try exact Hpz;
        unfold upd_slot; cbn [es_slots]; destruct (Nat.eqb_spec y y1) as [-> | _]; [reflexivity | exact Hpz]. }
    assert (Hfl2 : forall ls stx,
      es_n_roles (fold_left f_px ls stx) = es_n_roles stx /\
      es_role_threads (fold_left f_px ls stx) = es_role_threads stx /\
      es_mbars (fold_left f_px ls stx) = es_mbars stx /\
      es_roles (fold_left f_px ls stx) = es_roles stx /\
      (forall y, sl_writer (es_slots (fold_left f_px ls stx) y) = sl_writer (es_slots stx y) /\
                 sl_readers (es_slots (fold_left f_px ls stx) y) = sl_readers (es_slots stx y)) /\
      (forall y, In y ls -> sl_proxy (es_slots stx y) = VisGeneric ->
        (exists e, sl_writer (es_slots stx y) = Some (r, e) /\ e <= own_epoch st1 r) ->
        sl_proxy (es_slots (fold_left f_px ls stx) y) = VisBoth)).
    { induction ls as [|y0 ls IH]; intro stx; cbn [fold_left].
      - repeat split; try reflexivity; intros ? [].
      - set (stx1 := f_px stx y0).
        destruct (IH stx1) as (F1 & F2 & F3 & F4 & F5 & F6).
        assert (Hs1_meta : es_n_roles stx1 = es_n_roles stx /\ es_role_threads stx1 = es_role_threads stx /\ es_mbars stx1 = es_mbars stx /\ es_roles stx1 = es_roles stx /\
          (forall y, sl_writer (es_slots stx1 y) = sl_writer (es_slots stx y) /\ sl_readers (es_slots stx1 y) = sl_readers (es_slots stx y))).
        { unfold stx1, f_px; destruct (sl_proxy (es_slots stx y0)) eqn:Ep0;
            try (split_and; try reflexivity; intro; split; reflexivity).
          destruct (sl_writer (es_slots stx y0)) as [[wr we]|] eqn:Ew0;
            try (split_and; try reflexivity; intro; split; reflexivity).
          destruct ((wr =? r) && vc_happens_after (rs_vc (es_roles st1 r)) wr we);
            try (split_and; try reflexivity; intro; split; reflexivity).
          split_and; try reflexivity; intro y; unfold upd_slot; cbn [es_slots]; destruct (Nat.eqb_spec y y0) as [-> | _]; split; [rewrite ?Ew0; reflexivity | reflexivity | reflexivity | reflexivity]. }
        destruct Hs1_meta as (M1 & M2 & M3 & M4 & M5); fold stx1; split_and; try congruence.
        + intro y; destruct (F5 y) as [W1 R1]; destruct (M5 y) as [W2 R2]; split; congruence.
        + intros y [<- | Hin] Hpx (e & Hw & He).
          * apply Hboth_keep; unfold stx1, f_px; rewrite Hpx, Hw, Nat.eqb_refl; unfold vc_happens_after, own_epoch in *; rewrite (proj2 (Nat.leb_le _ _) He);
              cbn [andb]; unfold upd_slot; cbn [es_slots]; rewrite Nat.eqb_refl; reflexivity.
          * destruct (Nat.eqb_spec y y0) as [-> | Hne].
            -- apply Hboth_keep; unfold stx1, f_px; rewrite Hpx, Hw, Nat.eqb_refl; unfold vc_happens_after, own_epoch in *; rewrite (proj2 (Nat.leb_le _ _) He);
                 cbn [andb]; unfold upd_slot; cbn [es_slots]; rewrite Nat.eqb_refl; reflexivity.
            -- apply F6; [exact Hin | unfold stx1, f_px; destruct (sl_proxy (es_slots stx y0)), (sl_writer (es_slots stx y0)) as [[wr0 we0]|]; try exact Hpx; destruct ((wr0 =? r) && vc_happens_after (rs_vc (es_roles st1 r)) wr0 we0); try exact Hpx; unfold upd_slot; cbn [es_slots]; rewrite (proj2 (Nat.eqb_neq _ _) Hne); exact Hpx | exists e; rewrite (proj1 (M5 y)); split; assumption]. }
    destruct (Hfl2 (seq 0 (es_n_slots st1)) st1) as (F2_nr & F2_rt & F2_mb & F2_ro & F2_sl & F2_px).
    assert (Hns1 : es_n_slots st1 = 2 * cld_S cp).
    { destruct Hinv1 as (ppc & cpc & wmap & gp & Hbody); exact (ci_n_slots _ _ _ _ _ _ _ _ Hbody). }
    assert (Hpx2 : forall x, In x (map snd writes) -> kn_px ks2 (cld_slot cp k x) = Some (r, S (kn_fence ks r))).
    { intros x Hx; destruct (Hsl_w1 x Hx) as (e & Hw1 & He1 & _ & Hpx1).
      assert (Hx_in : In x (cld_bulk_slots cp c)) by (apply in_map_iff in Hx as ([sc0 x0] & <- & Hin0); exact (proj2 (proj1 (Forall_forall _ _) Hfw _ Hin0))).
      assert (Hlt_s : cld_slot cp k x < es_n_slots st1) by (rewrite Hns1; pose proof (proj1 (Hbulk_disj x Hx_in)); unfold cld_slot; destruct k as [|[|?]]; lia).
      assert (Hpx_b : sl_proxy (es_slots st2 (cld_slot cp k x)) = VisBoth)
        by (rewrite Hstep2; unfold set_unfenced; cbn [es_slots]; apply F2_px; [apply in_seq; lia | exact Hpx1 | exists e; split; assumption]).
      unfold ks2, af; cbn [cluster_teach_mc cluster_teach teach set_fence fence_reads kn_px]; rewrite Hpx1, Hpx_b; reflexivity. }
    assert (Hrf2_stg : forall k0 s0 y, k0 < 2 -> s0 < R -> In y (cld_stage_slots cp k0 s0) -> kn_rf ks2 (cld_slot cp k0 y) = kn_rf ks (cld_slot cp k0 y)).
    { intros k0 s0 y Hk0 Hs0 Hy; unfold ks2, af; cbn [cluster_teach_mc cluster_teach teach set_fence fence_reads kn_rf].
      pose proof (cld_inv_stage_reads_fenced st1 p1 r af tail2 k0 s0 y Hinv1 Hr_lt Hp1_r Hk0 Hs0 Hy) as Hrf_y.
      rewrite (slot_reads_fenced_existsb_false st1 r (cld_slot cp k0 y) Hrf_y); reflexivity. }
    assert (Hfn2_r : kn_fence ks2 r = S (kn_fence ks r)) by (unfold ks2, af; cbn; unfold upd; rewrite Nat.eqb_refl; reflexivity).
    (* Step 3: ActBarSync (cld_cons_bar cp k c) [r] 128 *)
    set (ab1 := ActBarSync (cld_cons_bar cp k c) [r] 128).
    set (tail3 := [ActBulkStoreIssue r ss_bulk; ActBulkCommit r; ActBulkWait r 0; ab1] ++ post_sc ++ tail).
    set (p2 := set_prog p1 r tail2).
    assert (Hp2_r : p2 r = ab1 :: tail3) by (unfold p2, set_prog; rewrite Nat.eqb_refl; reflexivity).
    assert (Hrd3 : cluster_ready st2 p2 ab1 (pass_barrier p2 [r])) by (eapply CReadyBar; [discriminate | intros q [<- | []]; exists tail3; exact Hp2_r]).
    destruct (cld_step_preserves cp P Hwf Hpok st2 p2 ab1 _ Hnext2 Hrd3) as [Hne3 Hnext3].
    destruct (non_trywait_step_some st2 ab1 I Hne3) as [st3 Hs3].
    specialize (Hnext3 st3 Hs3).
    set (ks3 := cluster_teach_mc st2 st3 ks2 ab1).
    assert (Hks3 : ks_ok st3 ks3) by (exact (ks_ok_step st2 ab1 st3 ks2 Hs3 Hks2)).
    assert (Hsq3 : same_queues st2 st3) by (eapply step_same_queues; [| exact Hs3]; exact I).
    assert (Hstep3 : es_n_roles st3 = es_n_roles st2 /\ es_role_threads st3 = es_role_threads st2 /\
                     es_mbars st3 = es_mbars st2 /\ es_slots st3 = es_slots st2 /\
                     es_roles st3 = es_roles (bar_sync_apply st2 [r])).
    { unfold epoch_step in Hs3; destruct (act_wf st2 ab1); [|discriminate]; unfold ab1 in Hs3; cbn [epoch_step_core] in Hs3;
        destruct (bar_ok _ _ _ _); [|discriminate]; injection Hs3 as <-; unfold bar_sync_apply, log_sync, bar_bind; destruct (es_bars _ _); repeat split; reflexivity. }
    destruct Hstep3 as (H3_nr & H3_rt & H3_mb & H3_sl & H3_ro).
    assert (Hka3_r : kn_all ks3 r = know_join (role_gives st2 ks2 r) []).
    { unfold ks3, ab1; cbn [cluster_teach_mc cluster_teach teach set_kn kn_all fold_left nat_in_list existsb]; rewrite Nat.eqb_refl; reflexivity. }
    assert (Hown3_r : own_epoch st3 r = S (own_epoch st1 r)).
    { unfold own_epoch; rewrite H3_ro; unfold bar_sync_apply, log_sync; cbn [fold_left es_roles];
        rewrite !upd_role_same; cbn [rs_vc set_role_vc]; unfold vc_join, vc_inc, vc_empty; rewrite Nat.eqb_refl, Hstep2; unfold set_unfenced; cbn [es_roles]; rewrite F2_ro; lia. }
    assert (Hown3_o : forall q0, q0 <> r -> own_epoch st3 q0 = own_epoch st q0).
    { intros q0 Hq0; unfold own_epoch; rewrite H3_ro; unfold bar_sync_apply, log_sync; cbn [fold_left es_roles];
        rewrite !upd_role_other by exact Hq0; rewrite Hstep2; unfold set_unfenced; cbn [es_roles]; rewrite F2_ro; apply Hown_o1; exact Hq0. }
    assert (Hown2_r : own_epoch st2 r = own_epoch st1 r) by (rewrite Hstep2; unfold own_epoch, set_unfenced; cbn [es_roles]; rewrite F2_ro; reflexivity).
    (* Step 4: ActBulkStoreIssue r ss_bulk *)
    set (abi := ActBulkStoreIssue r ss_bulk).
    set (tail4 := [ActBulkCommit r; ActBulkWait r 0; ab1] ++ post_sc ++ tail).
    set (p3 := pass_barrier p2 [r]).
    assert (Hp3_r : p3 r = abi :: tail4) by (unfold p3, pass_barrier; cbn [nat_in_list existsb]; rewrite Nat.eqb_refl, Hp2_r; reflexivity).
    assert (Hrd4 : cluster_ready st3 p3 abi (set_prog p3 r tail4)) by (eapply CReadyRole; [exact Hp3_r | reflexivity]).
    destruct (cld_step_preserves cp P Hwf Hpok st3 p3 abi _ Hnext3 Hrd4) as [Hne4 Hnext4].
    destruct (non_trywait_step_some st3 abi I Hne4) as [st4 Hs4].
    specialize (Hnext4 st4 Hs4).
    assert (Hnm4 : cluster_needs_met st3 ks3 abi = true).
    { unfold cluster_needs_met, needs_met, abi; apply forallb_forall; intros y Hy.
      unfold ss_bulk in Hy; apply in_map_iff in Hy as ([sc0 x0] & <- & Hin0); cbn [snd] in *.
      assert (Hx0_in : In x0 (map snd writes)) by (apply in_map_iff; exists (sc0, x0); split; [reflexivity | exact Hin0]).
      destruct (Hsl_w1 x0 Hx0_in) as (e & Hw1 & He1 & _ & _).
      assert (Hw3 : sl_writer (es_slots st3 (cld_slot cp k x0)) = Some (r, e))
        by (rewrite H3_sl, Hstep2; unfold set_unfenced; cbn [es_slots]; rewrite (proj1 (F2_sl _)); exact Hw1).
      assert (Hnr3 : es_n_roles st3 = 2 * n) by (rewrite H3_nr, Hstep2; unfold set_unfenced; cbn; rewrite F2_nr; exact Hnr1).
      apply andb_true_iff; split.
      - unfold knows_writer, role_env; rewrite Hnr3, Hw3, (proj2 (Nat.eqb_neq r (2 * n)) ltac:(lia)); unfold knows; apply Nat.leb_le.
        rewrite Hka3_r; eapply Nat.le_trans; [|apply count_of_join_ge_l]; unfold role_gives; rewrite count_of_learn_same, Hown2_r; lia.
      - unfold knows_fence; rewrite Hw3; replace (kn_px ks3 (cld_slot cp k x0)) with (Some (r, S (kn_fence ks r))) by (exact (eq_sym (Hpx2 x0 Hx0_in))).
        apply orb_true_intro; right; unfold knows; apply Nat.leb_le; rewrite Hka3_r; eapply Nat.le_trans; [|apply count_of_join_ge_l];
          unfold role_gives; eapply Nat.le_trans; [|apply count_of_learn_ge]; rewrite count_of_learn_same, Hfn2_r; lia. }
    assert (Hks4 : ks_ok st4 ks3) by (exact (ks_ok_step st3 abi st4 ks3 Hs4 Hks3)).
    (* Step 5: ActBulkCommit r *)
    set (abc := ActBulkCommit r).
    set (tail5 := [ActBulkWait r 0; ab1] ++ post_sc ++ tail).
    set (p4 := set_prog p3 r tail4).
    assert (Hp4_r : p4 r = abc :: tail5) by (unfold p4, set_prog; rewrite Nat.eqb_refl; reflexivity).
    assert (Hrd5 : cluster_ready st4 p4 abc (set_prog p4 r tail5)) by (eapply CReadyRole; [exact Hp4_r | reflexivity]).
    destruct (cld_step_preserves cp P Hwf Hpok st4 p4 abc _ Hnext4 Hrd5) as [Hne5 Hnext5].
    destruct (non_trywait_step_some st4 abc I Hne5) as [st5 Hs5].
    specialize (Hnext5 st5 Hs5).
    assert (Hks5 : ks_ok st5 ks3) by (exact (ks_ok_step st4 abc st5 ks3 Hs5 Hks4)).
    (* Step 6: ActBulkWait r 0 *)
    set (abw := ActBulkWait r 0).
    set (tail6 := ab1 :: post_sc ++ tail).
    set (p5 := set_prog p4 r tail5).
    assert (Hp5_r : p5 r = abw :: tail6) by (unfold p5, set_prog; rewrite Nat.eqb_refl; reflexivity).
    assert (Hrd6 : cluster_ready st5 p5 abw (set_prog p5 r tail6)) by (eapply CReadyRole; [exact Hp5_r | reflexivity]).
    destruct (cld_step_preserves cp P Hwf Hpok st5 p5 abw _ Hnext5 Hrd6) as [Hne6 Hnext6].
    destruct (non_trywait_step_some st5 abw I Hne6) as [st6 Hs6].
    specialize (Hnext6 st6 Hs6).
    assert (Hks6 : ks_ok st6 ks3) by (exact (ks_ok_step st5 abw st6 ks3 Hs6 Hks5)).
    (* Extract st6 properties from st3 -> st4 (BulkStoreIssue) -> st5 (BulkCommit) -> st6 (BulkWait 0) *)
    assert (Hsq3_r : rs_bulk_pending (es_roles st3 r) = [] /\ rs_bulk_queue (es_roles st3 r) = []).
    { destruct (lk_queues _ _ _ _ _ _ Hlk k c Hk Hc) as (_ & Q2 & Q3 & _); fold r in Q2, Q3;
        destruct (Hsq1 r) as (_ & _ & S1q & S1p); destruct (Hsq2 r) as (_ & _ & S2q & S2p); destruct (Hsq3 r) as (_ & _ & S3q & S3p); split; congruence. }
    assert (Hbulk_meta :
      es_n_roles st6 = 2 * n /\ es_role_threads st6 = cld_threads /\ es_mbars st6 = es_mbars st /\
      same_queues st3 st6 /\
      (forall q0, q0 <> r -> es_roles st6 q0 = es_roles st3 q0) /\
      own_epoch st3 r <= own_epoch st6 r /\
      (forall y, sl_writer (es_slots st6 y) = sl_writer (es_slots st3 y)) /\
      (forall y, (forall x, In x (map snd writes) -> y <> cld_slot cp k x) -> es_slots st6 y = es_slots st3 y) /\
      (forall y rr re, In (rr, re) (sl_readers (es_slots st6 y)) ->
        In (rr, re) (sl_readers (es_slots st3 y)) \/ (rr = r /\ re <= own_epoch st6 r))).
    { set (st4_0 := upd_role st3 r (mk_role_state (rs_vc (es_roles st3 r)) (rs_cp_queue (es_roles st3 r)) (rs_cp_pending (es_roles st3 r))
           (rs_wgmma_queue (es_roles st3 r)) (rs_wgmma_pending_smem (es_roles st3 r)) (rs_wgmma_pending_regs (es_roles st3 r)) (rs_wgmma_touched_regs (es_roles st3 r))
           (rs_bulk_queue (es_roles st3 r)) (ss_bulk ++ rs_bulk_pending (es_roles st3 r)))).
      assert (Hst4_eq : st4 = fold_left (fun acc s0 => upd_slot acc s0 (mk_slot_record (sl_writer (es_slots acc s0)) (sl_readers (es_slots acc s0)) (sl_proxy (es_slots acc s0)) (OwnerBulkStore r))) ss_bulk st4_0).
      { unfold epoch_step in Hs4; destruct (act_wf st3 abi); [|discriminate]; unfold abi in Hs4; cbn [epoch_step_core] in Hs4;
          cbv zeta in Hs4; match type of Hs4 with (if ?b then _ else _) = _ => destruct b; [|discriminate] end; injection Hs4 as <-; reflexivity. }
      assert (Hfl4 : forall ls stx,
        es_n_roles (fold_left (fun acc s0 => upd_slot acc s0 (mk_slot_record (sl_writer (es_slots acc s0)) (sl_readers (es_slots acc s0)) (sl_proxy (es_slots acc s0)) (OwnerBulkStore r))) ls stx) = es_n_roles stx /\
        es_role_threads (fold_left (fun acc s0 => upd_slot acc s0 (mk_slot_record (sl_writer (es_slots acc s0)) (sl_readers (es_slots acc s0)) (sl_proxy (es_slots acc s0)) (OwnerBulkStore r))) ls stx) = es_role_threads stx /\
        es_mbars (fold_left (fun acc s0 => upd_slot acc s0 (mk_slot_record (sl_writer (es_slots acc s0)) (sl_readers (es_slots acc s0)) (sl_proxy (es_slots acc s0)) (OwnerBulkStore r))) ls stx) = es_mbars stx /\
        es_roles (fold_left (fun acc s0 => upd_slot acc s0 (mk_slot_record (sl_writer (es_slots acc s0)) (sl_readers (es_slots acc s0)) (sl_proxy (es_slots acc s0)) (OwnerBulkStore r))) ls stx) = es_roles stx /\
        (forall y, sl_writer (es_slots (fold_left (fun acc s0 => upd_slot acc s0 (mk_slot_record (sl_writer (es_slots acc s0)) (sl_readers (es_slots acc s0)) (sl_proxy (es_slots acc s0)) (OwnerBulkStore r))) ls stx) y) = sl_writer (es_slots stx y) /\
                   sl_readers (es_slots (fold_left (fun acc s0 => upd_slot acc s0 (mk_slot_record (sl_writer (es_slots acc s0)) (sl_readers (es_slots acc s0)) (sl_proxy (es_slots acc s0)) (OwnerBulkStore r))) ls stx) y) = sl_readers (es_slots stx y)) /\
        (forall y, ~ In y ls -> es_slots (fold_left (fun acc s0 => upd_slot acc s0 (mk_slot_record (sl_writer (es_slots acc s0)) (sl_readers (es_slots acc s0)) (sl_proxy (es_slots acc s0)) (OwnerBulkStore r))) ls stx) y = es_slots stx y)).
      { induction ls as [|y0 ls IH]; intro stx; cbn [fold_left]; [repeat split; reflexivity|].
        destruct (IH (upd_slot stx y0 (mk_slot_record (sl_writer (es_slots stx y0)) (sl_readers (es_slots stx y0)) (sl_proxy (es_slots stx y0)) (OwnerBulkStore r)))) as (A1 & A2 & A3 & A4 & A5 & A6).
        split_and; try (rewrite A1; reflexivity); try (rewrite A2; reflexivity); try (rewrite A3; reflexivity); try (rewrite A4; reflexivity).
        - intro y; destruct (A5 y) as [W R0]; unfold upd_slot in W, R0; cbn [es_slots] in W, R0; destruct (Nat.eqb_spec y y0) as [Heq | _]; [subst y |]; split; assumption.
        - intros y Hy; rewrite A6 by (intro Hin; apply Hy; right; exact Hin); unfold upd_slot; cbn [es_slots]; rewrite (proj2 (Nat.eqb_neq y y0) ltac:(intro Heq; apply Hy; left; congruence)); reflexivity. }
      destruct (Hfl4 ss_bulk st4_0) as (A4_nr & A4_rt & A4_mb & A4_ro & A4_sl & A4_so).
      assert (Hst5_eq : st5 = upd_role st4 r (mk_role_state (rs_vc (es_roles st4 r)) (rs_cp_queue (es_roles st4 r)) (rs_cp_pending (es_roles st4 r))
          (rs_wgmma_queue (es_roles st4 r)) (rs_wgmma_pending_smem (es_roles st4 r)) (rs_wgmma_pending_regs (es_roles st4 r)) (rs_wgmma_touched_regs (es_roles st4 r))
          [ss_bulk] [])).
      { unfold epoch_step in Hs5; destruct (act_wf st4 abc); [|discriminate]; unfold abc in Hs5; cbn [epoch_step_core] in Hs5.
        assert (Hbp4 : rs_bulk_pending (es_roles st4 r) = ss_bulk)
          by (rewrite Hst4_eq, A4_ro; unfold st4_0, upd_role; cbn [es_roles]; rewrite Nat.eqb_refl; cbn; rewrite (proj1 Hsq3_r), app_nil_r; reflexivity).
        assert (Hbq4 : rs_bulk_queue (es_roles st4 r) = [])
          by (rewrite Hst4_eq, A4_ro; unfold st4_0, upd_role; cbn [es_roles]; rewrite Nat.eqb_refl; cbn; exact (proj2 Hsq3_r)).
        rewrite Hbp4, Hbq4 in Hs5; cbn [app] in Hs5; injection Hs5 as <-; reflexivity. }
      set (st6_0 := upd_role st5 r (mk_role_state (vc_inc r (rs_vc (es_roles st5 r))) (rs_cp_queue (es_roles st5 r)) (rs_cp_pending (es_roles st5 r))
           (rs_wgmma_queue (es_roles st5 r)) (rs_wgmma_pending_smem (es_roles st5 r)) (rs_wgmma_pending_regs (es_roles st5 r)) (rs_wgmma_touched_regs (es_roles st5 r))
           [] (rs_bulk_pending (es_roles st5 r)))).
      set (f_bw := fun e_new acc s0 =>
        let sl := es_slots acc s0 in
        match sl_owner sl with
        | OwnerBulkStore r' =>
            if Nat.eqb r' r
            then upd_slot acc s0 (mk_slot_record (sl_writer sl) (epoch_pair_add r e_new (sl_readers sl)) (sl_proxy sl) OwnerNone)
            else acc
        | _ => acc
        end).
      assert (Hst6_eq : st6 = fold_left (f_bw (S (own_epoch st5 r))) ss_bulk st6_0).
      { unfold epoch_step in Hs6; destruct (act_wf st5 abw); [|discriminate]; unfold abw in Hs6; cbn [epoch_step_core] in Hs6.
        assert (Hbq5 : rs_bulk_queue (es_roles st5 r) = [ss_bulk])
          by (rewrite Hst5_eq; unfold upd_role; cbn [es_roles]; rewrite Nat.eqb_refl; reflexivity).
        assert (Hbp5 : rs_bulk_pending (es_roles st5 r) = [])
          by (rewrite Hst5_eq; unfold upd_role; cbn [es_roles]; rewrite Nat.eqb_refl; reflexivity).
        rewrite Hbq5 in Hs6; cbn [length Nat.sub firstn skipn concat] in Hs6.
        rewrite Hbp5 in Hs6; cbn [app nat_in_list] in Hs6; rewrite app_nil_r in Hs6.
        replace (vc_inc r (rs_vc (es_roles st5 r)) r) with (S (own_epoch st5 r)) in Hs6 by (unfold vc_inc, own_epoch; rewrite Nat.eqb_refl; reflexivity).
        injection Hs6 as <-; unfold f_bw, st6_0; rewrite Hbp5; reflexivity. }
      assert (Hfl6 : forall ls stx e_new,
        es_n_roles (fold_left (f_bw e_new) ls stx) = es_n_roles stx /\
        es_role_threads (fold_left (f_bw e_new) ls stx) = es_role_threads stx /\
        es_mbars (fold_left (f_bw e_new) ls stx) = es_mbars stx /\
        es_roles (fold_left (f_bw e_new) ls stx) = es_roles stx /\
        (forall y, sl_writer (es_slots (fold_left (f_bw e_new) ls stx) y) = sl_writer (es_slots stx y)) /\
        (forall y, ~ In y ls -> es_slots (fold_left (f_bw e_new) ls stx) y = es_slots stx y) /\
        (forall y rr re, In (rr, re) (sl_readers (es_slots (fold_left (f_bw e_new) ls stx) y)) ->
          In (rr, re) (sl_readers (es_slots stx y)) \/ (rr = r /\ re = e_new))).
      { induction ls as [|y0 ls IH]; intros stx e_new; cbn [fold_left]; [repeat split; try reflexivity; auto|].
        destruct (IH (f_bw e_new stx y0) e_new) as (B1 & B2 & B3 & B4 & B5 & B6 & B7).
        assert (Hstep_bw :
          es_n_roles (f_bw e_new stx y0) = es_n_roles stx /\
          es_role_threads (f_bw e_new stx y0) = es_role_threads stx /\
          es_mbars (f_bw e_new stx y0) = es_mbars stx /\
          es_roles (f_bw e_new stx y0) = es_roles stx /\
          (forall y, sl_writer (es_slots (f_bw e_new stx y0) y) = sl_writer (es_slots stx y)) /\
          (forall y, y <> y0 -> es_slots (f_bw e_new stx y0) y = es_slots stx y) /\
          (forall y rr re, In (rr, re) (sl_readers (es_slots (f_bw e_new stx y0) y)) ->
            In (rr, re) (sl_readers (es_slots stx y)) \/ (rr = r /\ re = e_new))).
        { unfold f_bw; destruct (sl_owner (es_slots stx y0)); try (repeat split; auto; reflexivity).
          match goal with |- context [Nat.eqb ?r' r] => destruct (Nat.eqb r' r) end; try (repeat split; auto; reflexivity).
          split_and; try reflexivity.
          - intro y; unfold upd_slot; cbn [es_slots]; destruct (Nat.eqb_spec y y0) as [-> | _]; reflexivity.
          - intros y Hy; unfold upd_slot; cbn [es_slots]; rewrite (proj2 (Nat.eqb_neq _ _) Hy); reflexivity.
          - intros y rr re Hin; unfold upd_slot in Hin; cbn [es_slots] in Hin; destruct (Nat.eqb_spec y y0) as [-> | _];
              [cbn [sl_readers] in Hin; apply epoch_pair_add_in in Hin as [[-> ->] | Hin0]; [right; auto | left; exact Hin0] | left; exact Hin]. }
        destruct Hstep_bw as (S1 & S2 & S3 & S4 & S5 & S6 & S7).
        split_and; try (rewrite B1; exact S1); try (rewrite B2; exact S2); try (rewrite B3; exact S3); try (rewrite B4; exact S4).
        - intro y; rewrite B5; exact (S5 y).
        - intros y Hy; rewrite B6 by (intro Hin; apply Hy; right; exact Hin); apply S6; intro Heq; apply Hy; left; congruence.
        - intros y rr re Hin; destruct (B7 y rr re Hin) as [Hin1 | Hnew]; [exact (S7 y rr re Hin1) | right; exact Hnew]. }
      destruct (Hfl6 ss_bulk st6_0 (S (own_epoch st5 r))) as (B6_nr & B6_rt & B6_mb & B6_ro & B6_sw & B6_so & B6_sr).
      assert (Hown5_r : own_epoch st5 r = own_epoch st3 r).
      { unfold own_epoch; rewrite Hst5_eq; unfold upd_role; cbn [es_roles]; rewrite Nat.eqb_refl; cbn [rs_vc];
          rewrite Hst4_eq, A4_ro; unfold st4_0, upd_role; cbn [es_roles]; rewrite Nat.eqb_refl; reflexivity. }
      assert (Hown6_r : own_epoch st6 r = S (own_epoch st5 r)).
      { unfold own_epoch; rewrite Hst6_eq, B6_ro; unfold st6_0, upd_role; cbn [es_roles]; rewrite Nat.eqb_refl; cbn [rs_vc]; unfold vc_inc; rewrite Nat.eqb_refl; reflexivity. }
      split_and.
      - rewrite Hst6_eq, B6_nr; unfold st6_0; cbn; rewrite Hst5_eq; cbn; rewrite Hst4_eq, A4_nr; unfold st4_0; cbn; rewrite H3_nr, Hstep2; unfold set_unfenced; cbn; rewrite F2_nr; exact Hnr1.
      - rewrite Hst6_eq, B6_rt; unfold st6_0; cbn; rewrite Hst5_eq; cbn; rewrite Hst4_eq, A4_rt; unfold st4_0; cbn; rewrite H3_rt, Hstep2; unfold set_unfenced; cbn; rewrite F2_rt; exact Hrt1.
      - rewrite Hst6_eq, B6_mb; unfold st6_0; cbn; rewrite Hst5_eq; cbn; rewrite Hst4_eq, A4_mb; unfold st4_0; cbn; rewrite H3_mb, Hstep2; unfold set_unfenced; cbn; rewrite F2_mb; exact Hmb1.
      - intro q0; destruct (Nat.eqb_spec q0 r) as [-> | Hneq].
        + rewrite Hst6_eq, B6_ro; unfold st6_0, upd_role; cbn [es_roles]; rewrite Nat.eqb_refl; cbn;
            rewrite Hst5_eq; unfold upd_role; cbn [es_roles]; rewrite Nat.eqb_refl; cbn;
            rewrite Hst4_eq, A4_ro; unfold st4_0, upd_role; cbn [es_roles]; rewrite Nat.eqb_refl; cbn;
            destruct Hsq3_r as [Hp3' Hq3']; repeat split; try reflexivity; congruence.
        + rewrite Hst6_eq, B6_ro; unfold st6_0, upd_role; cbn [es_roles]; rewrite (proj2 (Nat.eqb_neq _ _) Hneq);
            rewrite Hst5_eq; unfold upd_role; cbn [es_roles]; rewrite (proj2 (Nat.eqb_neq _ _) Hneq);
            rewrite Hst4_eq, A4_ro; unfold st4_0, upd_role; cbn [es_roles]; rewrite (proj2 (Nat.eqb_neq _ _) Hneq); repeat split; reflexivity.
      - intros q0 Hneq; rewrite Hst6_eq, B6_ro; unfold st6_0, upd_role; cbn [es_roles]; rewrite (proj2 (Nat.eqb_neq _ _) Hneq);
          rewrite Hst5_eq; unfold upd_role; cbn [es_roles]; rewrite (proj2 (Nat.eqb_neq _ _) Hneq);
          rewrite Hst4_eq, A4_ro; unfold st4_0, upd_role; cbn [es_roles]; rewrite (proj2 (Nat.eqb_neq _ _) Hneq); reflexivity.
      - lia.
      - intro y; rewrite Hst6_eq, B6_sw; unfold st6_0; cbn; rewrite Hst5_eq; cbn; rewrite Hst4_eq; exact (proj1 (A4_sl y)).
      - intros y Hy; assert (Hni : ~ In y ss_bulk) by (intro Hin; unfold ss_bulk in Hin; apply in_map_iff in Hin as ([sc0 x0] & <- & Hin0); apply (Hy x0); [apply in_map_iff; exists (sc0, x0); split; [reflexivity | exact Hin0] | reflexivity]).
        rewrite Hst6_eq, B6_so by exact Hni; unfold st6_0; cbn; rewrite Hst5_eq; cbn; rewrite Hst4_eq, A4_so by exact Hni; reflexivity.
      - intros y rr re Hin; rewrite Hst6_eq in Hin; destruct (B6_sr y rr re Hin) as [Hin5 | [-> ->]]; [|right; split; [reflexivity | lia]].
        unfold st6_0 in Hin5; cbn [es_slots upd_role] in Hin5; rewrite Hst5_eq in Hin5; cbn [es_slots upd_role] in Hin5; rewrite Hst4_eq in Hin5;
          rewrite (proj2 (A4_sl y)) in Hin5; left; exact Hin5. }
    destruct Hbulk_meta as (Hnr6 & Hrt6 & Hmb6 & Hsq6 & Hro6 & Hown6_r & Hsw6 & Hso6 & Hsr6).
    (* Step 7: Final ActBarSync (cld_cons_bar cp k c) [r] 128 -> restores lock_k_inv with clean' *)
    set (p6 := set_prog p5 r tail6).
    assert (Hp6_r : p6 r = ab1 :: post_sc ++ tail) by (unfold p6, set_prog; rewrite Nat.eqb_refl; reflexivity).
    assert (Hrd7 : cluster_ready st6 p6 ab1 (pass_barrier p6 [r])) by (eapply CReadyBar; [discriminate | intros q [<- | []]; exists (post_sc ++ tail); exact Hp6_r]).
    destruct (cld_step_preserves cp P Hwf Hpok st6 p6 ab1 _ Hnext6 Hrd7) as [Hne7 Hnext7].
    destruct (non_trywait_step_some st6 ab1 I Hne7) as [st7 Hs7].
    specialize (Hnext7 st7 Hs7).
    set (ks7 := cluster_teach_mc st6 st7 ks3 ab1).
    assert (Hks7 : ks_ok st7 ks7) by (exact (ks_ok_step st6 ab1 st7 ks3 Hs7 Hks6)).
    assert (Hsq7 : same_queues st6 st7) by (eapply step_same_queues; [| exact Hs7]; exact I).
    assert (Hstep7 : es_n_roles st7 = es_n_roles st6 /\ es_role_threads st7 = es_role_threads st6 /\
                     es_mbars st7 = es_mbars st6 /\ es_slots st7 = es_slots st6 /\
                     es_roles st7 = es_roles (bar_sync_apply st6 [r])).
    { unfold epoch_step in Hs7; destruct (act_wf st6 ab1); [|discriminate]; unfold ab1 in Hs7; cbn [epoch_step_core] in Hs7;
        destruct (bar_ok _ _ _ _); [|discriminate]; injection Hs7 as <-; unfold bar_sync_apply, log_sync, bar_bind; destruct (es_bars _ _); repeat split; reflexivity. }
    destruct Hstep7 as (H7_nr & H7_rt & H7_mb & Hsl7 & H7_ro).
    assert (Hnr7 : es_n_roles st7 = 2 * n) by (rewrite H7_nr; exact Hnr6).
    assert (Hrt7 : es_role_threads st7 = cld_threads) by (rewrite H7_rt; exact Hrt6).
    assert (Hmb7 : es_mbars st7 = es_mbars st) by (rewrite H7_mb; exact Hmb6).
    assert (Hown7_r : own_epoch st7 r = S (own_epoch st6 r)).
    { unfold own_epoch; rewrite H7_ro; unfold bar_sync_apply, log_sync; cbn [fold_left es_roles];
        rewrite !upd_role_same; cbn [rs_vc set_role_vc]; unfold vc_join, vc_inc, vc_empty; rewrite Nat.eqb_refl; lia. }
    assert (Hown7_o : forall q0, q0 <> r -> own_epoch st7 q0 = own_epoch st q0).
    { intros q0 Hq0; unfold own_epoch; rewrite H7_ro; unfold bar_sync_apply, log_sync; cbn [fold_left];
        unfold upd_role; cbn [es_roles]; rewrite !(proj2 (Nat.eqb_neq q0 r) Hq0); rewrite Hro6 by exact Hq0; exact (Hown3_o q0 Hq0). }
    assert (Hka7 : forall q0, kn_all ks7 q0 = if q0 =? r then know_join (role_gives st6 ks3 r) [] else kn_all ks q0).
    { intro q0; unfold ks7, ab1; cbn [cluster_teach_mc cluster_teach teach set_kn kn_all fold_left nat_in_list existsb]; rewrite orb_false_r;
        destruct (Nat.eqb_spec q0 r) as [-> | Hneq]; [reflexivity|];
        unfold ks3, ab1; cbn [cluster_teach_mc cluster_teach teach set_kn kn_all fold_left nat_in_list existsb]; rewrite orb_false_r, (proj2 (Nat.eqb_neq _ _) Hneq); reflexivity. }
    assert (Hkl7 : forall q0, kn_lead ks7 q0 = if q0 =? r then know_join (role_gives st6 ks3 r) [] else kn_lead ks q0).
    { intro q0; unfold ks7, ab1; cbn [cluster_teach_mc cluster_teach teach set_kn kn_lead fold_left nat_in_list existsb]; rewrite orb_false_r;
        destruct (Nat.eqb_spec q0 r) as [-> | Hneq]; [reflexivity|];
        unfold ks3, ab1; cbn [cluster_teach_mc cluster_teach teach set_kn kn_lead fold_left nat_in_list existsb]; rewrite orb_false_r, (proj2 (Nat.eqb_neq _ _) Hneq); reflexivity. }
    assert (Hle_ka7 : forall q0 f, count_of (kn_all ks q0) f <= count_of (kn_all ks7 q0) f).
    { intros q0 f; rewrite Hka7; destruct (Nat.eqb_spec q0 r) as [-> | _]; [|lia].
      destruct (lk_ks_ok _ _ _ _ _ _ Hlk) as (_ & _ & _ & _ & Hal & _).
      eapply Nat.le_trans; [apply Hal|]; eapply Nat.le_trans; [|apply count_of_join_ge_l].
      unfold role_gives; eapply Nat.le_trans; [|apply count_of_learn_ge]; eapply Nat.le_trans; [|apply count_of_learn_ge].
      unfold ks3, ab1; cbn [cluster_teach_mc cluster_teach teach set_kn kn_lead fold_left nat_in_list existsb]; rewrite Nat.eqb_refl;
        eapply Nat.le_trans; [|apply count_of_join_ge_l]; unfold role_gives; eapply Nat.le_trans; [|apply count_of_learn_ge]; apply count_of_learn_ge. }
    assert (Hle_kl7 : forall q0 f, count_of (kn_lead ks q0) f <= count_of (kn_lead ks7 q0) f).
    { intros q0 f; rewrite Hkl7; destruct (Nat.eqb_spec q0 r) as [-> | _]; [|lia].
      eapply Nat.le_trans; [|apply count_of_join_ge_l]; unfold role_gives; eapply Nat.le_trans; [|apply count_of_learn_ge]; eapply Nat.le_trans; [|apply count_of_learn_ge].
      unfold ks3, ab1; cbn [cluster_teach_mc cluster_teach teach set_kn kn_lead fold_left nat_in_list existsb]; rewrite Nat.eqb_refl;
        eapply Nat.le_trans; [|apply count_of_join_ge_l]; unfold role_gives; eapply Nat.le_trans; [|apply count_of_learn_ge]; apply count_of_learn_ge. }
    assert (Hown7_in : own_epoch st6 r <= count_of (kn_all ks7 r) (FAcc r)).
    { rewrite Hka7, Nat.eqb_refl; eapply Nat.le_trans; [|apply count_of_join_ge_l]; unfold role_gives; rewrite count_of_learn_same; lia. }
    assert (Hsl7_other : forall y, (forall x, In x (map snd writes) -> y <> cld_slot cp k x) ->
      sl_writer (es_slots st7 y) = sl_writer (es_slots st y) /\ sl_readers (es_slots st7 y) = sl_readers (es_slots st y)).
    { intros y Hy; rewrite Hsl7, Hso6 by exact Hy; rewrite H3_sl, Hstep2; unfold set_unfenced; cbn [es_slots]; destruct (F2_sl y) as [W R0]; rewrite W, R0, Hsl_o1 by exact Hy; split; reflexivity. }
    assert (Hsl7_in : forall x, In x (map snd writes) ->
      (exists e, sl_writer (es_slots st7 (cld_slot cp k x)) = Some (r, e) /\ e <= own_epoch st6 r) /\
      (forall rr re, In (rr, re) (sl_readers (es_slots st7 (cld_slot cp k x))) -> rr = r /\ re <= own_epoch st6 r)).
    { intros x Hx; destruct (Hsl_w1 x Hx) as (e & Hw1 & He1 & Hr1 & _); split.
      - exists e; rewrite Hsl7, Hsw6, H3_sl, Hstep2; unfold set_unfenced; cbn [es_slots]; rewrite (proj1 (F2_sl _)), Hw1; split; [reflexivity | lia].
      - intros rr re Hin; rewrite Hsl7 in Hin; destruct (Hsr6 _ rr re Hin) as [Hin3 | [-> Hle]]; [|split; [reflexivity | exact Hle]].
        rewrite H3_sl, Hstep2 in Hin3; unfold set_unfenced in Hin3; cbn [es_slots] in Hin3; rewrite (proj2 (F2_sl _)), Hr1 in Hin3; destruct Hin3. }
    (* Step 8: Run [post_sc] via [cksched_sc_list_lock] *)
    set (p7 := pass_barrier p6 [r]).
    assert (Hp7_r : p7 r = post_sc ++ tail) by (unfold p7, pass_barrier; cbn [nat_in_list existsb]; rewrite Nat.eqb_refl, Hp6_r; reflexivity).
    assert (Hlk7 : lock_k_inv cp g true clean' st7 ks7).
    { constructor; try exact Hks7; try (split; assumption).
      - intros e v Hin; rewrite Hown7_o by (unfold r, cld_role, env_r, n, cld_n_roles_cta; destruct k as [|[|?]]; lia); exact (lk_env_bound _ _ _ _ _ _ Hlk e v Hin).
      - exact (lk_inits _ _ _ _ _ _ Hlk).
      - intros q0 Hq0; destruct (lk_all_mbar _ _ _ _ _ _ Hlk q0 Hq0) as [Ha Hl]; split;
          [eapply all_mbars_known_mono; [intros k0 s0 _ _; split; reflexivity | intro f; apply Hle_ka7 | exact Ha]
          |eapply all_mbars_known_mono; [intros k0 s0 _ _; split; reflexivity | intro f; apply Hle_kl7 | exact Hl]].
      - intros k0 s0 Hk0 Hs0; rewrite Hmb7; exact (lk_full_ph _ _ _ _ _ _ Hlk k0 s0 Hk0 Hs0).
      - intros k0 s0 Hk0 Hs0; rewrite Hmb7; destruct (lk_empty_ph _ _ _ _ _ _ Hlk k0 s0 Hk0 Hs0) as (mb & Emb & M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8);
          exists mb; split_and; try assumption; intros p' Ep'; destruct (M8 p' Ep') as (X1 & X2 & X3 & X4 & X5);
          split_and; try assumption; intros x Hx; unfold knows_readers.
        + rewrite (proj2 (Hsl7_other (cld_slot cp k0 x) ltac:(intros x0 Hx0; apply in_map_iff in Hx0 as ([sc0 x0'] & <- & Hin0); exact (proj1 (proj2 (Hbulk_disj x0' (proj2 (proj1 (Forall_forall _ _) Hfw _ Hin0)))) k0 s0 x Hk0 Hs0 Hx)))).
          apply X4; exact Hx.
        + rewrite (proj2 (Hsl7_other (cld_slot cp (1 - k0) x) ltac:(intros x0 Hx0; apply in_map_iff in Hx0 as ([sc0 x0'] & <- & Hin0); exact (proj1 (proj2 (Hbulk_disj x0' (proj2 (proj1 (Forall_forall _ _) Hfw _ Hin0)))) (1 - k0) s0 x ltac:(lia) Hs0 Hx)))).
          apply X5; exact Hx.
      - intros k0 s0 Hk0 Hs0; pose proof (lk_prod_know _ _ _ _ _ _ Hlk k0 s0 Hk0 Hs0); pose proof (Hle_kl7 (cld_prod cp k0) (FPhase (cld_mempty cp k0 s0))); lia.
      - intros k0 c0 s0 Hk0 Hc0 Hs0; destruct (lk_cons_know _ _ _ _ _ _ Hlk k0 c0 s0 Hk0 Hc0 Hs0) as [C1 C2]; split;
          [eapply Nat.le_trans; [exact C1 | apply Hle_ka7]
          |intros p' Hp'; destruct (C2 p' Hp') as [D1 D2]; split; (eapply Nat.le_trans; [|apply Hle_ka7]); assumption].
      - intros k0 s0 x Hk0 Hs0 Hx; cbv zeta; destruct (lk_stage _ _ _ _ _ _ Hlk k0 s0 x Hk0 Hs0 Hx) as [Hrf Hrest].
        destruct (Hsl7_other (cld_slot cp k0 x) ltac:(intros x0 Hx0; apply in_map_iff in Hx0 as ([sc0 x0'] & <- & Hin0); exact (proj1 (proj2 (Hbulk_disj x0' (proj2 (proj1 (Forall_forall _ _) Hfw _ Hin0)))) k0 s0 x Hk0 Hs0 Hx))) as [Sw Sr].
        split; [exact (eq_trans (Hrf2_stg k0 s0 x Hk0 Hs0 Hx) Hrf)|]; rewrite Sw, Sr; destruct (rev_of (cld_R cp) g s0) as [|p0]; [exact Hrest|];
          destruct Hrest as [Hw Hrd0]; split; [exact Hw|];
          intros rr re Hin; destruct (Hrd0 rr re Hin) as (c0 & Hc0 & -> & Hle); exists c0; split_and; try assumption; try reflexivity;
          destruct (Nat.eqb_spec (cld_role cp k0 c0) r) as [Heq | Hne0]; [rewrite Heq in *; lia | rewrite Hown7_o by exact Hne0; lia].
      - intros k0 c0 Hk0 Hc0; cbv zeta; destruct (lk_queues _ _ _ _ _ _ Hlk k0 c0 Hk0 Hc0) as (Q1 & Q2 & Q3 & Q4);
          assert (Hsq_all : same_queues st st7) by (eapply same_queues_trans; [exact Hsq1 | eapply same_queues_trans; [exact Hsq2 | eapply same_queues_trans; [exact Hsq3 | eapply same_queues_trans; [exact Hsq6 | exact Hsq7]]]]);
          destruct (Hsq_all (cld_role cp k0 c0)) as (S1 & S2 & S3 & S4); rewrite <- S1, <- S2, <- S3, <- S4; split_and; assumption.
      - intros k0 c0 x Hk0 Hc0 Hx; cbv zeta.
        destruct (in_dec Nat.eq_dec x (map snd writes)) as [Hxw | Hxnw];
          [destruct (andb (k0 =? k) (c0 =? c)) eqn:Ekc|].
        + apply andb_prop in Ekc as [Ek Ec]; apply Nat.eqb_eq in Ek, Ec; subst k0 c0; fold r.
          destruct (Hsl7_in x Hxw) as [(e & Hw7 & He7) Hr7]; rewrite Hw7; split; [split; [reflexivity | lia] | intros q0 e0 Hin; destruct (Hr7 q0 e0 Hin) as [-> Hle]; split; [reflexivity | lia]].
        + assert (Hne_w : forall x0, In x0 (map snd writes) -> cld_slot cp k0 x <> cld_slot cp k x0).
          { intros x0 Hx0; apply in_map_iff in Hx0 as ([sc0 x0'] & <- & Hin0); pose proof (proj2 (proj1 (Forall_forall _ _) Hfw _ Hin0)) as Hx0_b.
            destruct Hx as [Hb | Hc']; [|exact (proj1 (proj2 (proj2 (Hbulk_disj x0' Hx0_b))) k0 c0 x Hk0 Hc0 Hc')].
            apply (proj2 (proj2 (proj2 (Hbulk_disj x0' Hx0_b))) k0 c0 x Hk0 Hc0); [|exact Hb].
            apply andb_false_iff in Ekc; destruct Ekc as [Ek | Ec]; [left; apply Nat.eqb_neq; exact Ek | right; apply Nat.eqb_neq; exact Ec]. }
          destruct (Hsl7_other (cld_slot cp k0 x) Hne_w) as [Sw Sr]; rewrite Sw, Sr;
            destruct (lk_priv_owner _ _ _ _ _ _ Hlk k0 c0 x Hk0 Hc0 Hx) as [Pw Pr]; split;
            [destruct (sl_writer (es_slots st (cld_slot cp k0 x))) as [[q0 e0]|]; [destruct Pw as [-> Hle]; split; [reflexivity|]; destruct (Nat.eqb_spec (cld_role cp k0 c0) r) as [Heq | Hne1]; [rewrite Heq in *; lia | rewrite Hown7_o by exact Hne1; lia] | exact I]
            |intros q0 e0 Hin; destruct (Pr q0 e0 Hin) as [-> Hle]; split; [reflexivity|]; destruct (Nat.eqb_spec (cld_role cp k0 c0) r) as [Heq | Hne1]; [rewrite Heq in *; lia | rewrite Hown7_o by exact Hne1; lia]].
        + assert (Hne_w : forall x0, In x0 (map snd writes) -> cld_slot cp k0 x <> cld_slot cp k x0).
          { intros x0 Hx0 Heq; apply in_map_iff in Hx0 as ([sc0 x0'] & <- & Hin0); pose proof (proj2 (proj1 (Forall_forall _ _) Hfw _ Hin0)) as Hx0_b.
            assert (Hx_lt : x < cld_S cp) by (destruct Hx as [Hb | Hc']; [destruct (cld_Hbulk_ok cp Hwf c0 Hc0) as (_ & Hf & _); exact (proj1 (Forall_forall _ _) Hf x Hb) | destruct (cld_Hcarry_ok cp Hwf c0 Hc0) as (_ & Hf & _); exact (proj1 (Forall_forall _ _) Hf x Hc')]).
            destruct (cld_slot_inj_k k0 x k x0' Hk0 Hk Hx_lt (proj1 (Hbulk_disj x0' Hx0_b)) Heq) as [_ ->]; apply Hxnw; apply in_map_iff; exists (sc0, x0'); split; [reflexivity | exact Hin0]. }
          destruct (Hsl7_other (cld_slot cp k0 x) Hne_w) as [Sw Sr]; rewrite Sw, Sr;
            destruct (lk_priv_owner _ _ _ _ _ _ Hlk k0 c0 x Hk0 Hc0 Hx) as [Pw Pr]; split;
            [destruct (sl_writer (es_slots st (cld_slot cp k0 x))) as [[q0 e0]|]; [destruct Pw as [-> Hle]; split; [reflexivity|]; destruct (Nat.eqb_spec (cld_role cp k0 c0) r) as [Heq | Hne1]; [rewrite Heq in *; lia | rewrite Hown7_o by exact Hne1; lia] | exact I]
            |intros q0 e0 Hin; destruct (Pr q0 e0 Hin) as [-> Hle]; split; [reflexivity|]; destruct (Nat.eqb_spec (cld_role cp k0 c0) r) as [Heq | Hne1]; [rewrite Heq in *; lia | rewrite Hown7_o by exact Hne1; lia]].
      - intros k0 c0 x Hk0 Hc0 Hx.
        destruct (andb (k0 =? k) (c0 =? c)) eqn:Ekc.
        + apply andb_prop in Ekc as [Ek Ec]; apply Nat.eqb_eq in Ek, Ec; subst k0 c0; fold r.
          destruct (in_dec Nat.eq_dec x (map snd writes)) as [Hxw | Hxnw].
          * destruct (Hsl7_in x Hxw) as [(e & Hw7 & He7) Hr7]; split;
              [unfold knows_writer, role_env; rewrite Hnr7, Hw7, (proj2 (Nat.eqb_neq r (2 * n)) ltac:(lia)); unfold knows; apply Nat.leb_le; lia
              |unfold knows_readers; apply forallb_forall; intros [q0 e0] Hin; cbn [fst snd]; destruct (Hr7 q0 e0 Hin) as [-> Hle]; unfold knows; apply Nat.leb_le; lia].
          * assert (Hne_w : forall x0, In x0 (map snd writes) -> cld_slot cp k x <> cld_slot cp k x0).
            { intros x0 Hx0 Heq; apply in_map_iff in Hx0 as ([sc0 x0'] & <- & Hin0); destruct (cld_slot_inj_k k x k x0' Hk Hk (proj1 (Hbulk_disj x Hx)) (proj1 (Hbulk_disj x0' (proj2 (proj1 (Forall_forall _ _) Hfw _ Hin0)))) Heq) as [_ ->]; apply Hxnw; apply in_map_iff; exists (sc0, x0'); split; [reflexivity | exact Hin0]. }
            destruct (Hsl7_other (cld_slot cp k x) Hne_w) as [Sw Sr];
              destruct (lk_priv_owner _ _ _ _ _ _ Hlk k c x Hk Hc (or_introl Hx)) as [Pw Pr]; fold r in Pw, Pr; split;
              [unfold knows_writer, role_env; rewrite Hnr7, Sw; destruct (sl_writer (es_slots st (cld_slot cp k x))) as [[q0 e0]|]; [|reflexivity];
               destruct Pw as [-> Hle]; rewrite (proj2 (Nat.eqb_neq r (2 * n)) ltac:(lia)); unfold knows; apply Nat.leb_le; lia
              |unfold knows_readers; rewrite Sr; apply forallb_forall; intros [q0 e0] Hin; cbn [fst snd]; destruct (Pr q0 e0 Hin) as [-> Hle]; unfold knows; apply Nat.leb_le; lia].
        + assert (Hne_w : forall x0, In x0 (map snd writes) -> cld_slot cp k0 x <> cld_slot cp k x0).
          { intros x0 Hx0; apply in_map_iff in Hx0 as ([sc0 x0'] & <- & Hin0); apply (proj2 (proj2 (proj2 (Hbulk_disj x0' (proj2 (proj1 (Forall_forall _ _) Hfw _ Hin0))))) k0 c0 x Hk0 Hc0); [|exact Hx].
            apply andb_false_iff in Ekc; destruct Ekc as [Ek | Ec]; [left; apply Nat.eqb_neq; exact Ek | right; apply Nat.eqb_neq; exact Ec]. }
          destruct (Hsl7_other (cld_slot cp k0 x) Hne_w) as [Sw Sr];
            destruct (lk_bulk_clean _ _ _ _ _ _ Hlk k0 c0 x Hk0 Hc0 Hx) as [Hw Hr];
            destruct (lk_priv_owner _ _ _ _ _ _ Hlk k0 c0 x Hk0 Hc0 (or_introl Hx)) as [Pw _]; split;
            [unfold knows_writer, role_env in *; rewrite Hnr7, Sw; rewrite (proj1 (lk_meta _ _ _ _ _ _ Hlk)) in Hw;
             destruct (sl_writer (es_slots st (cld_slot cp k0 x))) as [[q0 e0]|]; [|reflexivity];
             destruct Pw as [-> _]; fold n in Hw |- *; rewrite (proj2 (Nat.eqb_neq (cld_role cp k0 c0) (2 * n)) ltac:(unfold cld_role, n, cld_n_roles_cta; destruct k0 as [|[|?]]; lia)) in Hw |- *;
             eapply knows_mono; [apply Hle_ka7 | exact Hw]
            |unfold knows_readers; rewrite Sr; eapply (knows_readers_mono st); [apply Hle_ka7 | exact Hr]].
      - intros k0 c0 x Hk0 Hc0 Hx Hcl; unfold clean' in Hcl.
        assert (Hne_w : forall x0, In x0 (map snd writes) -> cld_slot cp k0 x <> cld_slot cp k x0).
        { intros x0 Hx0; apply in_map_iff in Hx0 as ([sc0 x0'] & <- & Hin0);
            exact (proj1 (proj2 (proj2 (Hbulk_disj x0' (proj2 (proj1 (Forall_forall _ _) Hfw _ Hin0))))) k0 c0 x Hk0 Hc0 Hx). }
        destruct (Hsl7_other (cld_slot cp k0 x) Hne_w) as [Sw Sr].
        destruct (andb (k0 =? k) (c0 =? c)) eqn:Ekc.
        + apply andb_prop in Ekc as [Ek Ec]; apply Nat.eqb_eq in Ek, Ec; subst k0 c0; fold r.
          destruct (lk_priv_owner _ _ _ _ _ _ Hlk k c x Hk Hc (or_intror Hx)) as [Pw Pr]; fold r in Pw, Pr; split;
            [unfold knows_writer, role_env; rewrite Hnr7, Sw; destruct (sl_writer (es_slots st (cld_slot cp k x))) as [[q0 e0]|]; [|reflexivity];
             destruct Pw as [-> Hle]; rewrite (proj2 (Nat.eqb_neq r (2 * n)) ltac:(lia)); unfold knows; apply Nat.leb_le; lia
            |unfold knows_readers; rewrite Sr; apply forallb_forall; intros [q0 e0] Hin; cbn [fst snd]; destruct (Pr q0 e0 Hin) as [-> Hle]; unfold knows; apply Nat.leb_le; lia].
        + destruct (lk_carry_clean _ _ _ _ _ _ Hlk k0 c0 x Hk0 Hc0 Hx Hcl) as [Hw Hr];
            destruct (lk_priv_owner _ _ _ _ _ _ Hlk k0 c0 x Hk0 Hc0 (or_intror Hx)) as [Pw _]; split;
            [unfold knows_writer, role_env in *; rewrite Hnr7, Sw; rewrite (proj1 (lk_meta _ _ _ _ _ _ Hlk)) in Hw;
             destruct (sl_writer (es_slots st (cld_slot cp k0 x))) as [[q0 e0]|]; [|reflexivity];
             destruct Pw as [-> _]; fold n in Hw |- *; rewrite (proj2 (Nat.eqb_neq (cld_role cp k0 c0) (2 * n)) ltac:(unfold cld_role, n, cld_n_roles_cta; destruct k0 as [|[|?]]; lia)) in Hw |- *;
             eapply knows_mono; [apply Hle_ka7 | exact Hw]
            |unfold knows_readers; rewrite Sr; eapply (knows_readers_mono st); [apply Hle_ka7 | exact Hr]]. }
    destruct (cksched_sc_list_lock r post_sc g true clean' st7 ks7 p7 tail Hnext7 Hlk7 Hpost Hp7_r)
      as (tr8 & st8 & p8 & Hck8 & Hinv8 & Hlk8 & Hp8).
    assert (Hp8_eq : forall q0, p8 q0 = set_prog p r tail q0).
    { intro q0; rewrite Hp8; unfold set_prog; destruct (Nat.eqb_spec q0 r) as [-> | Hneq]; [reflexivity|].
      unfold p7, pass_barrier; cbn [nat_in_list existsb]; rewrite (proj2 (Nat.eqb_neq _ _) Hneq), orb_false_r;
        unfold p6, p5, p4, p3, pass_barrier, p2, set_prog; cbn [nat_in_list existsb];
        rewrite (proj2 (Nat.eqb_neq _ _) Hneq), orb_false_r, Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hneq); reflexivity. }
    eexists; exists st8, ks7, p8; split_and; try assumption.
    eapply cksched_trans; [exact Hck1|];
      eapply cksched_trans; [exact (cksched_one st1 ks p1 af st2 p2 Hrd2 Hs2 eq_refl)|];
      eapply cksched_trans; [exact (cksched_one st2 ks2 p2 ab1 st3 p3 Hrd3 Hs3 eq_refl)|];
      eapply cksched_trans; [exact (cksched_one st3 ks3 p3 abi st4 p4 Hrd4 Hs4 Hnm4)|];
      eapply cksched_trans; [exact (cksched_one st4 ks3 p4 abc st5 p5 Hrd5 Hs5 eq_refl)|];
      eapply cksched_trans; [exact (cksched_one st5 ks3 p5 abw st6 p6 Hrd6 Hs6 eq_refl)|];
      eapply cksched_trans; [exact (cksched_one st6 ks3 p6 ab1 st7 p7 Hrd7 Hs7 eq_refl)|]; exact Hck8.
  Qed.

  (** ** 3. Epilogue Items & All-Consumers Epilogue *)

  Lemma cksched_epi_item : forall k c g written clean it st ks p tail,
    k < 2 -> c < cld_n_cons cp ->
    cld_epi_item_ok cp k c written it ->
    cld_epi_item_clean (clean k c) it ->
    cld_inv cp P st p ->
    lock_k_inv cp g true clean st ks ->
    p (cld_role cp k c) = cld_epi_item_acts cp k c it ++ tail ->
    let clean' := fun k1 c1 x => if (k1 =? k) && (c1 =? c) then cld_epi_step_clean (clean k c) it x else clean k1 c1 x in
    exists tr st' ks' p',
      cksched st ks p tr st' ks' p' /\
      cld_inv cp P st' p' /\
      lock_k_inv cp g true clean' st' ks' /\
      (forall q0, p' q0 = set_prog p (cld_role cp k c) tail q0).
  Proof.
    intros k c g written clean it st ks p tail Hk Hc Hok Hcl Hinv Hlk Hpr clean'.
    assert (Hlk_clean_ext : forall (c1 c2 : nat -> nat -> slot_id -> bool) st0 ks0,
      (forall k0 c0 x, c1 k0 c0 x = c2 k0 c0 x) -> lock_k_inv cp g true c1 st0 ks0 -> lock_k_inv cp g true c2 st0 ks0).
    { intros c1 c2 st0 ks0 Hext H; constructor;
        try exact (lk_ks_ok _ _ _ _ _ _ H); try exact (lk_meta _ _ _ _ _ _ H);
        try exact (lk_env_bound _ _ _ _ _ _ H); try exact (lk_inits _ _ _ _ _ _ H);
        try exact (lk_all_mbar _ _ _ _ _ _ H); try exact (lk_full_ph _ _ _ _ _ _ H);
        try exact (lk_empty_ph _ _ _ _ _ _ H); try exact (lk_prod_know _ _ _ _ _ _ H);
        try exact (lk_cons_know _ _ _ _ _ _ H); try exact (lk_stage _ _ _ _ _ _ H);
        try exact (lk_queues _ _ _ _ _ _ H); try exact (lk_priv_owner _ _ _ _ _ _ H);
        try exact (lk_bulk_clean _ _ _ _ _ _ H).
      intros k0 c0 x Hk0 Hc0 Hx Hc2; apply (lk_carry_clean _ _ _ _ _ _ H k0 c0 x Hk0 Hc0 Hx); rewrite Hext; exact Hc2. }
    destruct it as [acts | writes post_sc | s pre post | s pre mid post | s pre post |]; cbn [cld_epi_item_acts cld_epi_item_ok cld_epi_item_clean cld_epi_step_clean] in *.
    - destruct (cksched_sc_list_lock (cld_role cp k c) acts g true clean st ks p tail Hinv Hlk Hok Hpr) as (tr & st' & p' & Hck & Hinv' & Hlk' & Hp').
      exists tr, st', ks, p'; split_and; try assumption.
      eapply Hlk_clean_ext; [|exact Hlk']; intros k0 c0 x; unfold clean'; destruct (Nat.eqb_spec k0 k) as [-> | _]; [destruct (Nat.eqb_spec c0 c) as [-> | _]; reflexivity | reflexivity].
    - destruct Hok as (Hwne & Hndw & Hfw & Hpost).
      exact (cksched_epi_bulk k c g writes post_sc clean st ks p tail Hk Hc Hwne Hndw Hfw Hpost Hinv Hlk Hpr).
    - destruct Hok as (Hs & Hpre & Hpost); rewrite <- !app_assoc in Hpr.
      destruct (cksched_sc_list_lock (cld_role cp k c) pre g true clean st ks p (ActGenericWrite (cld_role cp k c) (cld_slot cp k s) :: post ++ tail) Hinv Hlk Hpre Hpr)
        as (tr1 & st1 & p1 & Hck1 & Hinv1 & Hlk1 & Hp1).
      destruct (cksched_carry_write_one k c g s clean st1 ks p1 (post ++ tail) Hk Hc Hs Hcl Hinv1 Hlk1 ltac:(rewrite Hp1; unfold set_prog; rewrite Nat.eqb_refl; reflexivity))
        as (tr2 & st2 & p2 & Hck2 & Hinv2 & Hlk2 & Hp2).
      destruct (cksched_sc_list_lock (cld_role cp k c) post g true _ st2 ks p2 tail Hinv2 Hlk2 Hpost ltac:(rewrite Hp2; unfold set_prog; rewrite Nat.eqb_refl; reflexivity))
        as (tr3 & st3 & p3 & Hck3 & Hinv3 & Hlk3 & Hp3).
      exists (tr1 ++ tr2 ++ tr3), st3, ks, p3; split_and; try assumption.
      + eapply cksched_trans; [exact Hck1 | eapply cksched_trans; [exact Hck2 | exact Hck3]].
      + eapply Hlk_clean_ext; [|exact Hlk3]; intros k0 c0 x; unfold clean'; destruct (Nat.eqb_spec k0 k) as [-> | _], (Nat.eqb_spec c0 c) as [-> | _]; cbn [andb]; [destruct (x =? s); reflexivity | reflexivity | reflexivity | reflexivity].
      + intro q0; rewrite Hp3; unfold set_prog; destruct (Nat.eqb_spec q0 (cld_role cp k c)) as [-> | Hneq]; [reflexivity|].
        rewrite Hp2; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hneq), Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hneq); reflexivity.
    - contradiction.
    - destruct Hok as (Hs & _ & Hpre & Hpost); rewrite <- !app_assoc in Hpr.
      destruct (cksched_sc_list_lock (cld_role cp k c) pre g true clean st ks p (ActGenericRead (cld_role cp k c) (cld_slot cp k s) :: post ++ tail) Hinv Hlk Hpre Hpr)
        as (tr1 & st1 & p1 & Hck1 & Hinv1 & Hlk1 & Hp1).
      destruct (cksched_carry_read_one k c g s clean st1 ks p1 (post ++ tail) Hk Hc Hs Hcl Hinv1 Hlk1 ltac:(rewrite Hp1; unfold set_prog; rewrite Nat.eqb_refl; reflexivity))
        as (tr2 & st2 & p2 & Hck2 & Hinv2 & Hlk2 & Hp2).
      destruct (cksched_sc_list_lock (cld_role cp k c) post g true _ st2 ks p2 tail Hinv2 Hlk2 Hpost ltac:(rewrite Hp2; unfold set_prog; rewrite Nat.eqb_refl; reflexivity))
        as (tr3 & st3 & p3 & Hck3 & Hinv3 & Hlk3 & Hp3).
      exists (tr1 ++ tr2 ++ tr3), st3, ks, p3; split_and; try assumption.
      + eapply cksched_trans; [exact Hck1 | eapply cksched_trans; [exact Hck2 | exact Hck3]].
      + eapply Hlk_clean_ext; [|exact Hlk3]; intros k0 c0 x; unfold clean'; destruct (Nat.eqb_spec k0 k) as [-> | _], (Nat.eqb_spec c0 c) as [-> | _]; cbn [andb]; [destruct (x =? s); reflexivity | reflexivity | reflexivity | reflexivity].
      + intro q0; rewrite Hp3; unfold set_prog; destruct (Nat.eqb_spec q0 (cld_role cp k c)) as [-> | Hneq]; [reflexivity|].
        rewrite Hp2; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hneq), Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hneq); reflexivity.
    - destruct (cksched_cons_bar_one k c g clean st ks p tail Hk Hc Hinv Hlk Hpr) as (tr & st' & ks' & p' & Hck & Hinv' & Hlk' & Hp' & _).
      exists tr, st', ks', p'; split_and; assumption.
  Qed.

  Lemma cksched_epi_items : forall k c g its written clean st ks p tail,
    k < 2 -> c < cld_n_cons cp ->
    cld_epi_items_ok cp k c written its ->
    cld_epi_items_clean (clean k c) its ->
    cld_inv cp P st p ->
    lock_k_inv cp g true clean st ks ->
    p (cld_role cp k c) = flat_map (cld_epi_item_acts cp k c) its ++ tail ->
    let clean' := fun k1 c1 x => if (k1 =? k) && (c1 =? c) then cld_epi_items_after_clean (clean k c) its x else clean k1 c1 x in
    exists tr st' ks' p',
      cksched st ks p tr st' ks' p' /\
      cld_inv cp P st' p' /\
      lock_k_inv cp g true clean' st' ks' /\
      (forall q0, p' q0 = set_prog p (cld_role cp k c) tail q0).
  Proof.
    intros k c g its; induction its as [|it rest IH]; intros written clean st ks p tail Hk Hc Hok Hcl Hinv Hlk Hpr.
    - exists [], st, ks, p; split_and; try assumption; [apply CksNil | | intro q0; unfold set_prog; destruct (Nat.eqb_spec q0 (cld_role cp k c)) as [-> | _]; [exact Hpr | reflexivity]].
      constructor; try exact (lk_ks_ok _ _ _ _ _ _ Hlk); try exact (lk_meta _ _ _ _ _ _ Hlk);
        try exact (lk_env_bound _ _ _ _ _ _ Hlk); try exact (lk_inits _ _ _ _ _ _ Hlk);
        try exact (lk_all_mbar _ _ _ _ _ _ Hlk); try exact (lk_full_ph _ _ _ _ _ _ Hlk);
        try exact (lk_empty_ph _ _ _ _ _ _ Hlk); try exact (lk_prod_know _ _ _ _ _ _ Hlk);
        try exact (lk_cons_know _ _ _ _ _ _ Hlk); try exact (lk_stage _ _ _ _ _ _ Hlk);
        try exact (lk_queues _ _ _ _ _ _ Hlk); try exact (lk_priv_owner _ _ _ _ _ _ Hlk);
        try exact (lk_bulk_clean _ _ _ _ _ _ Hlk).
      intros k0 c0 x Hk0 Hc0 Hx Hc2; apply (lk_carry_clean _ _ _ _ _ _ Hlk k0 c0 x Hk0 Hc0 Hx);
        destruct (Nat.eqb_spec k0 k) as [-> | _]; [destruct (Nat.eqb_spec c0 c) as [-> | _]; exact Hc2 | exact Hc2].
    - destruct Hok as [Hok1 Hok_r]; destruct Hcl as [Hcl1 Hcl_r].
      cbn [flat_map cld_epi_items_after_clean] in *; rewrite <- app_assoc in Hpr.
      destruct (cksched_epi_item k c g written clean it st ks p (flat_map (cld_epi_item_acts cp k c) rest ++ tail) Hk Hc Hok1 Hcl1 Hinv Hlk Hpr)
        as (tr1 & st1 & ks1 & p1 & Hck1 & Hinv1 & Hlk1 & Hp1).
      set (clean1 := fun k1 c1 x => if (k1 =? k) && (c1 =? c) then cld_epi_step_clean (clean k c) it x else clean k1 c1 x) in *.
      assert (Hcl_r1 : cld_epi_items_clean (clean1 k c) rest).
      { unfold clean1; rewrite !Nat.eqb_refl; exact Hcl_r. }
      destruct (IH (cld_epi_step_written written it) clean1 st1 ks1 p1 tail Hk Hc Hok_r Hcl_r1 Hinv1 Hlk1
                  ltac:(rewrite Hp1; unfold set_prog; rewrite Nat.eqb_refl; reflexivity))
        as (tr2 & st2 & ks2 & p2 & Hck2 & Hinv2 & Hlk2 & Hp2).
      exists (tr1 ++ tr2), st2, ks2, p2; split_and; try assumption.
      + eapply cksched_trans; [exact Hck1 | exact Hck2].
      + constructor; try exact (lk_ks_ok _ _ _ _ _ _ Hlk2); try exact (lk_meta _ _ _ _ _ _ Hlk2);
          try exact (lk_env_bound _ _ _ _ _ _ Hlk2); try exact (lk_inits _ _ _ _ _ _ Hlk2);
          try exact (lk_all_mbar _ _ _ _ _ _ Hlk2); try exact (lk_full_ph _ _ _ _ _ _ Hlk2);
          try exact (lk_empty_ph _ _ _ _ _ _ Hlk2); try exact (lk_prod_know _ _ _ _ _ _ Hlk2);
          try exact (lk_cons_know _ _ _ _ _ _ Hlk2); try exact (lk_stage _ _ _ _ _ _ Hlk2);
          try exact (lk_queues _ _ _ _ _ _ Hlk2); try exact (lk_priv_owner _ _ _ _ _ _ Hlk2);
          try exact (lk_bulk_clean _ _ _ _ _ _ Hlk2).
        intros k0 c0 x Hk0 Hc0 Hx Hc2; apply (lk_carry_clean _ _ _ _ _ _ Hlk2 k0 c0 x Hk0 Hc0 Hx).
        unfold clean1; destruct (k0 =? k) eqn:Ek, (c0 =? c) eqn:Ec; cbn [andb] in *;
          [rewrite !Nat.eqb_refl; exact Hc2 | exact Hc2 | exact Hc2 | exact Hc2].
      + intro q0; rewrite Hp2; unfold set_prog; destruct (Nat.eqb_spec q0 (cld_role cp k c)) as [-> | Hneq]; [reflexivity|].
        rewrite Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hneq); reflexivity.
  Qed.

  (** ** 4. Chunks Loop, Tile Loop, Closing Sync, and Top-Level Soundness *)

  (** Quick helper: [cksched] never modifies [p r0] for [2 * n <= r0]. *)
  Lemma cksched_preserves_high : forall st0 ks0 p0 tr st1 ks1 p1,
    es_n_roles st0 = 2 * n ->
    cksched st0 ks0 p0 tr st1 ks1 p1 ->
    es_n_roles st1 = 2 * n /\ forall r0, 2 * n <= r0 -> p1 r0 = p0 r0.
  Proof.
    intros st0 ks0 p0 tr st1 ks1 p1 Hnr Hck; induction Hck as [st ks p | st ks p a st1 p1 tr st2 ks2 p2 Hrd Hs Hnm Hrest IH]; [split; [exact Hnr | reflexivity]|].
    assert (Hnr1 : es_n_roles st1 = 2 * n) by (rewrite <- Hnr; exact (proj1 (epoch_step_shape st a st1 Hs))).
    destruct (IH Hnr1) as [Hnr2 Hhi2]; split; [exact Hnr2|]; intros r0 Hr0; rewrite Hhi2 by exact Hr0.
    inversion Hrd; subst.
    - unfold set_prog; destruct (Nat.eqb_spec r0 r) as [-> | _]; [|reflexivity].
      exfalso; unfold epoch_step in Hs; destruct (act_wf st a) eqn:Ewf; [|discriminate];
        destruct a; cbn [act_role] in *; try discriminate; injection H0 as <-;
        unfold act_wf, act_shape_ok, role_ok in Ewf; rewrite Hnr in Ewf;
        repeat match goal with H : (_ && _) = true |- _ => apply andb_prop in H as [? ?] end;
        match goal with H : (_ <? 2 * n) = true |- _ => apply Nat.ltb_lt in H; lia end.
    - unfold pass_barrier; destruct (nat_in_list r0 ps) eqn:Ein; [|reflexivity].
      exfalso; apply nat_in_list_true_iff in Ein; unfold epoch_step in Hs; destruct (act_wf st _) eqn:Ewf; [|discriminate];
        unfold act_wf, act_shape_ok, role_ok in Ewf; rewrite Hnr in Ewf;
        repeat match goal with H : (_ && _) = true |- _ => apply andb_prop in H as [? ?] end;
        match goal with H : forallb (fun q => q <? 2 * n) ps = true |- _ =>
          pose proof (proj1 (forallb_forall _ _) H r0 Ein) as Hlt; apply Nat.ltb_lt in Hlt; lia end.
    - unfold pass_barrier; destruct (nat_in_list r0 ps) eqn:Ein; [|reflexivity].
      exfalso; apply nat_in_list_true_iff in Ein; unfold epoch_step in Hs; destruct (act_wf st _) eqn:Ewf; [|discriminate];
        unfold act_wf, act_shape_ok, role_ok in Ewf; rewrite Hnr in Ewf;
        repeat match goal with H : (_ && _) = true |- _ => apply andb_prop in H as [? ?] end;
        match goal with H : forallb (fun q => q <? 2 * n) ps = true |- _ =>
          pose proof (proj1 (forallb_forall _ _) H r0 Ein) as Hlt; apply Nat.ltb_lt in Hlt; lia end.
    - reflexivity.
  Qed.

  Lemma cksched_chunks : forall t ck_start cnt clean st ks p tail_p tail_c,
    t < T -> ck_start + cnt = C -> 1 <= cnt ->
    let g0 := t * C + ck_start in
    cld_inv cp P st p ->
    lock_k_inv cp g0 (ck_start =? 0) clean st ks ->
    (forall k0, k0 < 2 -> p (cld_prod cp k0) = flat_map (fun ck => cld_prod_chunk_acts cp P k0 t ck) (seq ck_start cnt) ++ tail_p k0) ->
    (forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp -> p (cld_role cp k0 c0) = flat_map (fun ck => cld_cons_chunk_acts cp P k0 c0 t ck) (seq ck_start cnt) ++ tail_c k0 c0) ->
    exists tr st' ks' p',
      cksched st ks p tr st' ks' p' /\
      cld_inv cp P st' p' /\
      lock_k_inv cp ((S t) * C) true clean st' ks' /\
      (forall k0, k0 < 2 -> p' (cld_prod cp k0) = tail_p k0) /\
      (forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp -> p' (cld_role cp k0 c0) = tail_c k0 c0) /\
      (forall r0, 2 * n <= r0 -> p' r0 = p r0).
  Proof.
    intros t ck_start cnt; revert ck_start; induction cnt as [|cnt' IH]; intros ck_start clean st ks p tail_p tail_c Ht Hsum Hpos g0 Hinv Hlk Hpp Hpc; [lia|].
    assert (Hck_lt : ck_start < C) by lia.
    set (tp1 := fun k0 => flat_map (fun ck => cld_prod_chunk_acts cp P k0 t ck) (seq (S ck_start) cnt') ++ tail_p k0).
    set (tc1 := fun k0 c0 => flat_map (fun ck => cld_cons_chunk_acts cp P k0 c0 t ck) (seq (S ck_start) cnt') ++ tail_c k0 c0).
    destruct (cksched_chunk cp P Hwf Hpok t ck_start clean st ks p tp1 tc1 Ht Hck_lt Hinv Hlk
                ltac:(intros k0 Hk0; rewrite Hpp by exact Hk0; cbn [seq flat_map]; rewrite <- app_assoc; reflexivity)
                ltac:(intros k0 c0 Hk0 Hc0; rewrite Hpc by assumption; cbn [seq flat_map]; rewrite <- app_assoc; reflexivity))
      as (tr1 & st1 & ks1 & p1 & Hck1 & Hinv1 & Hlk1 & Hpp1 & Hpc1).
    assert (Hhi1 : forall r0, 2 * n <= r0 -> p1 r0 = p r0) by (exact (proj2 (cksched_preserves_high _ _ _ _ _ _ _ (proj1 (lk_meta _ _ _ _ _ _ Hlk)) Hck1))).
    destruct cnt' as [|cnt''].
    - assert (Hlast : ck_start = C - 1) by lia.
      replace (ck_start =? cldp_C P - 1) with true in Hlk1 by (symmetry; apply Nat.eqb_eq; exact Hlast).
      replace (S (t * cldp_C P + ck_start)) with (S t * C) in Hlk1 by (unfold C; lia).
      exists tr1, st1, ks1, p1; split_and; assumption.
    - assert (Hnlast : ck_start <> C - 1) by lia.
      replace (ck_start =? cldp_C P - 1) with false in Hlk1 by (symmetry; apply Nat.eqb_neq; exact Hnlast).
      replace (S (t * cldp_C P + ck_start)) with (t * C + S ck_start) in Hlk1 by (unfold C; lia).
      destruct (IH (S ck_start) clean st1 ks1 p1 tail_p tail_c Ht ltac:(lia) ltac:(lia) Hinv1 Hlk1 Hpp1 Hpc1)
        as (tr2 & st2 & ks2 & p2 & Hck2 & Hinv2 & Hlk2 & Hpp2 & Hpc2 & Hhi2).
      exists (tr1 ++ tr2), st2, ks2, p2; split_and; try assumption;
        [eapply cksched_trans; [exact Hck1 | exact Hck2] | intros r0 Hr0; rewrite Hhi2 by exact Hr0; exact (Hhi1 r0 Hr0)].
  Qed.

  (** Run all consumers' tile epilogues for tile [t]. *)
  Lemma cksched_all_epis : forall t g written clean st ks p tail_p tail_c,
    t < T ->
    (forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp -> cld_epi_items_ok cp k0 c0 (written k0 c0) (cldp_cons_tile_epi P k0 c0 t)) ->
    (forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp -> cld_epi_items_clean (clean k0 c0) (cldp_cons_tile_epi P k0 c0 t)) ->
    cld_inv cp P st p ->
    lock_k_inv cp g true clean st ks ->
    (forall k0, k0 < 2 -> p (cld_prod cp k0) = tail_p k0) ->
    (forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp -> p (cld_role cp k0 c0) = flat_map (cld_epi_item_acts cp k0 c0) (cldp_cons_tile_epi P k0 c0 t) ++ tail_c k0 c0) ->
    let clean' := fun k0 c0 => cld_epi_items_after_clean (clean k0 c0) (cldp_cons_tile_epi P k0 c0 t) in
    exists tr st' ks' p',
      cksched st ks p tr st' ks' p' /\
      cld_inv cp P st' p' /\
      lock_k_inv cp g true clean' st' ks' /\
      (forall k0, k0 < 2 -> p' (cld_prod cp k0) = tail_p k0) /\
      (forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp -> p' (cld_role cp k0 c0) = tail_c k0 c0) /\
      (forall r0, 2 * n <= r0 -> p' r0 = p r0).
  Proof.
    intros t g written clean st ks p tail_p tail_c Ht Hok Hcl Hinv Hlk Hpp Hpc clean'.
    assert (Hrun : forall done todo cl0 st0 ks0 p0,
      NoDup (done ++ todo) ->
      Forall (fun '(k0, c0) => k0 < 2 /\ c0 < cld_n_cons cp) (done ++ todo) ->
      cld_inv cp P st0 p0 ->
      lock_k_inv cp g true cl0 st0 ks0 ->
      (forall k0 c0, In (k0, c0) todo -> (forall x, cl0 k0 c0 x = clean k0 c0 x) /\ p0 (cld_role cp k0 c0) = flat_map (cld_epi_item_acts cp k0 c0) (cldp_cons_tile_epi P k0 c0 t) ++ tail_c k0 c0) ->
      (forall k0 c0, In (k0, c0) done -> (forall x, cl0 k0 c0 x = clean' k0 c0 x) /\ p0 (cld_role cp k0 c0) = tail_c k0 c0) ->
      (forall k0, k0 < 2 -> p0 (cld_prod cp k0) = tail_p k0) ->
      exists tr st1 ks1 p1 cl1,
        cksched st0 ks0 p0 tr st1 ks1 p1 /\
        cld_inv cp P st1 p1 /\
        lock_k_inv cp g true cl1 st1 ks1 /\
        (forall k0 c0, In (k0, c0) (done ++ todo) -> (forall x, cl1 k0 c0 x = clean' k0 c0 x) /\ p1 (cld_role cp k0 c0) = tail_c k0 c0) /\
        (forall k0, k0 < 2 -> p1 (cld_prod cp k0) = tail_p k0) /\
        (forall r0, 2 * n <= r0 -> p1 r0 = p0 r0)).
    { intros done todo; revert done; induction todo as [|[k0 c0] rest IH]; intros done cl0 st0 ks0 p0 Hnd Hfa Hinv0 Hlk0 Htodo Hdone Hpp0.
      - exists [], st0, ks0, p0, cl0; split_and; try assumption; [apply CksNil | intros k1 c1 Hin; rewrite app_nil_r in Hin; exact (Hdone k1 c1 Hin) | reflexivity].
      - assert (Hkc0 : k0 < 2 /\ c0 < cld_n_cons cp) by (exact (proj1 (Forall_forall _ _) Hfa (k0, c0) (in_or_app done ((k0, c0) :: rest) (k0, c0) (or_intror (or_introl eq_refl))))).
        destruct Hkc0 as [Hk0 Hc0].
        destruct (Htodo k0 c0 (or_introl eq_refl)) as [Hcl0 Hp0].
        assert (Hcl_ext_items : forall (a b : slot_id -> bool) its, (forall x, a x = b x) ->
          (cld_epi_items_clean a its <-> cld_epi_items_clean b its) /\
          (forall x, cld_epi_items_after_clean a its x = cld_epi_items_after_clean b its x)).
        { intros a b its; revert a b; induction its as [|it rs IHi]; intros a b Hab; cbn; [split; [tauto | exact Hab]|].
          assert (Hstep_eq : forall x, cld_epi_step_clean a it x = cld_epi_step_clean b it x)
            by (intro x; destruct it as [? | ? ? | s0 ? ? | s0 ? ? ? | s0 ? ? |]; cbn; try exact (Hab x); try reflexivity; destruct (x =? s0); try reflexivity; exact (Hab x)).
          destruct (IHi _ _ Hstep_eq) as [Hiff Hafter]; split; [|exact Hafter].
          destruct it; cbn; rewrite ?Hab; tauto. }
        destruct (cksched_epi_items k0 c0 g (cldp_cons_tile_epi P k0 c0 t) (written k0 c0) cl0 st0 ks0 p0 (tail_c k0 c0)
                    Hk0 Hc0 (Hok k0 c0 Hk0 Hc0) (proj2 (proj1 (Hcl_ext_items _ _ _ Hcl0)) (Hcl k0 c0 Hk0 Hc0)) Hinv0 Hlk0 Hp0)
          as (tr1 & st1 & ks1 & p1 & Hck1 & Hinv1 & Hlk1 & Hp1).
        set (cl1 := fun k1 c1 x => if (k1 =? k0) && (c1 =? c0) then cld_epi_items_after_clean (cl0 k0 c0) (cldp_cons_tile_epi P k0 c0 t) x else cl0 k1 c1 x) in *.
        assert (Hnd' : NoDup ((done ++ [(k0, c0)]) ++ rest)) by (rewrite <- app_assoc; exact Hnd).
        assert (Hfa' : Forall (fun '(k1, c1) => k1 < 2 /\ c1 < cld_n_cons cp) ((done ++ [(k0, c0)]) ++ rest)) by (rewrite <- app_assoc; exact Hfa).
        assert (Hne_in : forall k1 c1, In (k1, c1) done \/ In (k1, c1) rest -> (k1, c1) <> (k0, c0)).
        { intros k1 c1 [Hin | Hin] Heq; inversion Heq; subst; apply NoDup_remove_2 in Hnd; apply Hnd; rewrite in_app_iff; [left | right]; exact Hin. }
        assert (Htodo1 : forall k1 c1, In (k1, c1) rest -> (forall x, cl1 k1 c1 x = clean k1 c1 x) /\ p1 (cld_role cp k1 c1) = flat_map (cld_epi_item_acts cp k1 c1) (cldp_cons_tile_epi P k1 c1 t) ++ tail_c k1 c1).
        { intros k1 c1 Hin; destruct (proj1 (Forall_forall _ _) Hfa (k1, c1) (in_or_app done ((k0, c0) :: rest) (k1, c1) (or_intror (or_intror Hin)))) as [Hk1 Hc1].
          assert (Hne : (k1, c1) <> (k0, c0)) by (apply Hne_in; right; exact Hin).
          assert (Hner : cld_role cp k1 c1 <> cld_role cp k0 c0) by (intro Heq; apply Hne; destruct (cld_role_inj_k k1 c1 k0 c0 Hk1 Hk0 Hc1 Hc0 Heq) as [-> ->]; reflexivity).
          destruct (Htodo k1 c1 (or_intror Hin)) as [Hc1' Hp1']; split;
            [intro x; unfold cl1; destruct (Nat.eqb_spec k1 k0) as [-> | _]; [destruct (Nat.eqb_spec c1 c0) as [-> | _]; [contradiction | exact (Hc1' x)] | exact (Hc1' x)]
            |rewrite Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hner); exact Hp1']. }
        assert (Hdone1 : forall k1 c1, In (k1, c1) (done ++ [(k0, c0)]) -> (forall x, cl1 k1 c1 x = clean' k1 c1 x) /\ p1 (cld_role cp k1 c1) = tail_c k1 c1).
        { intros k1 c1 Hin; apply in_app_iff in Hin as [Hin | [Heq | []]].
          - destruct (proj1 (Forall_forall _ _) Hfa (k1, c1) (in_or_app done ((k0, c0) :: rest) (k1, c1) (or_introl Hin))) as [Hk1 Hc1].
            assert (Hne : (k1, c1) <> (k0, c0)) by (apply Hne_in; left; exact Hin).
            assert (Hner : cld_role cp k1 c1 <> cld_role cp k0 c0) by (intro Heq; apply Hne; destruct (cld_role_inj_k k1 c1 k0 c0 Hk1 Hk0 Hc1 Hc0 Heq) as [-> ->]; reflexivity).
            destruct (Hdone k1 c1 Hin) as [Hc1' Hp1']; split;
              [intro x; unfold cl1; destruct (Nat.eqb_spec k1 k0) as [-> | _]; [destruct (Nat.eqb_spec c1 c0) as [-> | _]; [contradiction | exact (Hc1' x)] | exact (Hc1' x)]
              |rewrite Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hner); exact Hp1'].
          - inversion Heq; subst; split;
              [intro x; unfold cl1, clean'; rewrite !Nat.eqb_refl; exact (proj2 (Hcl_ext_items _ _ _ Hcl0) x)
              |rewrite Hp1; unfold set_prog; rewrite Nat.eqb_refl; reflexivity]. }
        assert (Hpp1 : forall k1, k1 < 2 -> p1 (cld_prod cp k1) = tail_p k1).
        { intros k1 Hk1; rewrite Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod, cld_role, cld_n_roles_cta; destruct k1 as [|[|?]]; destruct k0 as [|[|?]]; lia); apply Hpp0; exact Hk1. }
        destruct (IH (done ++ [(k0, c0)]) cl1 st1 ks1 p1 Hnd' Hfa' Hinv1 Hlk1 Htodo1 Hdone1 Hpp1)
          as (tr2 & st2 & ks2 & p2 & cl2 & Hck2 & Hinv2 & Hlk2 & Hall2 & Hpp2 & Hhi2).
        exists (tr1 ++ tr2), st2, ks2, p2, cl2; split_and; try assumption.
        + eapply cksched_trans; [exact Hck1 | exact Hck2].
        + intros k1 c1 Hin; apply Hall2; rewrite <- app_assoc; exact Hin.
        + intros r0 Hr0; rewrite Hhi2 by exact Hr0; rewrite Hp1; unfold set_prog;
            rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_role, n, cld_n_roles_cta in *; destruct k0 as [|[|?]]; lia); reflexivity. }
    set (all_c := map (fun c0 => (0, c0)) (seq 0 (cld_n_cons cp)) ++ map (fun c0 => (1, c0)) (seq 0 (cld_n_cons cp))).
    assert (Hall_in : forall k0 c0, In (k0, c0) all_c <-> k0 < 2 /\ c0 < cld_n_cons cp).
    { intros k0 c0; unfold all_c; rewrite in_app_iff, !in_map_iff; split;
        [intros [(c1 & Heq & Hin) | (c1 & Heq & Hin)]; inversion Heq; subst; apply in_seq in Hin; lia
        |intros [Hk0 Hc0]; destruct k0 as [|[|?]]; [left | right | lia]; exists c0; split; try reflexivity; apply in_seq; lia]. }
    assert (Hnd_all : NoDup all_c).
    { pose proof (cld_Hcons_lo cp Hwf); pose proof (cld_Hcons_hi cp Hwf); unfold all_c;
        destruct (cld_n_cons cp) as [|[|[|?]]]; try lia; cbn [seq map app];
        repeat constructor; intro Hin; cbn [In] in Hin; intuition discriminate. }
    assert (Hfa_all : Forall (fun '(k0, c0) => k0 < 2 /\ c0 < cld_n_cons cp) ([] ++ all_c))
      by (apply Forall_forall; intros [k0 c0] Hin; apply Hall_in; exact Hin).
    destruct (Hrun [] all_c clean st ks p Hnd_all Hfa_all Hinv Hlk
                (fun k0 c0 Hin => let '(conj Hk0 Hc0) := proj1 (Hall_in k0 c0) Hin in conj (fun _ => eq_refl) (Hpc k0 c0 Hk0 Hc0))
                (fun _ _ Hin => match Hin with end) Hpp)
      as (tr & st' & ks' & p' & cl' & Hck & Hinv' & Hlk' & Hall' & Hpp' & Hhi').
    exists tr, st', ks', p'; split_and; try assumption.
    - constructor; try exact (lk_ks_ok _ _ _ _ _ _ Hlk'); try exact (lk_meta _ _ _ _ _ _ Hlk');
        try exact (lk_env_bound _ _ _ _ _ _ Hlk'); try exact (lk_inits _ _ _ _ _ _ Hlk');
        try exact (lk_all_mbar _ _ _ _ _ _ Hlk'); try exact (lk_full_ph _ _ _ _ _ _ Hlk');
        try exact (lk_empty_ph _ _ _ _ _ _ Hlk'); try exact (lk_prod_know _ _ _ _ _ _ Hlk');
        try exact (lk_cons_know _ _ _ _ _ _ Hlk'); try exact (lk_stage _ _ _ _ _ _ Hlk');
        try exact (lk_queues _ _ _ _ _ _ Hlk'); try exact (lk_priv_owner _ _ _ _ _ _ Hlk');
        try exact (lk_bulk_clean _ _ _ _ _ _ Hlk').
      intros k0 c0 x Hk0 Hc0 Hx Hc2; apply (lk_carry_clean _ _ _ _ _ _ Hlk' k0 c0 x Hk0 Hc0 Hx).
      rewrite (proj1 (Hall' k0 c0 (proj2 (Hall_in k0 c0) (conj Hk0 Hc0))) x); exact Hc2.
    - intros k0 c0 Hk0 Hc0; exact (proj2 (Hall' k0 c0 (proj2 (Hall_in k0 c0) (conj Hk0 Hc0)))).
  Qed.

  (** Run all remaining tiles [t .. T - 1]. *)
  Lemma cksched_tiles : forall t cnt written clean st ks p,
    t + cnt = T ->
    (forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp -> cld_tiles_epi_ok cp k0 c0 (written k0 c0) (cldp_cons_tile_epi P k0 c0) t cnt) ->
    (forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp -> cld_tiles_epi_clean (clean k0 c0) (cldp_cons_tile_epi P k0 c0) t cnt) ->
    cld_inv cp P st p ->
    lock_k_inv cp (t * C) true clean st ks ->
    (forall k0, k0 < 2 -> p (cld_prod cp k0) = prod_from_tile cp P k0 t) ->
    (forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp -> p (cld_role cp k0 c0) = cons_from_tile cp P k0 c0 t) ->
    (forall r0, 2 * n <= r0 -> p r0 = []) ->
    exists tr st' ks' p' clean',
      cksched st ks p tr st' ks' p' /\
      cld_inv cp P st' p' /\
      lock_k_inv cp (T * C) true clean' st' ks' /\
      (forall k0, k0 < 2 -> p' (cld_prod cp k0) = [csync L]) /\
      (forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp -> p' (cld_role cp k0 c0) = [csync L]) /\
      (forall r0, 2 * n <= r0 -> p' r0 = []).
  Proof.
    intros t cnt; revert t; induction cnt as [|cnt' IH]; intros t written clean st ks p Hsum Hok Hcl Hinv Hlk Hpp Hpc Hhi.
    - assert (Ht : t = T) by lia; subst t.
      exists [], st, ks, p, clean; split_and; try assumption; [apply CksNil | |].
      + intros k0 Hk0; rewrite Hpp by exact Hk0; unfold prod_from_tile; fold T; replace (T - T) with 0 by lia; reflexivity.
      + intros k0 c0 Hk0 Hc0; rewrite Hpc by assumption; unfold cons_from_tile; fold T; replace (T - T) with 0 by lia; reflexivity.
    - assert (Ht : t < T) by lia.
      (* 1. Run prod_tile_pre for k = 0, 1 *)
      assert (Hp_pre0 : p (cld_prod cp 0) = cldp_prod_tile_pre P 0 t ++
        flat_map (fun ck => cld_prod_chunk_acts cp P 0 t ck) (seq 0 C) ++ prod_from_tile cp P 0 (S t)).
      { rewrite Hpp by lia; unfold prod_from_tile; fold T C; replace (T - t) with (S (T - S t)) by lia; cbn [seq flat_map]; rewrite <- !app_assoc; reflexivity. }
      destruct (cksched_sc_list_lock (cld_prod cp 0) (cldp_prod_tile_pre P 0 t) (t * C) true clean st ks p _ Hinv Hlk (cldp_Hprod_tile_pre _ _ Hpok 0 t ltac:(lia) Ht) Hp_pre0)
        as (tr_p0 & st_p0 & p_p0 & Hck_p0 & Hinv_p0 & Hlk_p0 & Hp_p0).
      assert (Hp_pre1 : p_p0 (cld_prod cp 1) = cldp_prod_tile_pre P 1 t ++
        flat_map (fun ck => cld_prod_chunk_acts cp P 1 t ck) (seq 0 C) ++ prod_from_tile cp P 1 (S t)).
      { rewrite Hp_p0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod, cld_role, cld_n_roles_cta; lia);
          rewrite Hpp by lia; unfold prod_from_tile; fold T C; replace (T - t) with (S (T - S t)) by lia; cbn [seq flat_map]; rewrite <- !app_assoc; reflexivity. }
      destruct (cksched_sc_list_lock (cld_prod cp 1) (cldp_prod_tile_pre P 1 t) (t * C) true clean st_p0 ks p_p0 _ Hinv_p0 Hlk_p0 (cldp_Hprod_tile_pre _ _ Hpok 1 t ltac:(lia) Ht) Hp_pre1)
        as (tr_p1 & st_p1 & p_p1 & Hck_p1 & Hinv_p1 & Hlk_p1 & Hp_p1).
      (* 2. Run cons_tile_pre for all (k0, c0) *)
      assert (Hcons_pre : exists tr_cp st_cp p_cp,
        cksched st_p1 ks p_p1 tr_cp st_cp ks p_cp /\ cld_inv cp P st_cp p_cp /\ lock_k_inv cp (t * C) true clean st_cp ks /\
        (forall k0, k0 < 2 -> p_cp (cld_prod cp k0) = flat_map (fun ck => cld_prod_chunk_acts cp P k0 t ck) (seq 0 C) ++ prod_from_tile cp P k0 (S t)) /\
        (forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp -> p_cp (cld_role cp k0 c0) =
           flat_map (fun ck => cld_cons_chunk_acts cp P k0 c0 t ck) (seq 0 C) ++
           flat_map (cld_epi_item_acts cp k0 c0) (cldp_cons_tile_epi P k0 c0 t) ++ cons_from_tile cp P k0 c0 (S t)) /\
        (forall r0, 2 * n <= r0 -> p_cp r0 = [])).
      { assert (Hcp_init : forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp ->
          p_p1 (cld_role cp k0 c0) = cldp_cons_tile_pre P k0 c0 t ++
            flat_map (fun ck => cld_cons_chunk_acts cp P k0 c0 t ck) (seq 0 C) ++
            flat_map (cld_epi_item_acts cp k0 c0) (cldp_cons_tile_epi P k0 c0 t) ++ cons_from_tile cp P k0 c0 (S t)).
        { intros k0 c0 Hk0 Hc0; rewrite Hp_p1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod, cld_role, cld_n_roles_cta; destruct k0 as [|[|?]]; lia);
            rewrite Hp_p0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod, cld_role, cld_n_roles_cta; destruct k0 as [|[|?]]; lia);
            rewrite Hpc by assumption; unfold cons_from_tile; fold T C; replace (T - t) with (S (T - S t)) by lia; cbn [seq flat_map]; rewrite <- !app_assoc; reflexivity. }
        assert (Hpp_p1 : forall k0, k0 < 2 -> p_p1 (cld_prod cp k0) = flat_map (fun ck => cld_prod_chunk_acts cp P k0 t ck) (seq 0 C) ++ prod_from_tile cp P k0 (S t)).
        { intros k0 Hk0; destruct k0 as [|[|?]]; [| |lia];
            [rewrite Hp_p1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod, cld_role, cld_n_roles_cta; lia); rewrite Hp_p0; unfold set_prog; rewrite Nat.eqb_refl; reflexivity
            |rewrite Hp_p1; unfold set_prog; rewrite Nat.eqb_refl; reflexivity]. }
        assert (Hhi_p1 : forall r0, 2 * n <= r0 -> p_p1 r0 = []).
        { intros r0 Hr0; rewrite Hp_p1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod, cld_role, n, cld_n_roles_cta in *; lia);
            rewrite Hp_p0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod, cld_role, n, cld_n_roles_cta in *; lia); exact (Hhi r0 Hr0). }
        pose proof (cld_Hcons_lo cp Hwf) as Hclo; pose proof (cld_Hcons_hi cp Hwf) as Hchi.
        destruct (cksched_sc_list_lock (cld_role cp 0 0) (cldp_cons_tile_pre P 0 0 t) (t * C) true clean st_p1 ks p_p1 _ Hinv_p1 Hlk_p1 (cldp_Hcons_tile_pre _ _ Hpok 0 0 t ltac:(lia) ltac:(lia) Ht) (Hcp_init 0 0 ltac:(lia) ltac:(lia)))
          as (tr_c00 & st_c00 & p_c00 & Hck_c00 & Hinv_c00 & Hlk_c00 & Hp_c00).
        destruct (cksched_sc_list_lock (cld_role cp 1 0) (cldp_cons_tile_pre P 1 0 t) (t * C) true clean st_c00 ks p_c00 _ Hinv_c00 Hlk_c00 (cldp_Hcons_tile_pre _ _ Hpok 1 0 t ltac:(lia) ltac:(lia) Ht)
                    ltac:(rewrite Hp_c00; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_role, cld_n_roles_cta; lia); exact (Hcp_init 1 0 ltac:(lia) ltac:(lia))))
          as (tr_c10 & st_c10 & p_c10 & Hck_c10 & Hinv_c10 & Hlk_c10 & Hp_c10).
        destruct (Nat.eqb_spec (cld_n_cons cp) 1) as [Hnc1 | Hnc2].
        - exists (tr_c00 ++ tr_c10), st_c10, p_c10; split_and; try assumption; [eapply cksched_trans; [exact Hck_c00 | exact Hck_c10] | | |].
          + intros k0 Hk0; rewrite Hp_c10; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod, cld_role, cld_n_roles_cta; destruct k0 as [|[|?]]; lia);
              rewrite Hp_c00; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod, cld_role, cld_n_roles_cta; destruct k0 as [|[|?]]; lia); apply Hpp_p1; exact Hk0.
          + intros k0 c0 Hk0 Hc0; destruct k0 as [|[|?]]; destruct c0 as [|?]; try lia;
              [rewrite Hp_c10; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_role, cld_n_roles_cta; lia); rewrite Hp_c00; unfold set_prog; rewrite Nat.eqb_refl; reflexivity
              |rewrite Hp_c10; unfold set_prog; rewrite Nat.eqb_refl; reflexivity].
          + intros r0 Hr0; rewrite Hp_c10; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_role, n, cld_n_roles_cta in *; lia);
              rewrite Hp_c00; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_role, n, cld_n_roles_cta in *; lia); apply Hhi_p1; exact Hr0.
        - assert (Hnc_eq : cld_n_cons cp = 2) by lia.
          destruct (cksched_sc_list_lock (cld_role cp 0 1) (cldp_cons_tile_pre P 0 1 t) (t * C) true clean st_c10 ks p_c10 _ Hinv_c10 Hlk_c10 (cldp_Hcons_tile_pre _ _ Hpok 0 1 t ltac:(lia) ltac:(lia) Ht)
                      ltac:(rewrite Hp_c10; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_role, cld_n_roles_cta; lia); rewrite Hp_c00; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_role, cld_n_roles_cta; lia); exact (Hcp_init 0 1 ltac:(lia) ltac:(lia))))
            as (tr_c01 & st_c01 & p_c01 & Hck_c01 & Hinv_c01 & Hlk_c01 & Hp_c01).
          destruct (cksched_sc_list_lock (cld_role cp 1 1) (cldp_cons_tile_pre P 1 1 t) (t * C) true clean st_c01 ks p_c01 _ Hinv_c01 Hlk_c01 (cldp_Hcons_tile_pre _ _ Hpok 1 1 t ltac:(lia) ltac:(lia) Ht)
                      ltac:(rewrite Hp_c01; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_role, cld_n_roles_cta; lia); rewrite Hp_c10; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_role, cld_n_roles_cta; lia); rewrite Hp_c00; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_role, cld_n_roles_cta; lia); exact (Hcp_init 1 1 ltac:(lia) ltac:(lia))))
            as (tr_c11 & st_c11 & p_c11 & Hck_c11 & Hinv_c11 & Hlk_c11 & Hp_c11).
          exists (tr_c00 ++ tr_c10 ++ tr_c01 ++ tr_c11), st_c11, p_c11; split_and; try assumption;
            [eapply cksched_trans; [exact Hck_c00 | eapply cksched_trans; [exact Hck_c10 | eapply cksched_trans; [exact Hck_c01 | exact Hck_c11]]] | | |].
          + intros k0 Hk0; rewrite Hp_c11; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod, cld_role, cld_n_roles_cta; destruct k0 as [|[|?]]; lia);
              rewrite Hp_c01; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod, cld_role, cld_n_roles_cta; destruct k0 as [|[|?]]; lia);
              rewrite Hp_c10; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod, cld_role, cld_n_roles_cta; destruct k0 as [|[|?]]; lia);
              rewrite Hp_c00; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_prod, cld_role, cld_n_roles_cta; destruct k0 as [|[|?]]; lia); apply Hpp_p1; exact Hk0.
          + intros k0 c0 Hk0 Hc0; destruct k0 as [|[|?]]; destruct c0 as [|[|?]]; try lia;
              [rewrite Hp_c11; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_role, cld_n_roles_cta; lia); rewrite Hp_c01; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_role, cld_n_roles_cta; lia); rewrite Hp_c10; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_role, cld_n_roles_cta; lia); rewrite Hp_c00; unfold set_prog; rewrite Nat.eqb_refl; reflexivity
              |rewrite Hp_c11; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_role, cld_n_roles_cta; lia); rewrite Hp_c01; unfold set_prog; rewrite Nat.eqb_refl; reflexivity
              |rewrite Hp_c11; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_role, cld_n_roles_cta; lia); rewrite Hp_c01; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_role, cld_n_roles_cta; lia); rewrite Hp_c10; unfold set_prog; rewrite Nat.eqb_refl; reflexivity
              |rewrite Hp_c11; unfold set_prog; rewrite Nat.eqb_refl; reflexivity].
          + intros r0 Hr0; rewrite Hp_c11; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_role, n, cld_n_roles_cta in *; lia);
              rewrite Hp_c01; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_role, n, cld_n_roles_cta in *; lia);
              rewrite Hp_c10; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_role, n, cld_n_roles_cta in *; lia);
              rewrite Hp_c00; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold cld_role, n, cld_n_roles_cta in *; lia); apply Hhi_p1; exact Hr0. }
      destruct Hcons_pre as (tr_cp & st_cp & p_cp & Hck_cp & Hinv_cp & Hlk_cp & Hpp_cp & Hpc_cp & Hhi_cp).
      (* 3. Run all C chunks of tile t *)
      destruct (cksched_chunks t 0 C clean st_cp ks p_cp (fun k0 => prod_from_tile cp P k0 (S t))
                  (fun k0 c0 => flat_map (cld_epi_item_acts cp k0 c0) (cldp_cons_tile_epi P k0 c0 t) ++ cons_from_tile cp P k0 c0 (S t))
                  Ht eq_refl (cldp_HC _ _ Hpok) Hinv_cp ltac:(cbn [Nat.eqb]; replace (t * C + 0) with (t * C) by lia; exact Hlk_cp) Hpp_cp Hpc_cp)
        as (tr_ck & st_ck & ks_ck & p_ck & Hck_ck & Hinv_ck & Hlk_ck & Hpp_ck & Hpc_ck & Hhi_ck).
      (* 4. Run all consumers' epilogues of tile t *)
      destruct (cksched_all_epis t (S t * C) written clean st_ck ks_ck p_ck
                  (fun k0 => prod_from_tile cp P k0 (S t)) (fun k0 c0 => cons_from_tile cp P k0 c0 (S t)) Ht
                  (fun k0 c0 Hk0 Hc0 => proj1 (Hok k0 c0 Hk0 Hc0)) (fun k0 c0 Hk0 Hc0 => proj1 (Hcl k0 c0 Hk0 Hc0))
                  Hinv_ck Hlk_ck Hpp_ck Hpc_ck)
        as (tr_ep & st_ep & ks_ep & p_ep & Hck_ep & Hinv_ep & Hlk_ep & Hpp_ep & Hpc_ep & Hhi_ep).
      (* 5. Recurse on remaining tiles [S t .. T - 1] *)
      destruct (IH (S t) (fun k0 c0 => cld_epi_items_written (written k0 c0) (cldp_cons_tile_epi P k0 c0 t))
                  (fun k0 c0 => cld_epi_items_after_clean (clean k0 c0) (cldp_cons_tile_epi P k0 c0 t))
                  st_ep ks_ep p_ep ltac:(lia)
                  (fun k0 c0 Hk0 Hc0 => proj2 (Hok k0 c0 Hk0 Hc0)) (fun k0 c0 Hk0 Hc0 => proj2 (Hcl k0 c0 Hk0 Hc0))
                  Hinv_ep Hlk_ep Hpp_ep Hpc_ep
                  ltac:(intros r0 Hr0; rewrite Hhi_ep, Hhi_ck by exact Hr0; exact (Hhi_cp r0 Hr0)))
        as (tr_rest & st_f & ks_f & p_f & clean_f & Hck_rest & Hinv_f & Hlk_f & Hpp_f & Hpc_f & Hhi_f).
      exists (tr_p0 ++ tr_p1 ++ tr_cp ++ tr_ck ++ tr_ep ++ tr_rest), st_f, ks_f, p_f, clean_f; split_and; try assumption.
      eapply cksched_trans; [exact Hck_p0 | eapply cksched_trans; [exact Hck_p1 | eapply cksched_trans; [exact Hck_cp | eapply cksched_trans; [exact Hck_ck | eapply cksched_trans; [exact Hck_ep | exact Hck_rest]]]]].
  Qed.

  (** ** 5. Top-Level Phased & Soundness Theorems *)

  Theorem cld_program_phased_mc :
    (forall k c, k < 2 -> c < cld_n_cons cp -> cld_tiles_epi_clean (fun _ => true) (cldp_cons_tile_epi P k c) 0 T) ->
    cluster_phased_mc (cld_st0 cp) (cld_progs cp P).
  Proof.
    intro Hclean0.
    (* 1. Init -> lock0 *)
    destruct (cld_init_to_lock0 cp P Hwf Hpok) as (tr0 & st0 & ks0 & p0 & Hck0 & Hinv0 & Hlk0 & Hpp0 & Hpc0 & Hhi0).
    (* 2. Tiles 0 .. T - 1 *)
    destruct (cksched_tiles 0 T (fun _ _ _ => false) (fun _ _ _ => true) st0 ks0 p0 eq_refl
                (fun k c Hk Hc => cldp_Hcons_epi _ _ Hpok k c Hk Hc) Hclean0 Hinv0 Hlk0 Hpp0 Hpc0 Hhi0)
      as (tr1 & st1 & ks1 & p1 & clean1 & Hck1 & Hinv1 & Hlk1 & Hpp1 & Hpc1 & Hhi1).
    (* 3. Closing csync L *)
    set (ac := csync L).
    assert (Hps_eq : ac = ActClusterSync (seq 0 (2 * n)) (2 * cld_cta_threads cp)).
    { unfold ac, csync, L, cld_layout, cld_cta_threads; cbn; f_equal; unfold n, cld_n_roles_cta; lia. }
    assert (Hrd_c : cluster_ready st1 p1 ac (pass_barrier p1 (seq 0 (2 * n)))).
    { rewrite Hps_eq; eapply CReadyCluster; [intro Hnil; apply (f_equal (@length nat)) in Hnil; rewrite length_seq in Hnil; cbn [length] in Hnil; unfold n, cld_n_roles_cta in Hnil; lia|].
      intros r Hr; apply in_seq in Hr; exists [].
      assert (Hr_eq : r = cld_role cp (r / n) (r mod n)).
      { unfold cld_role, n; pose proof (Nat.div_mod r (cld_n_roles_cta cp) ltac:(unfold cld_n_roles_cta; lia)); lia. }
      assert (Hk : r / n < 2 /\ r mod n < n) by (unfold n, cld_n_roles_cta in *; split; [apply Nat.Div0.div_lt_upper_bound; lia | apply Nat.mod_upper_bound; lia]).
      destruct Hk as [Hk1 Hk2]; rewrite Hr_eq, <- Hps_eq.
      destruct (Nat.ltb_spec (r mod n) (cld_n_cons cp)) as [Hlt | Hge];
        [apply Hpc1; assumption | assert (Heq : r mod n = cld_n_cons cp) by (unfold n, cld_n_roles_cta in *; lia); rewrite Heq; apply Hpp1; exact Hk1]. }
    destruct (cld_step_preserves cp P Hwf Hpok st1 p1 ac _ Hinv1 Hrd_c) as [Hne_c Hnext_c].
    destruct (non_trywait_step_some st1 ac I Hne_c) as [st2 Hs2].
    specialize (Hnext_c st2 Hs2).
    assert (Hnm_c : cluster_needs_met st1 ks1 ac = true) by (rewrite Hps_eq; reflexivity).
    assert (Hmb2 : es_mbars st2 = es_mbars st1 /\ es_mbar_ids st2 = es_mbar_ids st1 /\ tma_quiet st1 = true).
    { assert (Hfl_mb : forall (f : epoch_state -> role_id -> epoch_state) ls stx,
        (forall a x, es_mbars (f a x) = es_mbars a) -> es_mbars (fold_left f ls stx) = es_mbars stx).
      { intros f ls; induction ls as [|x ls IH]; intros stx Hf; cbn; [reflexivity | rewrite IH, Hf; [reflexivity | exact Hf]]. }
      assert (Hfl_mi : forall (f : epoch_state -> role_id -> epoch_state) ls stx,
        (forall a x, es_mbar_ids (f a x) = es_mbar_ids a) -> es_mbar_ids (fold_left f ls stx) = es_mbar_ids stx).
      { intros f ls; induction ls as [|x ls IH]; intros stx Hf; cbn; [reflexivity | rewrite IH, Hf; [reflexivity | exact Hf]]. }
      unfold epoch_step in Hs2; destruct (act_wf st1 ac); [|discriminate]; rewrite Hps_eq in Hs2; cbn [epoch_step_core] in Hs2;
        destruct (seq 0 (2 * n)); [discriminate|]; destruct (tma_quiet st1) eqn:Htq; [|discriminate];
        injection Hs2 as <-; unfold bar_sync_apply, log_sync.
      split_and;
        [rewrite !Hfl_mb by (intros; reflexivity); reflexivity
        |rewrite !Hfl_mi by (intros; reflexivity); reflexivity
        |reflexivity]. }
    destruct Hmb2 as (Hmb2 & Hmi2 & Htq1).
    assert (Hp2_nil : forall r, pass_barrier p1 (seq 0 (2 * n)) r = []).
    { intro r; unfold pass_barrier; destruct (Nat.ltb_spec r (2 * n)) as [Hlt | Hge].
      - rewrite (proj2 (nat_in_list_true_iff _ _)) by (apply in_seq; lia).
        assert (Hr_eq : r = cld_role cp (r / n) (r mod n)).
        { unfold cld_role, n; pose proof (Nat.div_mod r (cld_n_roles_cta cp) ltac:(unfold cld_n_roles_cta; lia)); lia. }
        assert (Hk : r / n < 2 /\ r mod n < n) by (unfold n, cld_n_roles_cta in *; split; [apply Nat.Div0.div_lt_upper_bound; lia | apply Nat.mod_upper_bound; lia]).
        destruct Hk as [Hk1 Hk2]; rewrite Hr_eq.
        destruct (Nat.ltb_spec (r mod n) (cld_n_cons cp)) as [Hltc | Hgec];
          [rewrite (Hpc1 _ _ Hk1 Hltc); reflexivity | assert (Heq : r mod n = cld_n_cons cp) by (unfold n, cld_n_roles_cta in *; lia); rewrite Heq; change (cld_role cp (r / n) (cld_n_cons cp)) with (cld_prod cp (r / n)); rewrite (Hpp1 _ Hk1); reflexivity].
      - rewrite (proj2 (nat_in_list_false_iff _ _)) by (intro Hin; apply in_seq in Hin; lia); exact (Hhi1 r Hge). }
    assert (Hq2 : tma_quiet st2 = true) by (unfold tma_quiet in *; rewrite Hmb2, Hmi2; exact Htq1).
    exists (tr0 ++ tr1 ++ [(ac, cluster_act_phase st1 ac)]), st2, (pass_barrier p1 (seq 0 (2 * n))).
    split_and; [|exact Hp2_nil | exact Hq2].
    apply cksched_to_know with (ks1 := cluster_teach_mc st1 st2 ks1 ac).
    eapply cksched_trans; [exact Hck0 | eapply cksched_trans; [exact Hck1 | exact (cksched_one st1 ks1 p1 ac st2 _ Hrd_c Hs2 Hnm_c)]].
  Qed.

  Theorem cld_program_sound :
    (forall k c, k < 2 -> c < cld_n_cons cp -> cld_tiles_epi_clean (fun _ => true) (cldp_cons_tile_epi P k c) 0 T) ->
    cluster_wf (cld_layout cp) (cld_role_lists cp P) /\
    cluster_safe (cld_st0 cp) (cld_progs cp P) /\
    cluster_phased_mc (cld_st0 cp) (cld_progs cp P) /\
    exists tr, cluster_phased_run_mc (cld_st0 cp) (cld_progs cp P) tr /\
      forall t r i a m, ctreach cld_threads (cld_progs cp P) t ->
        i < cld_threads r -> nth_error (cld_progs cp P r) (tm_pc t r i) = Some a ->
        lead_only a = false \/ i = 0 -> cluster_act_mbar a = Some m -> ctact t r i a <> None ->
        match a with
        | ActMbarTryWait _ _ _ _ => run_phase tr r (tm_pc t r i) <= tm_phase t m
        | _ => tm_phase t m = run_phase tr r (tm_pc t r i)
        end.
  Proof.
    intro Hclean0.
    pose proof (cld_program_phased_mc Hclean0) as Hph.
    destruct Hph as [tr Hrun].
    split_and.
    - exact (cld_program_wf cp P Hwf Hpok).
    - exact (cld_program_safe cp P Hwf Hpok).
    - exists tr; exact Hrun.
    - exists tr; split; [exact Hrun|].
      exact (cluster_phase_sound_mc_holds (2 * cld_n_roles_cta cp) (2 * cld_S cp) cld_threads (cld_progs cp P) tr Hrun).
  Qed.

End CldKnowFinal.
