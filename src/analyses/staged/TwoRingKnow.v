(** Two-Ring Consumer-Rounding WGMMA Proof Engine: Phased Knowledge & Soundness.

    Completes the tile-level epilogue/vote/tail proofs and exports the
    top-level phased-knowledge and combined soundness theorems, building on
    [TwoRingKnowBase]. *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxClusterSched PtxClusterPhases PtxClusterWf.
From Kcert.Analyses.staged Require Import MbarPhaseSound PhasedRingDef ClusterLower
  ClusterDirectDef ClusterPhaseSoundMc ClusterDirectKnow TwoRingDef TwoRingSafe.
From Kcert.Analyses.staged Require Export TwoRingKnowBase.

Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Arguments Nat.div _ _ : simpl never.
Local Arguments Nat.modulo _ _ : simpl never.

Local Ltac split_and := repeat match goal with |- _ /\ _ => split end.

Section TrKnowTail.
  Variable tp : tr_params.
  Variable P : tr_program.
  Hypothesis Hwf : tr_wf tp.
  Hypothesis Hpok : tr_program_ok tp P.

  Local Notation NC := (tr_n_ctas tp).
  Local Notation SR := (tr_SR tp).
  Local Notation OP := (tr_OP tp).
  Local Notation S_ := (tr_S tp).
  Local Notation M_ := (tr_n_mbars_cta tp).
  Local Notation T := (trp_T P).
  Local Notation C := (trp_C P).
  Local Notation N := (trp_T P * trp_C P).
  Local Notation L := (tr_layout tp).
  Local Notation env_r := (tr_n_ctas tp * tr_n_roles_cta).

  Local Notation tr_lock_inv := (TwoRingKnowBase.tr_lock_inv tp P).
  Local Notation tlk_meta := (TwoRingKnowBase.tlk_meta tp P).
  Local Notation tlk_ks_ok := (TwoRingKnowBase.tlk_ks_ok tp P).
  Local Notation tlk_unfenced := (TwoRingKnowBase.tlk_unfenced tp P).
  Local Notation tlk_no_gen := (TwoRingKnowBase.tlk_no_gen tp P).
  Local Notation tlk_env_bound := (TwoRingKnowBase.tlk_env_bound tp P).
  Local Notation tlk_inits := (TwoRingKnowBase.tlk_inits tp P).
  Local Notation tlk_all_mbar := (TwoRingKnowBase.tlk_all_mbar tp P).
  Local Notation tlk_full_ph := (TwoRingKnowBase.tlk_full_ph tp P).
  Local Notation tlk_empty_ph := (TwoRingKnowBase.tlk_empty_ph tp P).
  Local Notation tlk_prod_know := (TwoRingKnowBase.tlk_prod_know tp P).
  Local Notation tlk_cons_know := (TwoRingKnowBase.tlk_cons_know tp P).
  Local Notation tlk_raw_slot := (TwoRingKnowBase.tlk_raw_slot tp P).
  Local Notation tlk_op_slot := (TwoRingKnowBase.tlk_op_slot tp P).
  Local Notation tlk_wq := (TwoRingKnowBase.tlk_wq tp P).
  Local Notation tr_expected_wq := (TwoRingKnowBase.tr_expected_wq tp P).
  Local Notation tr_prod_from_chunk := (TwoRingKnowBase.tr_prod_from_chunk tp P).
  Local Notation tr_cons_from_chunk := (TwoRingKnowBase.tr_cons_from_chunk tp P).
  Local Notation tr_cons_from_tile := (TwoRingKnowBase.tr_cons_from_tile tp P).
  Local Notation tr_HNC := (TwoRingKnowBase.tr_HNC tp).
  Local Notation tr_HSR_pos := (TwoRingKnowBase.tr_HSR_pos tp Hwf).
  Local Notation tr_ksched_sc_list := (TwoRingKnowBase.tr_ksched_sc_list tp P Hwf Hpok).
  Local Notation tr_lock_inv_sc := (TwoRingKnowBase.tr_lock_inv_sc tp P Hwf Hpok).
  Local Notation tr_inv_bulk_queue := (TwoRingKnowBase.tr_inv_bulk_queue tp P).
  Local Notation tr_inv_bulk_slot_owner := (TwoRingKnowBase.tr_inv_bulk_slot_owner tp P).
  Local Notation tr_inv_vote_slot_clean := (TwoRingKnowBase.tr_inv_vote_slot_clean tp P).
  Local Notation tr_know_init := (TwoRingKnowBase.tr_know_init tp P Hwf Hpok).
  Local Notation tr_know_chunks := (TwoRingKnowBase.tr_know_chunks tp P Hwf Hpok).
  Local Notation tr_know_tile_drain_one := (TwoRingKnowBase.tr_know_tile_drain_one tp P Hwf Hpok).

  (** Helper: run CTA [k]'s tile vote ([tr_cons_vote_acts]) preserving [tr_lock_inv t C]
      and syncing BOTH consumers' [kn_all] across [tr_bar1 k]. *)
  Lemma tr_know_tile_vote_cta : forall k t st ks p tail0 tail1,
    k < NC -> t < T ->
    tr_inv tp P st p ->
    tr_lock_inv t C st ks ->
    p (tr_role k 0) = tr_cons_vote_acts tp P k 0 t ++ tail0 ->
    p (tr_role k 1) = tr_cons_vote_acts tp P k 1 t ++ tail1 ->
    exists tr st' ks' p',
      tr_ksched tp st ks p tr st' ks' p' /\
      tr_inv tp P st' p' /\
      tr_lock_inv t C st' ks' /\
      p' (tr_role k 0) = tail0 /\
      p' (tr_role k 1) = tail1 /\
      (forall q, q <> tr_role k 0 -> q <> tr_role k 1 -> p' q = p q) /\
      (forall c1 c2, c1 < 2 -> c2 < 2 -> own_epoch st (tr_role k c1) <= count_of (kn_all ks' (tr_role k c2)) (FAcc (tr_role k c1))) /\
      (forall q f, count_of (kn_all ks q) f <= count_of (kn_all ks' q) f) /\
      (forall k0 c0 s0 (isB : bool), k0 < NC -> c0 < 2 -> s0 < OP ->
        let ls := if isB then tr_opB_loc tp c0 s0 else tr_opA_loc tp c0 s0 in
        es_slots st' (tr_slot tp k0 ls) = es_slots st (tr_slot tp k0 ls)) /\
      (forall q, own_epoch st q <= own_epoch st' q) /\
      wgmma_q_eq st' st.
  Proof.
    intros k t st ks p tail0 tail1 Hk Ht Hinv Hlk Hp0 Hp1.
    set (p_par := t mod 2); set (gen := S t).
    assert (Hpp_lt : p_par < 2) by (unfold p_par; apply Nat.mod_upper_bound; lia).
    assert (Hr01_ne : tr_role k 0 <> tr_role k 1) by (unfold tr_role, tr_n_roles_cta; lia).
    assert (Hvote_ne_raw : forall c0 (isB : bool) k1 r1 x1, c0 < 2 -> r1 < SR -> In x1 (tr_raw_stage_slots tp r1) ->
      tr_slot tp k (if isB then tr_voteB_loc tp c0 p_par else tr_voteA_loc tp c0 p_par) <> tr_slot tp k1 x1).
    { intros c0 isB k1 r1 x1 Hc0 Hr1 Hx1 Heq;
        destruct (tr_slot_inj tp P Hwf k _ k1 x1 (tr_vote_slot_lt_S tp P c0 p_par isB Hc0 Hpp_lt) (tr_raw_slot_lt_S tp P r1 x1 Hr1 Hx1) Heq) as [_ El];
        pose proof (tr_vote_slot_bounds tp P c0 p_par isB Hc0 Hpp_lt); pose proof (tr_raw_slot_bounds tp P r1 x1 Hr1 Hx1); cbv zeta in *; destruct isB; lia. }
    assert (Hvote_ne_op : forall c0 (isB : bool) k1 c1 s1 (isB1 : bool), c0 < 2 -> c1 < 2 -> s1 < OP ->
      tr_slot tp k (if isB then tr_voteB_loc tp c0 p_par else tr_voteA_loc tp c0 p_par) <>
      tr_slot tp k1 (if isB1 return slot_id then tr_opB_loc tp c1 s1 else tr_opA_loc tp c1 s1)).
    { intros c0 isB k1 c1 s1 isB1 Hc0 Hc1 Hs1 Heq;
        destruct (tr_slot_inj tp P Hwf k _ k1 _ (tr_vote_slot_lt_S tp P c0 p_par isB Hc0 Hpp_lt) (tr_op_slot_lt_S tp P c1 s1 isB1 Hc1 Hs1) Heq) as [_ El];
        pose proof (tr_vote_slot_bounds tp P c0 p_par isB Hc0 Hpp_lt); pose proof (tr_op_slot_bounds tp P c1 s1 isB1 Hc1 Hs1); cbv zeta in *; destruct isB, isB1; lia. }
    (* Helper: single VoteStore or VoteRead step preserving tr_lock_inv t C and non-vote slots *)
    assert (Hvote_act : forall c ow_c (isB : bool) (is_rd : bool) st0 ks0 p0 tl,
      c < 2 -> ow_c < 2 ->
      let rid := tr_role k c in
      let vslot := tr_slot tp k (if isB then tr_voteB_loc tp ow_c p_par else tr_voteA_loc tp ow_c p_par) in
      let a := if is_rd then ActVoteRead rid vslot 4 gen else ActVoteStore rid vslot 4 gen false in
      tr_inv tp P st0 p0 -> tr_lock_inv t C st0 ks0 ->
      p0 rid = a :: tl ->
      exists st1,
        tr_ksched tp st0 ks0 p0 [(a, tr_act_phase tp st0 a)] st1 ks0 (set_prog p0 rid tl) /\
        tr_inv tp P st1 (set_prog p0 rid tl) /\
        tr_lock_inv t C st1 ks0 /\
        (forall s0, s0 <> vslot -> es_slots st1 s0 = es_slots st0 s0) /\
        (forall q0, own_epoch st0 q0 <= own_epoch st1 q0) /\
        wgmma_q_eq st1 st0).
    { intros c ow_c isB is_rd st0 ks0 p0 tl Hc How rid vslot a Hi0 Hl0 Hp0'.
      assert (Hact : act_role a = Some rid) by (unfold a; destruct is_rd; reflexivity).
      assert (Hntw : match a with ActMbarTryWait _ _ _ _ => False | _ => True end) by (unfold a; destruct is_rd; exact I).
      assert (Hrd : tr_ready tp st0 p0 a (set_prog p0 rid tl)) by (eapply tr_ready_role; [exact Hp0' | exact Hact]).
      destruct (tr_inv_step tp P Hwf Hpok st0 p0 a _ Hi0 Hrd) as [Hne Hnext].
      destruct (non_trywait_step_some st0 a Hntw Hne) as [st1 Hs1].
      specialize (Hnext st1 Hs1).
      destruct (tr_inv_vote_slot_clean st0 p0 rid a tl k ow_c p_par isB Hi0 ltac:(unfold rid, tr_role, tr_n_roles_cta; lia) Hp0' Hk How Hpp_lt) as [Hvw Hvr]; fold vslot in Hvw, Hvr.
      assert (Hnm : tr_needs_met tp st0 ks0 a = true).
      { unfold tr_needs_met, cluster_needs_met, needs_met, knows_writer, knows_readers, a, vslot;
          destruct (tr_clustered tp); destruct is_rd; destruct isB; cbv iota in Hvw, Hvr |- *; rewrite Hvw, ?Hvr; reflexivity. }
      assert (Htc : tr_teach tp st0 st1 ks0 a = ks0) by (unfold tr_teach, a; destruct (tr_clustered tp); destruct is_rd; reflexivity).
      assert (Hks1 : ks_ok st1 ks0) by (pose proof (tr_ks_ok_step tp st0 a st1 ks0 Hs1 (tlk_ks_ok _ _ _ _ Hl0)) as H; rewrite Htc in H; exact H).
      assert (Hstep :
        es_n_roles st1 = es_n_roles st0 /\ es_n_slots st1 = es_n_slots st0 /\
        es_role_threads st1 = es_role_threads st0 /\ es_mbars st1 = es_mbars st0 /\
        es_unfenced st1 = es_unfenced st0 /\
        es_roles st1 = es_roles st0 /\
        (forall s0, s0 <> vslot -> es_slots st1 s0 = es_slots st0 s0) /\
        sl_proxy (es_slots st1 vslot) = VisNone /\
        (forall q0, own_epoch st0 q0 <= own_epoch st1 q0)).
      { assert (Hown_m : forall q0, own_epoch st0 q0 <= own_epoch st1 q0) by (intro q0; exact (epoch_step_own_epoch_mono st0 a st1 q0 Hs1)).
        unfold epoch_step in Hs1; destruct (act_wf st0 a); [|discriminate]; unfold a in Hs1; destruct is_rd; cbn [epoch_step_core] in Hs1;
          repeat match type of Hs1 with (if ?b then _ else _) = _ => destruct b; try discriminate | match ?x with _ => _ end = _ => destruct x; try discriminate end;
          injection Hs1 as <-; split_and; try reflexivity;
          try (intros s0 Hs0; cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq _ _) Hs0); reflexivity);
          try (cbn [es_slots upd_slot flag_slot]; rewrite Nat.eqb_refl; reflexivity);
          exact Hown_m. }
      destruct Hstep as (M1 & M2 & M3 & M4 & M5 & Mrol & M6 & Mpx & M7).
      exists st1; split_and; try assumption.
      - eapply tr_ksched_one_eq; [exact Hrd | exact Hs1 | exact Hnm | exact Htc].
      - constructor; try exact Hks1; try (rewrite M1, M2, M3; exact (tlk_meta _ _ _ _ Hl0));
          try (rewrite M5; exact (tlk_unfenced _ _ _ _ Hl0));
          try exact (tlk_inits _ _ _ _ Hl0); try exact (tlk_all_mbar _ _ _ _ Hl0);
          try exact (tlk_prod_know _ _ _ _ Hl0); try exact (tlk_cons_know _ _ _ _ Hl0).
        + intro s0; destruct (Nat.eq_dec s0 vslot) as [->|Hne0]; [rewrite Mpx; discriminate | rewrite (M6 s0 Hne0); exact (tlk_no_gen _ _ _ _ Hl0 s0)].
        + intros e v Hin; pose proof (tlk_env_bound _ _ _ _ Hl0 e v Hin); pose proof (M7 env_r); lia.
        + intros k0 r0 Hk0 Hr0; rewrite M4; exact (tlk_full_ph _ _ _ _ Hl0 k0 r0 Hk0 Hr0).
        + intros k0 r0 Hk0 Hr0; rewrite M4; destruct (tlk_empty_ph _ _ _ _ Hl0 k0 r0 Hk0 Hr0) as (mb & Emb & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8);
            exists mb; split_and; try assumption; intros p' Ep'; destruct (E8 p' Ep') as (A1 & A2 & A3 & A4 & A5); split_and; try assumption;
            [intros x Hx; unfold knows_readers; rewrite (M6 _ (fun Heq => Hvote_ne_raw ow_c isB k0 r0 x How Hr0 Hx (eq_sym Heq))); exact (A4 x Hx)
            |intros Hcl x Hx; unfold knows_readers; rewrite (M6 _ (fun Heq => Hvote_ne_raw ow_c isB (1 - k0) r0 x How Hr0 Hx (eq_sym Heq))); exact (A5 Hcl x Hx)].
        + intros k0 r0 x Hk0 Hr0 Hx; cbv zeta; rewrite (M6 _ (fun Heq => Hvote_ne_raw ow_c isB k0 r0 x How Hr0 Hx (eq_sym Heq))); exact (tlk_raw_slot _ _ _ _ Hl0 k0 r0 x Hk0 Hr0 Hx).
        + intros k0 c0 s0 isB0 Hk0 Hc0 Hs0; cbv zeta; rewrite (M6 _ (fun Heq => Hvote_ne_op ow_c isB k0 c0 s0 isB0 How Hc0 Hs0 (eq_sym Heq)));
            destruct (tlk_op_slot _ _ _ _ Hl0 k0 c0 s0 isB0 Hk0 Hc0 Hs0) as [Ow Or]; split; [exact Ow|];
            intros rr re Hin; destruct (Or rr re Hin) as (c' & Hc' & Err & Hle & Hkn); exists c';
            pose proof (M7 rr); split_and; try assumption; lia.
        + intros k0 c0 Hk0 Hc0; rewrite Mrol; exact (tlk_wq _ _ _ _ Hl0 k0 c0 Hk0 Hc0).
      - intro q0; rewrite Mrol; split; reflexivity. }
    (* Helper: one consumer pre + VoteStore A + VoteStore B *)
    assert (Hpre_st : forall c st0 p0 tl, c < 2 ->
      tr_inv tp P st0 p0 -> tr_lock_inv t C st0 ks ->
      p0 (tr_role k c) = trp_cons_vote_pre P k c t ++
        ActVoteStore (tr_role k c) (tr_slot tp k (tr_voteA_loc tp c p_par)) 4 gen false ::
        ActVoteStore (tr_role k c) (tr_slot tp k (tr_voteB_loc tp c p_par)) 4 gen false :: tl ->
      exists tr1 st1 p1,
        tr_ksched tp st0 ks p0 tr1 st1 ks p1 /\
        tr_inv tp P st1 p1 /\ tr_lock_inv t C st1 ks /\
        (forall q, p1 q = set_prog p0 (tr_role k c) tl q) /\
        (forall k0 c0 s0 (isB0 : bool), k0 < NC -> c0 < 2 -> s0 < OP -> es_slots st1 (tr_slot tp k0 (if isB0 return slot_id then tr_opB_loc tp c0 s0 else tr_opA_loc tp c0 s0)) = es_slots st0 (tr_slot tp k0 (if isB0 return slot_id then tr_opB_loc tp c0 s0 else tr_opA_loc tp c0 s0))) /\
        (forall q0, own_epoch st0 q0 <= own_epoch st1 q0) /\
        wgmma_q_eq st1 st0).
    { intros c st0 p0 tl Hc Hi0 Hl0 Hp0'.
      destruct (tr_ksched_sc_list (tr_role k c) _ st0 ks p0 _ Hi0 (trp_Hcons_vote_pre tp P Hpok k c t Hk Hc Ht) Hp0')
        as (tr_a & st_a & p_a & Hka & Hia & Hpa & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
      assert (Hla : tr_lock_inv t C st_a ks).
      { constructor; try (rewrite A1, A2, A3; exact (tlk_meta _ _ _ _ Hl0)); try (rewrite A7; exact (tlk_unfenced _ _ _ _ Hl0));
          try (intro s0; rewrite A4; exact (tlk_no_gen _ _ _ _ Hl0 s0));
          try exact (tlk_inits _ _ _ _ Hl0); try exact (tlk_all_mbar _ _ _ _ Hl0);
          try exact (tlk_prod_know _ _ _ _ Hl0); try exact (tlk_cons_know _ _ _ _ Hl0).
        - apply (ks_ok_lift_state st0 st_a ks); [intro q; rewrite A8; lia | intro m; unfold phase_of; rewrite A5; lia | exact A1 | exact (tlk_ks_ok _ _ _ _ Hl0)].
        - intros e v Hin; rewrite A8; exact (tlk_env_bound _ _ _ _ Hl0 e v Hin).
        - intros k0 r0 Hk0 Hr0; rewrite A5; exact (tlk_full_ph _ _ _ _ Hl0 k0 r0 Hk0 Hr0).
        - intros k0 r0 Hk0 Hr0; rewrite A5; destruct (tlk_empty_ph _ _ _ _ Hl0 k0 r0 Hk0 Hr0) as (mb & Emb & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8);
            exists mb; split_and; try assumption; intros p' Ep'; destruct (E8 p' Ep') as (X1 & X2 & X3 & X4 & X5); split_and; try assumption;
            [intros x Hx; unfold knows_readers; rewrite A4; exact (X4 x Hx) | intros Hcl x Hx; unfold knows_readers; rewrite A4; exact (X5 Hcl x Hx)].
        - intros k0 r0 x Hk0 Hr0 Hx; cbv zeta; rewrite A4; exact (tlk_raw_slot _ _ _ _ Hl0 k0 r0 x Hk0 Hr0 Hx).
        - intros k0 c0 s0 isB Hk0 Hc0 Hs0; cbv zeta; rewrite A4; destruct (tlk_op_slot _ _ _ _ Hl0 k0 c0 s0 isB Hk0 Hc0 Hs0) as [Ow Or];
            split; [exact Ow | intros rr re Hin; destruct (Or rr re Hin) as (c' & Hc' & Err & Hle & Hkn); exists c'; rewrite A8; split_and; assumption].
        - intros k0 c0 Hk0 Hc0; destruct (A6 (tr_role k0 c0)) as [Hq Hp]; rewrite Hq, Hp; exact (tlk_wq _ _ _ _ Hl0 k0 c0 Hk0 Hc0). }
      assert (Hpa_c : p_a (tr_role k c) = ActVoteStore (tr_role k c) (tr_slot tp k (tr_voteA_loc tp c p_par)) 4 gen false :: ActVoteStore (tr_role k c) (tr_slot tp k (tr_voteB_loc tp c p_par)) 4 gen false :: tl)
        by (rewrite Hpa; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
      destruct (Hvote_act c c false false st_a ks p_a _ Hc Hc Hia Hla Hpa_c) as (st_b & Hkb & Hib & Hlb & Bsl & Bown & Bwq).
      assert (Hpb_c : set_prog p_a (tr_role k c) (ActVoteStore (tr_role k c) (tr_slot tp k (tr_voteB_loc tp c p_par)) 4 gen false :: tl) (tr_role k c) = ActVoteStore (tr_role k c) (tr_slot tp k (tr_voteB_loc tp c p_par)) 4 gen false :: tl)
        by (unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
      destruct (Hvote_act c c true false st_b ks _ tl Hc Hc Hib Hlb Hpb_c) as (st_c & Hkc & Hic & Hlc & Csl & Cown & Cwq).
      eexists; exists st_c; eexists; split_and; try exact Hic; try exact Hlc.
      - eapply tr_ksched_trans; [exact Hka | eapply tr_ksched_trans; [exact Hkb | exact Hkc]].
      - intro q; unfold set_prog; destruct (Nat.eqb_spec q (tr_role k c)) as [->|Hne]; [reflexivity | rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hne); reflexivity].
      - intros k0 c0 s0 isB0 Hk0 Hc0 Hs0; rewrite (Csl _ (fun Heq => Hvote_ne_op c true k0 c0 s0 isB0 Hc Hc0 Hs0 (eq_sym Heq))),
          (Bsl _ (fun Heq => Hvote_ne_op c false k0 c0 s0 isB0 Hc Hc0 Hs0 (eq_sym Heq))), A4; reflexivity.
      - intro q0; pose proof (Bown q0); pose proof (Cown q0); rewrite A8 in H; lia.
      - exact (wgmma_q_eq_trans st0 st_b st_c Cwq (wgmma_q_eq_trans st0 st_a st_b Bwq A6)). }
    (* Run pre + stores for c = 0, then c = 1 *)
    unfold tr_cons_vote_acts in Hp0, Hp1; fold p_par gen in Hp0, Hp1; rewrite <- ?app_assoc in Hp0, Hp1; cbn [app] in Hp0, Hp1.
    destruct (Hpre_st 0 st p _ ltac:(lia) Hinv Hlk Hp0) as (tr1 & st1 & p1 & Hk1 & Hi1 & Hl1 & Hp1' & Sl1 & Own1 & Wq1).
    assert (Hp1_1 : p1 (tr_role k 1) = trp_cons_vote_pre P k 1 t ++ ActVoteStore (tr_role k 1) (tr_slot tp k (tr_voteA_loc tp 1 p_par)) 4 gen false :: ActVoteStore (tr_role k 1) (tr_slot tp k (tr_voteB_loc tp 1 p_par)) 4 gen false :: tr_bar1 k :: ActVoteRead (tr_role k 1) (tr_slot tp k (tr_voteA_loc tp 1 p_par)) 4 gen :: ActVoteRead (tr_role k 1) (tr_slot tp k (tr_voteB0_loc tp p_par)) 4 gen :: ActVoteRead (tr_role k 1) (tr_slot tp k (tr_voteB1_loc tp p_par)) 4 gen :: trp_cons_vote_post P k 1 t ++ tail1)
      by (rewrite Hp1'; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); exact Hp1).
    destruct (Hpre_st 1 st1 p1 _ ltac:(lia) Hi1 Hl1 Hp1_1) as (tr2 & st2 & p2 & Hk2 & Hi2 & Hl2 & Hp2' & Sl2 & Own2 & Wq2).
    (* Run tr_bar1 k *)
    assert (Hp2_0 : p2 (tr_role k 0) = tr_bar1 k :: ActVoteRead (tr_role k 0) (tr_slot tp k (tr_voteA_loc tp 0 p_par)) 4 gen :: ActVoteRead (tr_role k 0) (tr_slot tp k (tr_voteB0_loc tp p_par)) 4 gen :: ActVoteRead (tr_role k 0) (tr_slot tp k (tr_voteB1_loc tp p_par)) 4 gen :: trp_cons_vote_post P k 0 t ++ tail0)
      by (rewrite Hp2'; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hr01_ne), Hp1'; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
    assert (Hp2_1 : p2 (tr_role k 1) = tr_bar1 k :: ActVoteRead (tr_role k 1) (tr_slot tp k (tr_voteA_loc tp 1 p_par)) 4 gen :: ActVoteRead (tr_role k 1) (tr_slot tp k (tr_voteB0_loc tp p_par)) 4 gen :: ActVoteRead (tr_role k 1) (tr_slot tp k (tr_voteB1_loc tp p_par)) 4 gen :: trp_cons_vote_post P k 1 t ++ tail1)
      by (rewrite Hp2'; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
    assert (Hrd_b : tr_ready tp st2 p2 (tr_bar1 k) (pass_barrier p2 (tr_cons_roles k))).
    { unfold tr_bar1; apply tr_ready_bar; [unfold tr_cons_roles; discriminate|]; intros q Hin; unfold tr_cons_roles in Hin; destruct Hin as [<-|[<-|[]]]; eexists; [exact Hp2_0 | exact Hp2_1]. }
    destruct (tr_inv_step tp P Hwf Hpok st2 p2 (tr_bar1 k) _ Hi2 Hrd_b) as [Hne_b Hnext_b].
    destruct (non_trywait_step_some st2 (tr_bar1 k) I Hne_b) as [st3 Hs3].
    set (ks3 := tr_teach tp st2 st3 ks (tr_bar1 k)).
    assert (Hks3 : ks_ok st3 ks3) by (exact (tr_ks_ok_step tp st2 (tr_bar1 k) st3 ks Hs3 (tlk_ks_ok _ _ _ _ Hl2))).
    specialize (Hnext_b st3 Hs3).
    destruct (tr_kn_all_lead_step_mono tp st2 (tr_bar1 k) st3 ks Hs3 (tlk_ks_ok _ _ _ _ Hl2)) as [Hka3 Hkl3].
    assert (Hb_meta : es_n_roles st3 = es_n_roles st2 /\ es_n_slots st3 = es_n_slots st2 /\
                      es_role_threads st3 = es_role_threads st2 /\ es_slots st3 = es_slots st2 /\
                      es_mbars st3 = es_mbars st2 /\ es_unfenced st3 = es_unfenced st2 /\
                      wgmma_q_eq st3 st2).
    { unfold epoch_step in Hs3; destruct (act_wf st2 (tr_bar1 k)); [|discriminate]; unfold tr_bar1 in Hs3; cbn [epoch_step_core] in Hs3;
        destruct (bar_ok st2 _ _ _); [|discriminate]; injection Hs3 as <-;
        set (st2b := bar_bind st2 (tr_bar1_id k) (tr_cons_roles k) 256);
        destruct (bar_sync_keeps_queues st2b (tr_cons_roles k) 0) as (_ & _ & _ & Msl & Mmb & _ & _ & Muf & Mnr & Mns & Mth);
        assert (Hbb : es_n_roles st2b = es_n_roles st2 /\ es_n_slots st2b = es_n_slots st2 /\
                      es_role_threads st2b = es_role_threads st2 /\ es_slots st2b = es_slots st2 /\
                      es_mbars st2b = es_mbars st2 /\ es_unfenced st2b = es_unfenced st2 /\ es_roles st2b = es_roles st2)
          by (unfold st2b, bar_bind; destruct (es_bars st2 (tr_bar1_id k)); repeat split);
        destruct Hbb as (B1_ & B2_ & B3_ & B4_ & B5_ & B6_ & B7_);
        split_and; try congruence;
        intro q0; destruct (bar_sync_keeps_queues st2b (tr_cons_roles k) q0) as (Mq & Mp & _);
        rewrite B7_ in Mq, Mp; split; [exact Mq | exact Mp]. }
    destruct Hb_meta as (B1 & B2 & B3 & B4 & B5 & B6 & Bwq3).
    assert (Hks3_eq : kn_done ks3 = kn_done ks /\ kn_now ks3 = kn_now ks /\ kn_env ks3 = kn_env ks /\
                      kn_init ks3 = kn_init ks /\ kn_rf ks3 = kn_rf ks /\ kn_fence ks3 = kn_fence ks /\ kn_px ks3 = kn_px ks)
      by (unfold ks3, tr_bar1, tr_teach; destruct (tr_clustered tp); repeat split).
    destruct Hks3_eq as (K3d & K3n & K3e & K3i & K3rf & K3f & K3px).
    assert (Hbar1_acc : forall c1 c2, c1 < 2 -> c2 < 2 -> own_epoch st2 (tr_role k c1) <= count_of (kn_all ks3 (tr_role k c2)) (FAcc (tr_role k c1))).
    { intros c1 c2 Hc1 Hc2;
        assert (Hin1 : In (tr_role k c1) (tr_cons_roles k)) by (unfold tr_cons_roles; destruct c1 as [|[|?]]; cbn; auto; lia);
        assert (Hin2 : In (tr_role k c2) (tr_cons_roles k)) by (unfold tr_cons_roles; destruct c2 as [|[|?]]; cbn; auto; lia);
        unfold ks3, tr_bar1, tr_teach; destruct (tr_clustered tp);
          (cbn [cluster_teach_mc cluster_teach teach set_kn kn_all];
           rewrite (proj2 (nat_in_list_true_iff _ _) Hin2);
           eapply Nat.le_trans; [apply count_of_role_gives_acc | apply (count_of_fold_join_ge_in _ _ _ (tr_role k c1) _ Hin1)]). }
    assert (Hl3 : tr_lock_inv t C st3 ks3).
    { constructor; try exact Hks3; try (rewrite B1, B2, B3; exact (tlk_meta _ _ _ _ Hl2)); try (rewrite B6; exact (tlk_unfenced _ _ _ _ Hl2));
        try (intro s0; rewrite B4; exact (tlk_no_gen _ _ _ _ Hl2 s0)); try (rewrite K3i; exact (tlk_inits _ _ _ _ Hl2)).
      - intros e v Hin; rewrite K3e in Hin; pose proof (tlk_env_bound _ _ _ _ Hl2 e v Hin); pose proof (epoch_step_own_epoch_mono st2 (tr_bar1 k) st3 env_r Hs3); lia.
      - intros q0 Hq0 k0 r0 Hk0 Hr0; destruct (tlk_all_mbar _ _ _ _ Hl2 q0 Hq0 k0 r0 Hk0 Hr0) as (X1 & X2 & X3 & X4);
          split_and;
          [eapply knows_mbar_mono; [rewrite K3i; reflexivity | apply Hka3 | exact X1]
          |eapply knows_mbar_mono; [rewrite K3i; reflexivity | apply Hka3 | exact X2]
          |eapply knows_mbar_mono; [rewrite K3i; reflexivity | apply Hkl3 | exact X3]
          |eapply knows_mbar_mono; [rewrite K3i; reflexivity | apply Hkl3 | exact X4]].
      - intros k0 r0 Hk0 Hr0; rewrite B5; exact (tlk_full_ph _ _ _ _ Hl2 k0 r0 Hk0 Hr0).
      - intros k0 r0 Hk0 Hr0; rewrite B5, K3d; destruct (tlk_empty_ph _ _ _ _ Hl2 k0 r0 Hk0 Hr0) as (mb & Emb & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8);
          exists mb; split_and; try assumption; intros p' Ep'; destruct (E8 p' Ep') as (X1 & X2 & X3 & X4 & X5); split_and; try assumption;
          [intros x Hx; unfold knows_readers, knows_read_fences; rewrite B4, K3rf; exact (X4 x Hx)
          |intros Hcl x Hx; unfold knows_readers, knows_read_fences; rewrite B4, K3rf; exact (X5 Hcl x Hx)].
      - intros k0 r0 Hk0 Hr0; eapply Nat.le_trans; [exact (tlk_prod_know _ _ _ _ Hl2 k0 r0 Hk0 Hr0) | apply le_n_S, Hkl3].
      - intros k0 c0 r0 Hk0 Hc0 Hr0; eapply Nat.le_trans; [exact (tlk_cons_know _ _ _ _ Hl2 k0 c0 r0 Hk0 Hc0 Hr0) | apply Hka3].
      - intros k0 r0 x Hk0 Hr0 Hx; cbv zeta; rewrite B4, K3rf, K3f, K3e; exact (tlk_raw_slot _ _ _ _ Hl2 k0 r0 x Hk0 Hr0 Hx).
      - intros k0 c0 s0 isB0 Hk0 Hc0 Hs0; cbv zeta; rewrite B4; destruct (tlk_op_slot _ _ _ _ Hl2 k0 c0 s0 isB0 Hk0 Hc0 Hs0) as [Ow Or]; split.
        + intros wr we Hw; destruct (Ow wr we Hw) as [-> Hwe]; split; [reflexivity | intros c' Hc'; eapply Nat.le_trans; [exact (Hwe c' Hc') | apply Hka3]].
        + intros rr re Hin; destruct (Or rr re Hin) as (c' & Hc' & Err & Hle & Hkn); exists c'; pose proof (epoch_step_own_epoch_mono st2 (tr_bar1 k) st3 rr Hs3);
            split_and; try assumption; try lia; intros Hcond c2 Hc2; eapply Nat.le_trans; [exact (Hkn Hcond c2 Hc2) | apply Hka3].
      - intros k0 c0 Hk0 Hc0; destruct (Bwq3 (tr_role k0 c0)) as [Hq Hp]; rewrite Hq, Hp; exact (tlk_wq _ _ _ _ Hl2 k0 c0 Hk0 Hc0). }
    (* Helper: one consumer VoteRead A/B0/B1 + post scalars *)
    assert (Hrd_post : forall c st_i p_i tl, c < 2 ->
      tr_inv tp P st_i p_i -> tr_lock_inv t C st_i ks3 ->
      p_i (tr_role k c) = ActVoteRead (tr_role k c) (tr_slot tp k (tr_voteA_loc tp c p_par)) 4 gen ::
        ActVoteRead (tr_role k c) (tr_slot tp k (tr_voteB0_loc tp p_par)) 4 gen ::
        ActVoteRead (tr_role k c) (tr_slot tp k (tr_voteB1_loc tp p_par)) 4 gen ::
        trp_cons_vote_post P k c t ++ tl ->
      exists tr_o st_o p_o,
        tr_ksched tp st_i ks3 p_i tr_o st_o ks3 p_o /\
        tr_inv tp P st_o p_o /\ tr_lock_inv t C st_o ks3 /\
        (forall q, p_o q = set_prog p_i (tr_role k c) tl q) /\
        (forall k0 c0 s0 (isB0 : bool), k0 < NC -> c0 < 2 -> s0 < OP -> es_slots st_o (tr_slot tp k0 (if isB0 return slot_id then tr_opB_loc tp c0 s0 else tr_opA_loc tp c0 s0)) = es_slots st_i (tr_slot tp k0 (if isB0 return slot_id then tr_opB_loc tp c0 s0 else tr_opA_loc tp c0 s0))) /\
        (forall q0, own_epoch st_i q0 <= own_epoch st_o q0) /\
        wgmma_q_eq st_o st_i).
    { intros c st_i p_i tl Hc Hii Hli Hpi.
      set (tl_a := ActVoteRead (tr_role k c) (tr_slot tp k (tr_voteB0_loc tp p_par)) 4 gen ::
        ActVoteRead (tr_role k c) (tr_slot tp k (tr_voteB1_loc tp p_par)) 4 gen ::
        trp_cons_vote_post P k c t ++ tl).
      set (tl_b := ActVoteRead (tr_role k c) (tr_slot tp k (tr_voteB1_loc tp p_par)) 4 gen ::
        trp_cons_vote_post P k c t ++ tl).
      set (tl_c := trp_cons_vote_post P k c t ++ tl).
      destruct (Hvote_act c c false true st_i ks3 p_i tl_a Hc Hc Hii Hli Hpi) as (st_a & Hka & Hia & Hla & Sla & Owna & Wqa).
      assert (Hp_a : set_prog p_i (tr_role k c) tl_a (tr_role k c) = ActVoteRead (tr_role k c) (tr_slot tp k (tr_voteB_loc tp 0 p_par)) 4 gen :: tl_b)
        by (unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
      destruct (Hvote_act c 0 true true st_a ks3 (set_prog p_i (tr_role k c) tl_a) tl_b Hc ltac:(lia) Hia Hla Hp_a) as (st_b & Hkb & Hib & Hlb & Slb & Ownb & Wqb).
      assert (Hp_b : set_prog (set_prog p_i (tr_role k c) tl_a) (tr_role k c) tl_b (tr_role k c) = ActVoteRead (tr_role k c) (tr_slot tp k (tr_voteB_loc tp 1 p_par)) 4 gen :: tl_c)
        by (unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
      destruct (Hvote_act c 1 true true st_b ks3 (set_prog (set_prog p_i (tr_role k c) tl_a) (tr_role k c) tl_b) tl_c Hc ltac:(lia) Hib Hlb Hp_b) as (st_c & Hkc & Hic & Hlc & Slc & Ownc & Wqc).
      assert (Hp_c : set_prog (set_prog (set_prog p_i (tr_role k c) tl_a) (tr_role k c) tl_b) (tr_role k c) tl_c (tr_role k c) = trp_cons_vote_post P k c t ++ tl)
        by (unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
      destruct (tr_ksched_sc_list (tr_role k c) _ st_c ks3 _ tl Hic (trp_Hcons_vote_post tp P Hpok k c t Hk Hc Ht) Hp_c)
        as (tr_d & st_d & p_d & Hkd & Hid & Hpd & D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8).
      assert (Hld : tr_lock_inv t C st_d ks3).
      { constructor; try (rewrite D1, D2, D3; exact (tlk_meta _ _ _ _ Hlc)); try (rewrite D7; exact (tlk_unfenced _ _ _ _ Hlc));
          try (intro s0; rewrite D4; exact (tlk_no_gen _ _ _ _ Hlc s0));
          try exact (tlk_inits _ _ _ _ Hlc); try exact (tlk_all_mbar _ _ _ _ Hlc);
          try exact (tlk_prod_know _ _ _ _ Hlc); try exact (tlk_cons_know _ _ _ _ Hlc).
        - apply (ks_ok_lift_state st_c st_d ks3); [intro q; rewrite D8; lia | intro m; unfold phase_of; rewrite D5; lia | exact D1 | exact (tlk_ks_ok _ _ _ _ Hlc)].
        - intros e v Hin; rewrite D8; exact (tlk_env_bound _ _ _ _ Hlc e v Hin).
        - intros k0 r0 Hk0 Hr0; rewrite D5; exact (tlk_full_ph _ _ _ _ Hlc k0 r0 Hk0 Hr0).
        - intros k0 r0 Hk0 Hr0; rewrite D5; destruct (tlk_empty_ph _ _ _ _ Hlc k0 r0 Hk0 Hr0) as (mb & Emb & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8);
            exists mb; split_and; try assumption; intros p' Ep'; destruct (E8 p' Ep') as (X1 & X2 & X3 & X4 & X5); split_and; try assumption;
            [intros x Hx; unfold knows_readers; rewrite D4; exact (X4 x Hx) | intros Hcl x Hx; unfold knows_readers; rewrite D4; exact (X5 Hcl x Hx)].
        - intros k0 r0 x Hk0 Hr0 Hx; cbv zeta; rewrite D4; exact (tlk_raw_slot _ _ _ _ Hlc k0 r0 x Hk0 Hr0 Hx).
        - intros k0 c0 s0 isB0 Hk0 Hc0 Hs0; cbv zeta; rewrite D4; destruct (tlk_op_slot _ _ _ _ Hlc k0 c0 s0 isB0 Hk0 Hc0 Hs0) as [Ow Or];
            split; [exact Ow | intros rr re Hin; destruct (Or rr re Hin) as (c' & Hc' & Err & Hle & Hkn); exists c'; rewrite D8; split_and; assumption].
        - intros k0 c0 Hk0 Hc0; destruct (D6 (tr_role k0 c0)) as [Hq Hp]; rewrite Hq, Hp; exact (tlk_wq _ _ _ _ Hlc k0 c0 Hk0 Hc0). }
      eexists; exists st_d, p_d; split_and; try assumption.
      - eapply tr_ksched_trans; [exact Hka | eapply tr_ksched_trans; [exact Hkb | eapply tr_ksched_trans; [exact Hkc | exact Hkd]]].
      - intro q; rewrite Hpd; unfold set_prog; destruct (q =? tr_role k c); reflexivity.
      - intros k0 c0 s0 isB0 Hk0 Hc0 Hs0; rewrite D4,
          (Slc _ (fun Heq => Hvote_ne_op 1 true k0 c0 s0 isB0 ltac:(lia) Hc0 Hs0 (eq_sym Heq))),
          (Slb _ (fun Heq => Hvote_ne_op 0 true k0 c0 s0 isB0 ltac:(lia) Hc0 Hs0 (eq_sym Heq))),
          (Sla _ (fun Heq => Hvote_ne_op c false k0 c0 s0 isB0 Hc Hc0 Hs0 (eq_sym Heq))); reflexivity.
      - intro q0; pose proof (Owna q0); pose proof (Ownb q0); pose proof (Ownc q0); rewrite D8; lia.
      - exact (wgmma_q_eq_trans st_i st_c st_d D6 (wgmma_q_eq_trans st_i st_b st_c Wqc (wgmma_q_eq_trans st_i st_a st_b Wqb Wqa))). }
    set (p3 := pass_barrier p2 (tr_cons_roles k)).
    assert (Hp3_0 : p3 (tr_role k 0) = ActVoteRead (tr_role k 0) (tr_slot tp k (tr_voteA_loc tp 0 p_par)) 4 gen :: ActVoteRead (tr_role k 0) (tr_slot tp k (tr_voteB0_loc tp p_par)) 4 gen :: ActVoteRead (tr_role k 0) (tr_slot tp k (tr_voteB1_loc tp p_par)) 4 gen :: trp_cons_vote_post P k 0 t ++ tail0)
      by (unfold p3, pass_barrier, tr_cons_roles, nat_in_list; cbn [existsb]; rewrite Nat.eqb_refl, Hp2_0; reflexivity).
    assert (Hp3_1 : p3 (tr_role k 1) = ActVoteRead (tr_role k 1) (tr_slot tp k (tr_voteA_loc tp 1 p_par)) 4 gen :: ActVoteRead (tr_role k 1) (tr_slot tp k (tr_voteB0_loc tp p_par)) 4 gen :: ActVoteRead (tr_role k 1) (tr_slot tp k (tr_voteB1_loc tp p_par)) 4 gen :: trp_cons_vote_post P k 1 t ++ tail1)
      by (unfold p3, pass_barrier, tr_cons_roles, nat_in_list; cbn [existsb]; rewrite Nat.eqb_refl, Bool.orb_true_r, Hp2_1; reflexivity).
    destruct (Hrd_post 0 st3 p3 tail0 ltac:(lia) Hnext_b Hl3 Hp3_0) as (tr4 & st4 & p4 & Hk4 & Hi4 & Hl4 & Hp4' & Sl4 & Own4 & Wq4).
    assert (Hp4_1 : p4 (tr_role k 1) = ActVoteRead (tr_role k 1) (tr_slot tp k (tr_voteA_loc tp 1 p_par)) 4 gen :: ActVoteRead (tr_role k 1) (tr_slot tp k (tr_voteB0_loc tp p_par)) 4 gen :: ActVoteRead (tr_role k 1) (tr_slot tp k (tr_voteB1_loc tp p_par)) 4 gen :: trp_cons_vote_post P k 1 t ++ tail1)
      by (rewrite Hp4'; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); exact Hp3_1).
    destruct (Hrd_post 1 st4 p4 tail1 ltac:(lia) Hi4 Hl4 Hp4_1) as (tr5 & st5 & p5 & Hk5 & Hi5 & Hl5 & Hp5' & Sl5 & Own5 & Wq5).
    exists (tr1 ++ tr2 ++ [(tr_bar1 k, tr_act_phase tp st2 (tr_bar1 k))] ++ tr4 ++ tr5), st5, ks3, p5; split_and; try assumption.
    - eapply tr_ksched_trans; [exact Hk1 | eapply tr_ksched_trans; [exact Hk2 | eapply tr_ksched_trans; [apply tr_ksched_one; [exact Hrd_b | exact Hs3 | unfold tr_needs_met, tr_bar1; destruct (tr_clustered tp); reflexivity] | eapply tr_ksched_trans; [exact Hk4 | exact Hk5]]]].
    - rewrite Hp5'; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hr01_ne), Hp4'; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
    - rewrite Hp5'; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
    - intros q Hq0 Hq1; rewrite Hp5'; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hq1), Hp4'; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hq0);
        unfold p3, pass_barrier, tr_cons_roles, nat_in_list; cbn [existsb]; rewrite (proj2 (Nat.eqb_neq _ _) Hq0), (proj2 (Nat.eqb_neq _ _) Hq1); cbn [orb];
        rewrite Hp2'; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hq1), Hp1'; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hq0); reflexivity.
    - intros c1 c2 Hc1 Hc2; pose proof (Own1 (tr_role k c1)); pose proof (Own2 (tr_role k c1)); pose proof (Hbar1_acc c1 c2 Hc1 Hc2); lia.
    - intros k0 c0 s0 isB0 Hk0 Hc0 Hs0 ls_; unfold ls_; clear ls_; destruct isB0; cbv iota;
        [rewrite (Sl5 k0 c0 s0 true Hk0 Hc0 Hs0), (Sl4 k0 c0 s0 true Hk0 Hc0 Hs0), B4, (Sl2 k0 c0 s0 true Hk0 Hc0 Hs0), (Sl1 k0 c0 s0 true Hk0 Hc0 Hs0); reflexivity
        |rewrite (Sl5 k0 c0 s0 false Hk0 Hc0 Hs0), (Sl4 k0 c0 s0 false Hk0 Hc0 Hs0), B4, (Sl2 k0 c0 s0 false Hk0 Hc0 Hs0), (Sl1 k0 c0 s0 false Hk0 Hc0 Hs0); reflexivity].
    - intro q; pose proof (Own1 q); pose proof (Own2 q); pose proof (epoch_step_own_epoch_mono st2 (tr_bar1 k) st3 q Hs3); pose proof (Own4 q); pose proof (Own5 q); lia.
    - exact (wgmma_q_eq_trans st st4 st5 Wq5 (wgmma_q_eq_trans st st3 st4 Wq4 (wgmma_q_eq_trans st st2 st3 Bwq3 (wgmma_q_eq_trans st st1 st2 Wq2 Wq1)))).
  Qed.

  (** Helper: run a single consumer-private epilogue item [it] preserving [tr_lock_inv t' 0]. *)
  Lemma tr_know_epi_item : forall k c it t' st ks p tail,
    k < NC -> c < 2 ->
    tr_epi_item_ok tp k c it ->
    tr_inv tp P st p ->
    tr_lock_inv t' 0 st ks ->
    p (tr_role k c) = tr_epi_item_acts tp k c it ++ tail ->
    exists tr st' ks' p',
      tr_ksched tp st ks p tr st' ks' p' /\
      tr_inv tp P st' p' /\
      tr_lock_inv t' 0 st' ks' /\
      (forall q, p' q = set_prog p (tr_role k c) tail q).
  Proof.
    intros k c it t' st ks p tail Hk Hc Hok Hinv Hlk Hpr.
    destruct it as [acts | pre_sc wr_sc post_sc]; cbn [tr_epi_item_acts tr_epi_item_ok] in *.
    - destruct (tr_lock_inv_sc (tr_role k c) acts t' 0 st ks p tail Hinv Hlk Hok Hpr) as (tr & st' & p' & Hk1 & Hi1 & Hl1 & Hp1);
        exists tr, st', ks, p'; split_and; assumption.
    - destruct Hok as (Hst_en & Hpre_ok & Hwr_ok & Hpost_ok).
      set (rid := tr_role k c); set (bslot := tr_bulk_slot tp k c); set (cbar := tr_cons_bar k c).
      fold rid bslot cbar in Hpr.
      assert (Hbs_ne_raw : forall k0 r0 x0, r0 < SR -> In x0 (tr_raw_stage_slots tp r0) -> bslot <> tr_slot tp k0 x0).
      { intros k0 r0 x0 Hr0 Hx0 Heq; unfold bslot, tr_bulk_slot in Heq;
          destruct (tr_slot_inj tp P Hwf k (tr_bulk_loc tp c) k0 x0 ltac:(pose proof (tr_bulk_slot_bounds tp P c Hc); unfold tr_S in *; lia) (tr_raw_slot_lt_S tp P r0 x0 Hr0 Hx0) Heq) as [_ El];
          pose proof (tr_bulk_slot_bounds tp P c Hc); pose proof (tr_raw_slot_bounds tp P r0 x0 Hr0 Hx0); lia. }
      assert (Hbs_ne_op : forall k0 c0 s0 (isB : bool), c0 < 2 -> s0 < OP -> bslot <> tr_slot tp k0 (if isB return slot_id then tr_opB_loc tp c0 s0 else tr_opA_loc tp c0 s0)).
      { intros k0 c0 s0 isB Hc0 Hs0 Heq; unfold bslot, tr_bulk_slot in Heq;
          destruct (tr_slot_inj tp P Hwf k (tr_bulk_loc tp c) k0 _ ltac:(pose proof (tr_bulk_slot_bounds tp P c Hc); unfold tr_S in *; lia) (tr_op_slot_lt_S tp P c0 s0 isB Hc0 Hs0) Heq) as [_ El];
          pose proof (tr_bulk_slot_bounds tp P c Hc); pose proof (tr_op_slot_bounds tp P c0 s0 isB Hc0 Hs0); cbv zeta in *; destruct isB; lia. }
      assert (Hbs_lt : bslot < NC * S_) by (unfold bslot, tr_bulk_slot, tr_slot; pose proof (tr_bulk_slot_bounds tp P c Hc); unfold tr_S in *; nia).
      rewrite <- ?app_assoc in Hpr; cbn [app] in Hpr.
      (* 1. pre_sc *)
      destruct (tr_lock_inv_sc rid pre_sc t' 0 st ks p _ Hinv Hlk Hpre_ok Hpr) as (tr1 & st1 & p1 & Hk1 & Hi1 & Hl1 & Hp1).
      (* 2. ActBulkWait rid 0 *)
      set (abw := ActBulkWait rid 0).
      set (tl2 := ActBarSync cbar [rid] 128 :: wr_sc ++ ActGenericWrite rid bslot :: ActFenceProxyAsync rid false :: ActBarSync cbar [rid] 128 :: ActBulkStoreIssue rid [bslot] :: ActBulkCommit rid :: post_sc ++ tail).
      assert (Hp1_r : p1 rid = abw :: tl2) by (rewrite Hp1; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
      assert (Hrd2 : tr_ready tp st1 p1 abw (set_prog p1 rid tl2)) by (eapply tr_ready_role; [exact Hp1_r | reflexivity]).
      destruct (tr_inv_step tp P Hwf Hpok st1 p1 abw _ Hi1 Hrd2) as [Hne2 Hnext2].
      destruct (non_trywait_step_some st1 abw I Hne2) as [st2 Hs2].
      specialize (Hnext2 st2 Hs2).
      assert (Htc2 : tr_teach tp st1 st2 ks abw = ks) by (unfold tr_teach, abw; destruct (tr_clustered tp); reflexivity).
      assert (Hks2 : ks_ok st2 ks) by (pose proof (tr_ks_ok_step tp st1 abw st2 ks Hs2 (tlk_ks_ok _ _ _ _ Hl1)) as H; rewrite Htc2 in H; exact H).
      assert (Hbq1 : rs_bulk_queue (es_roles st1 rid) = [] \/ rs_bulk_queue (es_roles st1 rid) = [[bslot]])
        by (exact (tr_inv_bulk_queue st1 p1 abw tl2 k c Hi1 Hk Hc Hp1_r)).
      assert (Hbw_meta : es_n_roles st2 = es_n_roles st1 /\ es_n_slots st2 = es_n_slots st1 /\
                         es_role_threads st2 = es_role_threads st1 /\ es_mbars st2 = es_mbars st1 /\
                         es_unfenced st2 = es_unfenced st1 /\
                         wgmma_q_eq st2 st1 /\
                         (forall s0, sl_writer (es_slots st2 s0) = sl_writer (es_slots st1 s0) /\
                                     sl_proxy (es_slots st2 s0) = sl_proxy (es_slots st1 s0)) /\
                         (forall s0, s0 <> bslot -> es_slots st2 s0 = es_slots st1 s0) /\
                         (forall q0, own_epoch st1 q0 <= own_epoch st2 q0)).
      { unfold epoch_step in Hs2; destruct (act_wf st1 abw); [|discriminate]; unfold abw in Hs2; cbn [epoch_step_core] in Hs2; injection Hs2 as Hs2_eq.
        set (rs := es_roles st1 rid).
        set (vc' := vc_inc rid (rs_vc rs)).
        set (ret_l := concat (firstn (length (rs_bulk_queue rs) - 0) (rs_bulk_queue rs))).
        set (still_l := rs_bulk_pending rs ++ concat (skipn (length (rs_bulk_queue rs) - 0) (rs_bulk_queue rs))).
        set (st_mid := upd_role st1 rid (mk_role_state vc' (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs) (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs) (skipn (length (rs_bulk_queue rs) - 0) (rs_bulk_queue rs)) (rs_bulk_pending rs))).
        destruct (fold_left_bulk_wait rid (vc' rid) still_l ret_l st_mid) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
        match type of F6 with es_roles ?sf = _ => set (st_f := sf) in *; assert (Hst_eq : st2 = st_f) by (rewrite <- Hs2_eq; reflexivity); rewrite Hst_eq; clear Hst_eq Hs2_eq end.
        assert (Hret_only : forall s0, In s0 ret_l -> s0 = bslot).
        { intros s0 Hin; unfold ret_l, rs in Hin; destruct Hbq1 as [Heq | Heq]; rewrite Heq in Hin; cbn in Hin; [destruct Hin | destruct Hin as [<- | []]; reflexivity]. }
        split_and; try exact F1; try exact F2; try exact F3; try exact F4; try exact F5; try exact F7.
        - intro q0; rewrite F6; unfold st_mid;
            destruct (Nat.eqb_spec q0 rid) as [->|Hne0]; [rewrite upd_role_same; split; reflexivity | rewrite upd_role_other by exact Hne0; split; reflexivity].
        - intros s0 Hs0; apply F8; intro Hin; exact (Hs0 (Hret_only s0 Hin)).
        - intro q0; unfold own_epoch; rewrite F6; unfold st_mid;
            destruct (Nat.eqb_spec q0 rid) as [->|Hne0]; [rewrite upd_role_same; cbn [rs_vc]; unfold vc', vc_inc, rs; rewrite Nat.eqb_refl; lia | rewrite upd_role_other by exact Hne0; lia]. }
      destruct Hbw_meta as (B1 & B2 & B3 & B4 & B5 & Bwq2 & B6 & Bslo & B7).
      assert (Hl2 : tr_lock_inv t' 0 st2 ks).
      { constructor; try exact Hks2; try (rewrite B1, B2, B3; exact (tlk_meta _ _ _ _ Hl1)); try (rewrite B5; exact (tlk_unfenced _ _ _ _ Hl1));
          try exact (tlk_inits _ _ _ _ Hl1); try exact (tlk_all_mbar _ _ _ _ Hl1);
          try exact (tlk_prod_know _ _ _ _ Hl1); try exact (tlk_cons_know _ _ _ _ Hl1).
        - intro s0; rewrite (proj2 (B6 s0)); exact (tlk_no_gen _ _ _ _ Hl1 s0).
        - intros e v Hin; pose proof (tlk_env_bound _ _ _ _ Hl1 e v Hin); pose proof (B7 env_r); lia.
        - intros k0 r0 Hk0 Hr0; rewrite B4; exact (tlk_full_ph _ _ _ _ Hl1 k0 r0 Hk0 Hr0).
        - intros k0 r0 Hk0 Hr0; rewrite B4; destruct (tlk_empty_ph _ _ _ _ Hl1 k0 r0 Hk0 Hr0) as (mb & Emb & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8);
            exists mb; split_and; try assumption; intros p' Ep'; destruct (E8 p' Ep') as (X1 & X2 & X3 & X4 & X5); split_and; try assumption;
            [intros x Hx; unfold knows_readers; rewrite (Bslo _ (fun Heq => Hbs_ne_raw k0 r0 x Hr0 Hx (eq_sym Heq))); exact (X4 x Hx)
            |intros Hcl x Hx; unfold knows_readers; rewrite (Bslo _ (fun Heq => Hbs_ne_raw (1 - k0) r0 x Hr0 Hx (eq_sym Heq))); exact (X5 Hcl x Hx)].
        - intros k0 r0 x Hk0 Hr0 Hx; cbv zeta; rewrite (Bslo _ (fun Heq => Hbs_ne_raw k0 r0 x Hr0 Hx (eq_sym Heq))); exact (tlk_raw_slot _ _ _ _ Hl1 k0 r0 x Hk0 Hr0 Hx).
        - intros k0 c0 s0 isB0 Hk0 Hc0 Hs0; cbv zeta; rewrite (Bslo _ (fun Heq => Hbs_ne_op k0 c0 s0 isB0 Hc0 Hs0 (eq_sym Heq)));
            destruct (tlk_op_slot _ _ _ _ Hl1 k0 c0 s0 isB0 Hk0 Hc0 Hs0) as [Ow Or]; split; [exact Ow|];
            intros rr re Hin; destruct (Or rr re Hin) as (c' & Hc' & Err & Hle & Hkn); exists c'; pose proof (B7 rr); split_and; try assumption; lia.
        - intros k0 c0 Hk0 Hc0; destruct (Bwq2 (tr_role k0 c0)) as [Hq Hp]; rewrite Hq, Hp; exact (tlk_wq _ _ _ _ Hl1 k0 c0 Hk0 Hc0). }
      (* Helper: single-consumer [ActBarSync cbar [rid] 128] *)
      assert (Hcons_bar_step : forall st_i ks_i p_i tl_i,
        tr_inv tp P st_i p_i -> ks_ok st_i ks_i ->
        p_i rid = ActBarSync cbar [rid] 128 :: tl_i ->
        exists st_o ks_o,
          tr_ksched tp st_i ks_i p_i [(ActBarSync cbar [rid] 128, tr_act_phase tp st_i (ActBarSync cbar [rid] 128))] st_o ks_o (pass_barrier p_i [rid]) /\
          tr_inv tp P st_o (pass_barrier p_i [rid]) /\ ks_ok st_o ks_o /\
          (forall q, pass_barrier p_i [rid] q = set_prog p_i rid tl_i q) /\
          es_n_roles st_o = es_n_roles st_i /\ es_n_slots st_o = es_n_slots st_i /\
          es_role_threads st_o = es_role_threads st_i /\ es_slots st_o = es_slots st_i /\
          es_mbars st_o = es_mbars st_i /\ es_unfenced st_o = es_unfenced st_i /\
          wgmma_q_eq st_o st_i /\
          (forall q0, own_epoch st_i q0 <= own_epoch st_o q0) /\
          (forall q0 f, count_of (kn_all ks_i q0) f <= count_of (kn_all ks_o q0) f) /\
          (forall q0 f, count_of (kn_lead ks_i q0) f <= count_of (kn_lead ks_o q0) f) /\
          own_epoch st_i rid <= count_of (kn_all ks_o rid) (FAcc rid) /\
          kn_fence ks_i rid <= count_of (kn_all ks_o rid) (FFence rid) /\
          kn_done ks_o = kn_done ks_i /\ kn_now ks_o = kn_now ks_i /\ kn_env ks_o = kn_env ks_i /\
          kn_init ks_o = kn_init ks_i /\ kn_rf ks_o = kn_rf ks_i /\ kn_fence ks_o = kn_fence ks_i /\ kn_px ks_o = kn_px ks_i).
      { intros st_i ks_i p_i tl_i Hii Hksi Hpi.
        set (ab := ActBarSync cbar [rid] 128).
        assert (Hrdb : tr_ready tp st_i p_i ab (pass_barrier p_i [rid]))
          by (unfold ab; apply tr_ready_bar; [discriminate | intros q [<-|[]]; exists tl_i; exact Hpi]).
        destruct (tr_inv_step tp P Hwf Hpok st_i p_i ab _ Hii Hrdb) as [Hneb Hnextb].
        destruct (non_trywait_step_some st_i ab I Hneb) as [st_o Hso].
        set (ks_o := tr_teach tp st_i st_o ks_i ab).
        assert (Hkso : ks_ok st_o ks_o) by (exact (tr_ks_ok_step tp st_i ab st_o ks_i Hso Hksi)).
        specialize (Hnextb st_o Hso).
        destruct (tr_kn_all_lead_step_mono tp st_i ab st_o ks_i Hso Hksi) as [Hkao Hklo].
        assert (Hbm : es_n_roles st_o = es_n_roles st_i /\ es_n_slots st_o = es_n_slots st_i /\
                      es_role_threads st_o = es_role_threads st_i /\ es_slots st_o = es_slots st_i /\
                      es_mbars st_o = es_mbars st_i /\ es_unfenced st_o = es_unfenced st_i /\
                      wgmma_q_eq st_o st_i).
        { unfold epoch_step in Hso; destruct (act_wf st_i ab); [|discriminate]; unfold ab in Hso; cbn [epoch_step_core] in Hso;
            destruct (bar_ok st_i _ _ _); [|discriminate]; injection Hso as <-;
            set (st_ib := bar_bind st_i cbar [rid] 128);
            destruct (bar_sync_keeps_queues st_ib [rid] 0) as (_ & _ & _ & Msl & Mmb & _ & _ & Muf & Mnr & Mns & Mth);
            assert (Hbb : es_n_roles st_ib = es_n_roles st_i /\ es_n_slots st_ib = es_n_slots st_i /\
                          es_role_threads st_ib = es_role_threads st_i /\ es_slots st_ib = es_slots st_i /\
                          es_mbars st_ib = es_mbars st_i /\ es_unfenced st_ib = es_unfenced st_i /\ es_roles st_ib = es_roles st_i)
              by (unfold st_ib, bar_bind; destruct (es_bars st_i cbar); repeat split);
            destruct Hbb as (B1_ & B2_ & B3_ & B4_ & B5_ & B6_ & B7_);
            split_and; try congruence;
            intro q0; destruct (bar_sync_keeps_queues st_ib [rid] q0) as (Mq & Mp & _);
            rewrite B7_ in Mq, Mp; split; [exact Mq | exact Mp]. }
        destruct Hbm as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Zwq).
        exists st_o, ks_o; split_and; try assumption;
          try (unfold ks_o, ab, tr_teach; destruct (tr_clustered tp); reflexivity).
        - apply tr_ksched_one; [exact Hrdb | exact Hso | unfold tr_needs_met, ab; destruct (tr_clustered tp); reflexivity].
        - intro q; unfold pass_barrier, set_prog, nat_in_list; cbn [existsb orb]; rewrite Bool.orb_false_r; destruct (Nat.eqb_spec q rid) as [->|]; [rewrite Hpi; reflexivity | reflexivity].
        - intro q0; exact (epoch_step_own_epoch_mono st_i ab st_o q0 Hso).
        - unfold ks_o, ab, tr_teach; destruct (tr_clustered tp);
            (cbn [cluster_teach_mc cluster_teach teach set_kn kn_all fold_left nat_in_list existsb];
             rewrite Nat.eqb_refl; eapply Nat.le_trans; [apply count_of_role_gives_acc | apply count_of_join_ge_l]).
        - unfold ks_o, ab, tr_teach; destruct (tr_clustered tp);
            (cbn [cluster_teach_mc cluster_teach teach set_kn kn_all fold_left nat_in_list existsb];
             rewrite Nat.eqb_refl; eapply Nat.le_trans; [apply count_of_role_gives_fence | apply count_of_join_ge_l]). }
      (* 3. First ActBarSync cbar [rid] 128 *)
      set (p2 := set_prog p1 rid tl2).
      assert (Hp2_r : p2 rid = ActBarSync cbar [rid] 128 :: wr_sc ++ ActGenericWrite rid bslot :: ActFenceProxyAsync rid false :: ActBarSync cbar [rid] 128 :: ActBulkStoreIssue rid [bslot] :: ActBulkCommit rid :: post_sc ++ tail)
        by (unfold p2, set_prog, tl2; rewrite Nat.eqb_refl; reflexivity).
      destruct (Hcons_bar_step st2 ks p2 _ Hnext2 Hks2 Hp2_r)
        as (st3 & ks3 & Hk3 & Hi3 & Hks3 & Hp3 & C1 & C2 & C3 & C4 & C5 & C6 & Cwq3 & Cown & K3a & K3l & K3acc & K3fn & K3d & K3n & K3e & K3i & K3rf & K3f & K3px).
      assert (Hl3 : tr_lock_inv t' 0 st3 ks3).
      { constructor; try exact Hks3; try (rewrite C1, C2, C3; exact (tlk_meta _ _ _ _ Hl2)); try (rewrite C6; exact (tlk_unfenced _ _ _ _ Hl2));
          try (intro s0; rewrite C4; exact (tlk_no_gen _ _ _ _ Hl2 s0)); try (rewrite K3i; exact (tlk_inits _ _ _ _ Hl2)).
        - intros e v Hin; rewrite K3e in Hin; pose proof (tlk_env_bound _ _ _ _ Hl2 e v Hin); pose proof (Cown env_r); lia.
        - intros q0 Hq0 k0 r0 Hk0 Hr0; destruct (tlk_all_mbar _ _ _ _ Hl2 q0 Hq0 k0 r0 Hk0 Hr0) as (X1 & X2 & X3 & X4);
            split_and;
            [eapply knows_mbar_mono; [rewrite K3i; reflexivity | apply K3a | exact X1]
            |eapply knows_mbar_mono; [rewrite K3i; reflexivity | apply K3a | exact X2]
            |eapply knows_mbar_mono; [rewrite K3i; reflexivity | apply K3l | exact X3]
            |eapply knows_mbar_mono; [rewrite K3i; reflexivity | apply K3l | exact X4]].
        - intros k0 r0 Hk0 Hr0; rewrite C5; exact (tlk_full_ph _ _ _ _ Hl2 k0 r0 Hk0 Hr0).
        - intros k0 r0 Hk0 Hr0; rewrite C5, K3d; destruct (tlk_empty_ph _ _ _ _ Hl2 k0 r0 Hk0 Hr0) as (mb & Emb & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8);
            exists mb; split_and; try assumption; intros p' Ep'; destruct (E8 p' Ep') as (X1 & X2 & X3 & X4 & X5); split_and; try assumption;
            [intros x Hx; unfold knows_readers, knows_read_fences; rewrite C4, K3rf; exact (X4 x Hx) | intros Hcl x Hx; unfold knows_readers, knows_read_fences; rewrite C4, K3rf; exact (X5 Hcl x Hx)].
        - intros k0 r0 Hk0 Hr0; eapply Nat.le_trans; [exact (tlk_prod_know _ _ _ _ Hl2 k0 r0 Hk0 Hr0) | apply le_n_S, K3l].
        - intros k0 c0 r0 Hk0 Hc0 Hr0; eapply Nat.le_trans; [exact (tlk_cons_know _ _ _ _ Hl2 k0 c0 r0 Hk0 Hc0 Hr0) | apply K3a].
        - intros k0 r0 x Hk0 Hr0 Hx; cbv zeta; rewrite C4, K3rf, K3f, K3e; exact (tlk_raw_slot _ _ _ _ Hl2 k0 r0 x Hk0 Hr0 Hx).
        - intros k0 c0 s0 isB0 Hk0 Hc0 Hs0; cbv zeta; rewrite C4; destruct (tlk_op_slot _ _ _ _ Hl2 k0 c0 s0 isB0 Hk0 Hc0 Hs0) as [Ow Or]; split.
          + intros wr we Hw; destruct (Ow wr we Hw) as [-> Hwe]; split; [reflexivity | intros c' Hc'; eapply Nat.le_trans; [exact (Hwe c' Hc') | apply K3a]].
          + intros rr re Hin; destruct (Or rr re Hin) as (c' & Hc' & Err & Hle & Hkn); exists c'; pose proof (Cown rr);
              split_and; try assumption; try lia; intros Hcond c2 Hc2; eapply Nat.le_trans; [exact (Hkn Hcond c2 Hc2) | apply K3a].
        - intros k0 c0 Hk0 Hc0; destruct (Cwq3 (tr_role k0 c0)) as [Hq Hp]; rewrite Hq, Hp; exact (tlk_wq _ _ _ _ Hl2 k0 c0 Hk0 Hc0). }
      (* 4. wr_sc *)
      set (p3 := pass_barrier p2 [rid]).
      assert (Hp3_r : p3 rid = wr_sc ++ (ActGenericWrite rid bslot :: ActFenceProxyAsync rid false :: ActBarSync cbar [rid] 128 :: ActBulkStoreIssue rid [bslot] :: ActBulkCommit rid :: post_sc ++ tail))
        by (unfold p3; rewrite Hp3; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
      destruct (tr_ksched_sc_list rid wr_sc st3 ks3 p3 _ Hi3 Hwr_ok Hp3_r)
        as (tr4 & st4 & p4 & Hk4 & Hi4 & Hp4 & D1 & D2 & D3 & D4 & D5 & Dwq4 & D7 & D8).
      assert (Hks4 : ks_ok st4 ks3)
        by (apply (ks_ok_lift_state st3 st4 ks3); [intro q; rewrite D8; lia | intro m; unfold phase_of; rewrite D5; lia | exact D1 | exact Hks3]).
      (* 5. ActGenericWrite rid bslot *)
      set (agw := ActGenericWrite rid bslot).
      set (tl5 := ActFenceProxyAsync rid false :: ActBarSync cbar [rid] 128 :: ActBulkStoreIssue rid [bslot] :: ActBulkCommit rid :: post_sc ++ tail).
      assert (Hp4_r : p4 rid = agw :: tl5) by (rewrite Hp4; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
      assert (Hrd5 : tr_ready tp st4 p4 agw (set_prog p4 rid tl5)) by (eapply tr_ready_role; [exact Hp4_r | reflexivity]).
      destruct (tr_inv_step tp P Hwf Hpok st4 p4 agw _ Hi4 Hrd5) as [Hne5 Hnext5].
      destruct (non_trywait_step_some st4 agw I Hne5) as [st5 Hs5].
      specialize (Hnext5 st5 Hs5).
      assert (Hnm5 : tr_needs_met tp st4 ks3 agw = true).
      { destruct (tr_inv_bulk_slot_owner st2 p2 _ _ k c Hnext2 Hk Hc Hp2_r) as [Bwo Bro]; fold rid bslot in Bwo, Bro.
        assert (Hw5 : knows_writer st4 ks3 (kn_all ks3 rid) bslot = true).
        { unfold knows_writer, role_env; rewrite D1, C1, (proj1 (tlk_meta _ _ _ _ Hl2)), D4, C4.
          destruct (sl_writer (es_slots st2 bslot)) as [[wr we]|] eqn:Ewr; [|reflexivity].
          destruct (Bwo wr we eq_refl) as [-> Hle]; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold rid, tr_role, tr_n_roles_cta; lia);
            unfold knows; apply Nat.leb_le; lia. }
        assert (Hr5 : knows_readers st4 (kn_all ks3 rid) bslot = true).
        { unfold knows_readers; rewrite D4, C4; apply forallb_forall; intros [rr re] Hin; cbn [fst snd];
            destruct (Bro rr re Hin) as [-> Hle]; unfold knows; apply Nat.leb_le; lia. }
        unfold tr_needs_met, cluster_needs_met, needs_met, agw; destruct (tr_clustered tp); rewrite Hw5, Hr5; reflexivity. }
      assert (Htc5 : tr_teach tp st4 st5 ks3 agw = ks3) by (unfold tr_teach, agw; destruct (tr_clustered tp); reflexivity).
      assert (Hks5 : ks_ok st5 ks3) by (pose proof (tr_ks_ok_step tp st4 agw st5 ks3 Hs5 Hks4) as H; rewrite Htc5 in H; exact H).
      assert (Hst5_step : es_n_roles st5 = es_n_roles st4 /\ es_n_slots st5 = es_n_slots st4 /\
                          es_role_threads st5 = es_role_threads st4 /\ es_mbars st5 = es_mbars st4 /\
                          es_unfenced st5 = [] /\
                          wgmma_q_eq st5 st4 /\
                          es_slots st5 bslot = mk_slot_record (Some (rid, S (own_epoch st4 rid))) [] VisGeneric OwnerNone /\
                          (forall s0, s0 <> bslot -> es_slots st5 s0 = es_slots st4 s0) /\
                          own_epoch st5 rid = S (own_epoch st4 rid) /\
                          (forall q0, own_epoch st4 q0 <= own_epoch st5 q0)).
      { assert (Hown_m : forall q0, own_epoch st4 q0 <= own_epoch st5 q0) by (intro q0; exact (epoch_step_own_epoch_mono st4 agw st5 q0 Hs5)).
        unfold epoch_step in Hs5; destruct (act_wf st4 agw); [|discriminate]; unfold agw in Hs5; cbn [epoch_step_core] in Hs5;
          destruct (slot_writable_by _ _); [|discriminate]; injection Hs5 as <-;
          cbn [es_n_roles es_n_slots es_role_threads es_mbars es_unfenced es_slots upd_slot upd_role];
          rewrite D7, (tlk_unfenced _ _ _ _ Hl3); split_and; try reflexivity; try exact Hown_m.
        - intro q0; cbn [es_roles upd_slot]; destruct (Nat.eqb_spec q0 rid) as [->|Hne0]; [rewrite upd_role_same; split; reflexivity | rewrite upd_role_other by exact Hne0; split; reflexivity].
        - rewrite Nat.eqb_refl; unfold vc_inc, own_epoch; rewrite Nat.eqb_refl; reflexivity.
        - intros s0 Hs0; rewrite (proj2 (Nat.eqb_neq _ _) Hs0); reflexivity.
        - unfold own_epoch; cbn [es_roles upd_slot]; rewrite upd_role_same; cbn [rs_vc set_role_vc]; unfold vc_inc; rewrite Nat.eqb_refl; reflexivity. }
      destruct Hst5_step as (E1 & E2 & E3 & E4 & E5 & Ewq5 & Eslb & Eslo & Eown_r & Eown).
      (* 6. ActFenceProxyAsync rid false *)
      set (afp := ActFenceProxyAsync rid false); set (p5 := set_prog p4 rid tl5).
      set (tl6 := ActBarSync cbar [rid] 128 :: ActBulkStoreIssue rid [bslot] :: ActBulkCommit rid :: post_sc ++ tail).
      assert (Hp5_r : p5 rid = afp :: tl6) by (unfold p5, set_prog, tl5, tl6; rewrite Nat.eqb_refl; reflexivity).
      assert (Hrd6 : tr_ready tp st5 p5 afp (set_prog p5 rid tl6)) by (eapply tr_ready_role; [exact Hp5_r | reflexivity]).
      destruct (tr_inv_step tp P Hwf Hpok st5 p5 afp _ Hnext5 Hrd6) as [Hne6 Hnext6].
      destruct (non_trywait_step_some st5 afp I Hne6) as [st6 Hs6].
      set (ks6 := tr_teach tp st5 st6 ks3 afp).
      assert (Hks6 : ks_ok st6 ks6) by (exact (tr_ks_ok_step tp st5 afp st6 ks3 Hs6 Hks5)).
      specialize (Hnext6 st6 Hs6).
      assert (Hst6_step : es_n_roles st6 = es_n_roles st5 /\ es_n_slots st6 = es_n_slots st5 /\
                          es_role_threads st6 = es_role_threads st5 /\ es_mbars st6 = es_mbars st5 /\
                          es_roles st6 = es_roles st5 /\ es_unfenced st6 = [] /\
                          es_slots st6 bslot = mk_slot_record (Some (rid, S (own_epoch st4 rid))) [] VisBoth OwnerNone /\
                          (forall s0, s0 <> bslot -> es_slots st6 s0 = es_slots st5 s0)).
      { unfold epoch_step in Hs6; destruct (act_wf st5 afp); [|discriminate]; unfold afp in Hs6; cbn [epoch_step_core] in Hs6;
          injection Hs6 as Hs6_eq.
        set (vc5 := rs_vc (es_roles st5 rid)).
        assert (Hfl_m : forall sl_l s_init,
          let sf := fold_left (fun acc s0 => let sl := es_slots acc s0 in
            match sl_proxy sl, sl_writer sl with
            | VisGeneric, Some (wr, we) => if (wr =? rid) && vc_happens_after vc5 wr we then upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl)) else acc
            | _, _ => acc end) sl_l s_init in
          es_n_roles sf = es_n_roles s_init /\ es_n_slots sf = es_n_slots s_init /\
          es_role_threads sf = es_role_threads s_init /\ es_mbars sf = es_mbars s_init /\
          es_roles sf = es_roles s_init /\ es_unfenced sf = es_unfenced s_init).
        { induction sl_l as [|y ys IHl]; intro s_init; cbn [fold_left]; [repeat split|].
          destruct (sl_proxy (es_slots s_init y)); try apply IHl; destruct (sl_writer (es_slots s_init y)) as [[wr we]|]; try apply IHl;
          destruct ((wr =? rid) && vc_happens_after vc5 wr we); exact (IHl _). }
        assert (Hfl_s : forall sl_l s_init s0, NoDup sl_l ->
          es_slots (fold_left (fun acc y => let sl := es_slots acc y in
            match sl_proxy sl, sl_writer sl with
            | VisGeneric, Some (wr, we) => if (wr =? rid) && vc_happens_after vc5 wr we then upd_slot acc y (mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl)) else acc
            | _, _ => acc end) sl_l s_init) s0 =
          if nat_in_list s0 sl_l then
            match sl_proxy (es_slots s_init s0), sl_writer (es_slots s_init s0) with
            | VisGeneric, Some (wr, we) => if (wr =? rid) && vc_happens_after vc5 wr we then mk_slot_record (sl_writer (es_slots s_init s0)) (sl_readers (es_slots s_init s0)) VisBoth (sl_owner (es_slots s_init s0)) else es_slots s_init s0
            | _, _ => es_slots s_init s0 end
          else es_slots s_init s0).
        { induction sl_l as [|y ys IHl]; intros s_init s0 Hnd; cbn [fold_left nat_in_list existsb]; [reflexivity|].
          inversion Hnd as [|? ? Hni Hntl]; subst; rewrite IHl by exact Hntl.
          destruct (Nat.eqb_spec s0 y) as [->|Hne]; cbn [orb];
            [rewrite (proj2 (nat_in_list_false_iff _ _) Hni); destruct (sl_proxy (es_slots s_init y)); try reflexivity;
             destruct (sl_writer (es_slots s_init y)) as [[wr we]|]; try reflexivity;
             destruct ((wr =? rid) && vc_happens_after vc5 wr we); [cbn [es_slots upd_slot]; rewrite Nat.eqb_refl; reflexivity | reflexivity]
            |fold (nat_in_list s0 ys); destruct (sl_proxy (es_slots s_init y)); try reflexivity;
             destruct (sl_writer (es_slots s_init y)) as [[wr we]|]; try reflexivity;
             destruct ((wr =? rid) && vc_happens_after vc5 wr we); try reflexivity;
             destruct (nat_in_list s0 ys); cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq s0 y) Hne); reflexivity]. }
        destruct (Hfl_m (seq 0 (es_n_slots st5)) st5) as (Z1 & Z2 & Z3 & Z4 & Z5 & _).
        rewrite <- Hs6_eq; cbn [es_n_roles es_n_slots es_role_threads es_mbars es_roles es_unfenced es_slots set_unfenced].
        split_and; try exact Z1; try exact Z2; try exact Z3; try exact Z4; try exact Z5.
        - unfold unfenced_clear; rewrite E5; reflexivity.
        - etransitivity; [exact (Hfl_s (seq 0 (es_n_slots st5)) st5 bslot (seq_NoDup _ _))|];
            rewrite (proj2 (nat_in_list_true_iff bslot (seq 0 (es_n_slots st5))) ltac:(apply in_seq; rewrite E2, D2, (proj1 (proj2 (tlk_meta _ _ _ _ Hl3))); lia));
            rewrite Eslb; cbn [sl_proxy sl_writer sl_readers sl_owner]; rewrite Nat.eqb_refl;
            replace (vc_happens_after vc5 rid (S (own_epoch st4 rid))) with true by (symmetry; unfold vc_happens_after, vc5; rewrite <- Eown_r; apply Nat.leb_refl); reflexivity.
        - intros s0 Hs0; etransitivity; [exact (Hfl_s (seq 0 (es_n_slots st5)) st5 s0 (seq_NoDup _ _))|];
            destruct (nat_in_list s0 _); [|reflexivity];
            rewrite (Eslo s0 Hs0), D4; destruct (sl_proxy (es_slots st3 s0)) eqn:Ep; try reflexivity;
            exfalso; exact (tlk_no_gen _ _ _ _ Hl3 s0 Ep). }
      destruct Hst6_step as (F1 & F2 & F3 & F4 & F5 & F6 & Fslb & Fslo).
      assert (Hks6_eq : kn_all ks6 = kn_all ks3 /\ kn_lead ks6 = kn_lead ks3 /\ kn_done ks6 = kn_done ks3 /\
                        kn_now ks6 = kn_now ks3 /\ kn_env ks6 = kn_env ks3 /\ kn_init ks6 = kn_init ks3 /\
                        kn_rf ks6 = kn_rf ks3 /\
                        kn_fence ks6 rid = S (kn_fence ks3 rid) /\
                        (forall q0, kn_fence ks3 q0 <= kn_fence ks6 q0) /\
                        kn_px ks6 bslot = Some (rid, S (kn_fence ks3 rid))).
      { unfold ks6, afp, tr_teach; destruct (tr_clustered tp);
          cbn [cluster_teach_mc cluster_teach teach set_fence fence_reads kn_all kn_lead kn_done kn_now kn_env kn_init kn_rf kn_fence kn_px];
          rewrite E5; cbn [existsb]; unfold upd; split_and; try reflexivity;
          try (rewrite Nat.eqb_refl; reflexivity);
          try (intro q0; destruct (Nat.eqb_spec q0 rid) as [->|]; lia);
          rewrite Eslb, Fslb; reflexivity. }
      destruct Hks6_eq as (K6a & K6l & K6d & K6n & K6e & K6i & K6rf & K6fr & K6fm & K6pxb).
      (* 7. Second ActBarSync cbar [rid] 128 *)
      set (p6 := set_prog p5 rid tl6).
      assert (Hp6_r : p6 rid = ActBarSync cbar [rid] 128 :: ActBulkStoreIssue rid [bslot] :: ActBulkCommit rid :: post_sc ++ tail)
        by (unfold p6, set_prog, tl6; rewrite Nat.eqb_refl; reflexivity).
      destruct (Hcons_bar_step st6 ks6 p6 _ Hnext6 Hks6 Hp6_r)
        as (st7 & ks7 & Hk7 & Hi7 & Hks7 & Hp7 & G1 & G2 & G3 & G4 & G5 & G6 & Gwq7 & Gown & K7a & K7l & K7acc & K7fn & K7d & K7n & K7e & K7i & K7rf & K7f & K7px).
      (* 8. ActBulkStoreIssue rid [bslot] *)
      set (abs := ActBulkStoreIssue rid [bslot]); set (p7 := pass_barrier p6 [rid]).
      set (tl8 := ActBulkCommit rid :: post_sc ++ tail).
      assert (Hp7_r : p7 rid = abs :: tl8) by (unfold p7; rewrite Hp7; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
      assert (Hrd8 : tr_ready tp st7 p7 abs (set_prog p7 rid tl8)) by (eapply tr_ready_role; [exact Hp7_r | reflexivity]).
      destruct (tr_inv_step tp P Hwf Hpok st7 p7 abs _ Hi7 Hrd8) as [Hne8 Hnext8].
      destruct (non_trywait_step_some st7 abs I Hne8) as [st8 Hs8].
      specialize (Hnext8 st8 Hs8).
      assert (Hnm8 : tr_needs_met tp st7 ks7 abs = true).
      { assert (Hne_env : rid <> role_env st7) by (unfold role_env; rewrite G1, F1, E1, D1, (proj1 (tlk_meta _ _ _ _ Hl3)); unfold rid, tr_role, tr_n_roles_cta; lia).
        assert (Hw8 : knows_writer st7 ks7 (kn_all ks7 rid) bslot = true).
        { unfold knows_writer; rewrite G4, Fslb; cbn [sl_writer]; rewrite (proj2 (Nat.eqb_neq _ _) Hne_env);
            unfold knows; apply Nat.leb_le; unfold own_epoch in K7acc; rewrite F5 in K7acc; change (rs_vc (es_roles st5 rid) rid) with (own_epoch st5 rid) in K7acc; lia. }
        assert (Hf8 : knows_fence st7 ks7 (kn_all ks7 rid) bslot = true).
        { unfold knows_fence; rewrite G4, Fslb, K7px, K6pxb; cbn [sl_writer]; rewrite (proj2 (Nat.eqb_neq _ _) Hne_env);
            cbn [orb]; unfold knows; apply Nat.leb_le; lia. }
        unfold tr_needs_met, cluster_needs_met, needs_met, abs; destruct (tr_clustered tp); cbn [forallb]; rewrite Bool.andb_true_r, Hw8, Hf8; reflexivity. }
      assert (Htc8 : tr_teach tp st7 st8 ks7 abs = ks7) by (unfold tr_teach, abs; destruct (tr_clustered tp); reflexivity).
      assert (Hks8 : ks_ok st8 ks7) by (pose proof (tr_ks_ok_step tp st7 abs st8 ks7 Hs8 Hks7) as H; rewrite Htc8 in H; exact H).
      assert (Hst8_step : es_n_roles st8 = es_n_roles st7 /\ es_n_slots st8 = es_n_slots st7 /\
                          es_role_threads st8 = es_role_threads st7 /\ es_mbars st8 = es_mbars st7 /\
                          es_unfenced st8 = [] /\
                          wgmma_q_eq st8 st7 /\
                          (forall s0, sl_writer (es_slots st8 s0) = sl_writer (es_slots st7 s0) /\
                                      sl_readers (es_slots st8 s0) = sl_readers (es_slots st7 s0) /\
                                      sl_proxy (es_slots st8 s0) = sl_proxy (es_slots st7 s0)) /\
                          (forall q0, own_epoch st8 q0 = own_epoch st7 q0)).
      { unfold epoch_step in Hs8; destruct (act_wf st7 abs); [|discriminate]; unfold abs in Hs8; cbn [epoch_step_core] in Hs8;
          match type of Hs8 with (if ?b then _ else _) = _ => destruct b; [|discriminate] end; injection Hs8 as <-;
          cbn [fold_left es_n_roles es_n_slots es_role_threads es_mbars es_unfenced upd_slot upd_role];
          rewrite G6, F6; split_and; try reflexivity;
          [intro q0; cbn [es_roles upd_slot]; destruct (Nat.eqb_spec q0 rid) as [->|Hne0]; [rewrite upd_role_same; split; reflexivity | rewrite upd_role_other by exact Hne0; split; reflexivity]
          |intro s0; cbn [es_slots upd_slot]; destruct (Nat.eqb_spec s0 bslot) as [->|]; cbn [sl_writer sl_readers sl_proxy]; repeat split
          |intro q0; unfold own_epoch; cbn [es_roles upd_slot]; destruct (Nat.eqb_spec q0 rid) as [->|Hne0]; [rewrite upd_role_same; reflexivity | rewrite upd_role_other by exact Hne0; reflexivity]]. }
      destruct Hst8_step as (H8nr & H8ns & H8th & H8mb & H8uf & H8wq & H8sl & H8own).
      (* 9. ActBulkCommit rid *)
      set (abc := ActBulkCommit rid); set (p8 := set_prog p7 rid tl8).
      assert (Hp8_r : p8 rid = abc :: post_sc ++ tail) by (unfold p8, set_prog, tl8; rewrite Nat.eqb_refl; reflexivity).
      assert (Hrd9 : tr_ready tp st8 p8 abc (set_prog p8 rid (post_sc ++ tail))) by (eapply tr_ready_role; [exact Hp8_r | reflexivity]).
      destruct (tr_inv_step tp P Hwf Hpok st8 p8 abc _ Hnext8 Hrd9) as [Hne9 Hnext9].
      destruct (non_trywait_step_some st8 abc I Hne9) as [st9 Hs9].
      specialize (Hnext9 st9 Hs9).
      assert (Htc9 : tr_teach tp st8 st9 ks7 abc = ks7) by (unfold tr_teach, abc; destruct (tr_clustered tp); reflexivity).
      assert (Hks9 : ks_ok st9 ks7) by (pose proof (tr_ks_ok_step tp st8 abc st9 ks7 Hs9 Hks8) as H; rewrite Htc9 in H; exact H).
      assert (Hst9_step : es_n_roles st9 = es_n_roles st8 /\ es_n_slots st9 = es_n_slots st8 /\
                          es_role_threads st9 = es_role_threads st8 /\ es_slots st9 = es_slots st8 /\
                          es_mbars st9 = es_mbars st8 /\ es_unfenced st9 = [] /\
                          wgmma_q_eq st9 st8 /\
                          (forall q0, own_epoch st9 q0 = own_epoch st8 q0)).
      { unfold epoch_step in Hs9; destruct (act_wf st8 abc); [|discriminate]; unfold abc in Hs9; cbn [epoch_step_core] in Hs9;
          injection Hs9 as <-; cbn [es_n_roles es_n_slots es_role_threads es_slots es_mbars es_unfenced upd_role]; rewrite H8uf; split_and; try reflexivity;
          [intro q0; cbn [es_roles]; destruct (Nat.eqb_spec q0 rid) as [->|Hne0]; [rewrite upd_role_same; split; reflexivity | rewrite upd_role_other by exact Hne0; split; reflexivity]
          |intro q0; unfold own_epoch; cbn [es_roles]; destruct (Nat.eqb_spec q0 rid) as [->|Hne0]; [rewrite upd_role_same; reflexivity | rewrite upd_role_other by exact Hne0; reflexivity]]. }
      destruct Hst9_step as (I1 & I2 & I3 & I4 & I5 & I6 & Iwq9 & I7).
      (* Re-establish tr_lock_inv t' 0 st9 ks7 *)
      assert (Hl9 : tr_lock_inv t' 0 st9 ks7).
      { assert (Hown39 : forall q0, own_epoch st3 q0 <= own_epoch st9 q0).
        { intro q0; rewrite I7, H8own; pose proof (Gown q0); pose proof (Eown q0); rewrite D8 in H0; unfold own_epoch in *; rewrite F5 in H; lia. }
        assert (Hsl39_ne : forall s0, s0 <> bslot -> sl_writer (es_slots st9 s0) = sl_writer (es_slots st3 s0) /\ sl_readers (es_slots st9 s0) = sl_readers (es_slots st3 s0)).
        { intros s0 Hs0; rewrite I4; destruct (H8sl s0) as (X1 & X2 & _); rewrite G4, (Fslo s0 Hs0), (Eslo s0 Hs0), D4 in X1, X2; split; assumption. }
        assert (Hwq39 : wgmma_q_eq st9 st3).
        { assert (Hwq65 : wgmma_q_eq st6 st5) by (intro q0; rewrite F5; split; reflexivity).
          exact (wgmma_q_eq_trans st3 st8 st9 Iwq9 (wgmma_q_eq_trans st3 st7 st8 H8wq (wgmma_q_eq_trans st3 st6 st7 Gwq7 (wgmma_q_eq_trans st3 st5 st6 Hwq65 (wgmma_q_eq_trans st3 st4 st5 Ewq5 Dwq4))))). }
        constructor; try exact Hks9; try (rewrite I1, H8nr, G1, F1, E1, D1, I2, H8ns, G2, F2, E2, D2, I3, H8th, G3, F3, E3, D3; exact (tlk_meta _ _ _ _ Hl3));
          try exact I6; try (rewrite K7i, K6i; exact (tlk_inits _ _ _ _ Hl3)).
        - intro s0; rewrite I4, (proj2 (proj2 (H8sl s0))), G4; destruct (Nat.eq_dec s0 bslot) as [->|Hne0]; [rewrite Fslb; discriminate | rewrite (Fslo s0 Hne0), (Eslo s0 Hne0), D4; exact (tlk_no_gen _ _ _ _ Hl3 s0)].
        - intros e v Hin; rewrite K7e, K6e in Hin; pose proof (tlk_env_bound _ _ _ _ Hl3 e v Hin); pose proof (Hown39 env_r); lia.
        - intros q0 Hq0 k0 r0 Hk0 Hr0; destruct (tlk_all_mbar _ _ _ _ Hl3 q0 Hq0 k0 r0 Hk0 Hr0) as (X1 & X2 & X3 & X4);
            split_and;
            [eapply knows_mbar_mono; [rewrite K7i, K6i; reflexivity | | exact X1]; intro f; rewrite <- K6a; apply K7a
            |eapply knows_mbar_mono; [rewrite K7i, K6i; reflexivity | | exact X2]; intro f; rewrite <- K6a; apply K7a
            |eapply knows_mbar_mono; [rewrite K7i, K6i; reflexivity | | exact X3]; intro f; rewrite <- K6l; apply K7l
            |eapply knows_mbar_mono; [rewrite K7i, K6i; reflexivity | | exact X4]; intro f; rewrite <- K6l; apply K7l].
        - intros k0 r0 Hk0 Hr0; rewrite I5, H8mb, G5, F4, E4, D5; exact (tlk_full_ph _ _ _ _ Hl3 k0 r0 Hk0 Hr0).
        - intros k0 r0 Hk0 Hr0; rewrite I5, H8mb, G5, F4, E4, D5, K7d, K6d;
            destruct (tlk_empty_ph _ _ _ _ Hl3 k0 r0 Hk0 Hr0) as (mb & Emb & X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8);
            exists mb; split_and; try assumption; intros p' Ep'; destruct (X8 p' Ep') as (Y1 & Y2 & Y3 & Y4 & Y5); split_and; try assumption;
            [intros x Hx; unfold knows_readers, knows_read_fences; rewrite (proj2 (Hsl39_ne _ (fun Heq => Hbs_ne_raw k0 r0 x Hr0 Hx (eq_sym Heq)))), K7rf, K6rf; exact (Y4 x Hx)
            |intros Hcl x Hx; unfold knows_readers, knows_read_fences; rewrite (proj2 (Hsl39_ne _ (fun Heq => Hbs_ne_raw (1 - k0) r0 x Hr0 Hx (eq_sym Heq)))), K7rf, K6rf; exact (Y5 Hcl x Hx)].
        - intros k0 r0 Hk0 Hr0; eapply Nat.le_trans; [exact (tlk_prod_know _ _ _ _ Hl3 k0 r0 Hk0 Hr0) | apply le_n_S; rewrite <- K6l; apply K7l].
        - intros k0 c0 r0 Hk0 Hc0 Hr0; eapply Nat.le_trans; [exact (tlk_cons_know _ _ _ _ Hl3 k0 c0 r0 Hk0 Hc0 Hr0) | rewrite <- K6a; apply K7a].
        - intros k0 r0 x Hk0 Hr0 Hx; cbv zeta;
            destruct (Hsl39_ne _ (fun Heq => Hbs_ne_raw k0 r0 x Hr0 Hx (eq_sym Heq))) as [-> ->]; rewrite K7rf, K6rf, K7f, K7e, K6e;
            destruct (tlk_raw_slot _ _ _ _ Hl3 k0 r0 x Hk0 Hr0 Hx) as (R1 & R2 & R3); split_and; try exact R2; try exact R3;
            intros f0 n0 Hin; destruct (R1 f0 n0 Hin) as (c0 & Hc0 & -> & Hlf); exists c0; pose proof (K6fm (tr_role k0 c0)); split_and; try assumption; try reflexivity; lia.
        - intros k0 c0 s0 isB0 Hk0 Hc0 Hs0; cbv zeta;
            destruct (Hsl39_ne _ (fun Heq => Hbs_ne_op k0 c0 s0 isB0 Hc0 Hs0 (eq_sym Heq))) as [-> ->];
            destruct (tlk_op_slot _ _ _ _ Hl3 k0 c0 s0 isB0 Hk0 Hc0 Hs0) as [Ow Or]; split.
          + intros wr we Hw; destruct (Ow wr we Hw) as [-> Hwe]; split; [reflexivity | intros c' Hc'; eapply Nat.le_trans; [exact (Hwe c' Hc') | rewrite <- K6a; apply K7a]].
          + intros rr re Hin; destruct (Or rr re Hin) as (c' & Hc' & Err & Hle & Hkn); exists c'; pose proof (Hown39 rr);
              split_and; try assumption; try lia; intros Hcond c2 Hc2; eapply Nat.le_trans; [exact (Hkn Hcond c2 Hc2) | rewrite <- K6a; apply K7a].
        - intros k0 c0 Hk0 Hc0; destruct (Hwq39 (tr_role k0 c0)) as [Hq Hp]; rewrite Hq, Hp; exact (tlk_wq _ _ _ _ Hl3 k0 c0 Hk0 Hc0). }
      (* 10. post_sc *)
      set (p9 := set_prog p8 rid (post_sc ++ tail)).
      assert (Hp9_r : p9 rid = post_sc ++ tail) by (unfold p9, set_prog; rewrite Nat.eqb_refl; reflexivity).
      destruct (tr_lock_inv_sc rid post_sc t' 0 st9 ks7 p9 tail Hnext9 Hl9 Hpost_ok Hp9_r) as (tr10 & st10 & p10 & Hk10 & Hi10 & Hl10 & Hp10).
      eexists; exists st10, ks7, p10; split_and; try assumption.
      + eapply tr_ksched_trans; [exact Hk1|]; eapply tr_ksched_trans; [eapply tr_ksched_one_eq; [exact Hrd2 | exact Hs2 | unfold tr_needs_met, abw; destruct (tr_clustered tp); reflexivity | exact Htc2]|];
          eapply tr_ksched_trans; [exact Hk3|]; eapply tr_ksched_trans; [exact Hk4|];
          eapply tr_ksched_trans; [eapply tr_ksched_one_eq; [exact Hrd5 | exact Hs5 | exact Hnm5 | exact Htc5]|];
          eapply tr_ksched_trans; [apply tr_ksched_one; [exact Hrd6 | exact Hs6 | unfold tr_needs_met, afp; destruct (tr_clustered tp); reflexivity]|];
          eapply tr_ksched_trans; [exact Hk7|]; eapply tr_ksched_trans; [eapply tr_ksched_one_eq; [exact Hrd8 | exact Hs8 | exact Hnm8 | exact Htc8]|];
          eapply tr_ksched_trans; [eapply tr_ksched_one_eq; [exact Hrd9 | exact Hs9 | unfold tr_needs_met, abc; destruct (tr_clustered tp); reflexivity | exact Htc9] | exact Hk10].
      + intro q; rewrite Hp10; unfold p9, p8, p7, set_prog; destruct (Nat.eqb_spec q rid) as [->|Hne]; [reflexivity|];
          rewrite Hp7; unfold p6, p5, set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hne), Hp4; unfold p3, set_prog;
          rewrite (proj2 (Nat.eqb_neq _ _) Hne), Hp3; unfold p2, set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hne), Hp1;
          unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hne); reflexivity.
  Qed.

  Lemma tr_know_epi_list : forall k c its t' st ks p tail,
    k < NC -> c < 2 ->
    Forall (tr_epi_item_ok tp k c) its ->
    tr_inv tp P st p ->
    tr_lock_inv t' 0 st ks ->
    p (tr_role k c) = flat_map (tr_epi_item_acts tp k c) its ++ tail ->
    exists tr st' ks' p',
      tr_ksched tp st ks p tr st' ks' p' /\
      tr_inv tp P st' p' /\
      tr_lock_inv t' 0 st' ks' /\
      (forall q, p' q = set_prog p (tr_role k c) tail q).
  Proof.
    intros k c its; induction its as [|it rest IH]; intros t' st ks p tail Hk Hc Hall Hinv Hlk Hpr.
    - cbn [flat_map app] in Hpr; exists [], st, ks, p; split_and; try assumption; try exact (TrKsNil _ _ _ _);
        intro q; unfold set_prog; destruct (Nat.eqb_spec q (tr_role k c)) as [->|]; [exact Hpr | reflexivity].
    - inversion Hall as [|? ? Hit Hrest]; subst; cbn [flat_map] in Hpr; rewrite <- app_assoc in Hpr.
      destruct (tr_know_epi_item k c it t' st ks p _ Hk Hc Hit Hinv Hlk Hpr) as (tr1 & st1 & ks1 & p1 & Hk1 & Hi1 & Hl1 & Hp1).
      assert (Hp1_r : p1 (tr_role k c) = flat_map (tr_epi_item_acts tp k c) rest ++ tail) by (rewrite Hp1; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
      destruct (IH t' st1 ks1 p1 tail Hk Hc Hrest Hi1 Hl1 Hp1_r) as (tr2 & st2 & ks2 & p2 & Hk2 & Hi2 & Hl2 & Hp2).
      exists (tr1 ++ tr2), st2, ks2, p2; split_and; try assumption;
        [eapply tr_ksched_trans; [exact Hk1 | exact Hk2] | intro q; rewrite Hp2; unfold set_prog; destruct (Nat.eqb_spec q (tr_role k c)) as [->|Hne]; [reflexivity | rewrite Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hne); reflexivity]].
  Qed.

  (** Run one full tile [t]: tile_pre -> [C] chunks -> drain -> vote -> epilogue -> [tr_lock_inv (S t) 0]. *)
  Lemma tr_know_tile : forall t st ks p,
    t < T ->
    tr_inv tp P st p ->
    tr_lock_inv t 0 st ks ->
    (forall k, k < NC -> p (tr_prod k) = tr_prod_from_chunk k (t * C)) ->
    (forall k c, k < NC -> c < 2 -> p (tr_role k c) = tr_cons_from_tile k c t) ->
    (forall r, NC * tr_n_roles_cta <= r -> p r = []) ->
    exists tr st' ks' p',
      tr_ksched tp st ks p tr st' ks' p' /\
      tr_inv tp P st' p' /\
      tr_lock_inv (S t) 0 st' ks' /\
      (forall k, k < NC -> p' (tr_prod k) = tr_prod_from_chunk k (S t * C)) /\
      (forall k c, k < NC -> c < 2 -> p' (tr_role k c) = tr_cons_from_tile k c (S t)) /\
      (forall r, NC * tr_n_roles_cta <= r -> p' r = []).
  Proof.
    intros t st ks p Ht Hinv Hlk Hpp Hpc Hoob.
    assert (Htf_split : forall k c, k < NC -> c < 2 ->
      p (tr_role k c) = trp_cons_tile_pre P k c t ++ tr_cons_from_chunk k c t 0).
    { intros k c Hk Hc; rewrite (Hpc k c Hk Hc); unfold TwoRingKnowBase.tr_cons_from_tile; replace (T - t) with (S (T - S t)) by lia;
        cbn [seq flat_map]; unfold tr_cons_tile_acts, tr_cons_from_chunk; rewrite Nat.sub_0_r, <- ?app_assoc; reflexivity. }
    (* 1. Run trp_cons_tile_pre for all consumers *)
    assert (Hpre : exists tr1 st1 p1,
      tr_ksched tp st ks p tr1 st1 ks p1 /\ tr_inv tp P st1 p1 /\ tr_lock_inv t 0 st1 ks /\
      (forall k, k < NC -> p1 (tr_prod k) = tr_prod_from_chunk k (t * C)) /\
      (forall k c, k < NC -> c < 2 -> p1 (tr_role k c) = tr_cons_from_chunk k c t 0) /\
      (forall r, NC * tr_n_roles_cta <= r -> p1 r = [])).
    { destruct (tr_lock_inv_sc (tr_role 0 0) _ t 0 st ks p _ Hinv Hlk (trp_Hcons_tile_pre tp P Hpok 0 0 t ltac:(destruct tr_HNC; lia) ltac:(lia) Ht) (Htf_split 0 0 ltac:(destruct tr_HNC; lia) ltac:(lia)))
        as (tr_a & st_a & p_a & Hka & Hia & Hla & Hpa).
      destruct (tr_lock_inv_sc (tr_role 0 1) _ t 0 st_a ks p_a _ Hia Hla (trp_Hcons_tile_pre tp P Hpok 0 1 t ltac:(destruct tr_HNC; lia) ltac:(lia) Ht)
                  ltac:(rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); apply Htf_split; [destruct tr_HNC; lia | lia]))
        as (tr_b & st_b & p_b & Hkb & Hib & Hlb & Hpb).
      destruct tr_HNC as [HNC1 | HNC2].
      - exists (tr_a ++ tr_b), st_b, p_b; split_and; try assumption; [eapply tr_ksched_trans; [exact Hka | exact Hkb]| | |].
        + intros k Hk; rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact (Hpp k Hk).
        + intros k c Hk Hc; replace k with 0 by lia; destruct c as [|[|?]]; try lia;
            [rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hpa; unfold set_prog; rewrite Nat.eqb_refl; reflexivity
            |rewrite Hpb; unfold set_prog; rewrite Nat.eqb_refl; reflexivity].
        + intros r Hr; rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); exact (Hoob r Hr).
      - destruct (tr_lock_inv_sc (tr_role 1 0) _ t 0 st_b ks p_b _ Hib Hlb (trp_Hcons_tile_pre tp P Hpok 1 0 t ltac:(lia) ltac:(lia) Ht)
                    ltac:(rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); apply Htf_split; lia))
          as (tr_c & st_c & p_c & Hkc & Hic & Hlc & Hpc').
        destruct (tr_lock_inv_sc (tr_role 1 1) _ t 0 st_c ks p_c _ Hic Hlc (trp_Hcons_tile_pre tp P Hpok 1 1 t ltac:(lia) ltac:(lia) Ht)
                    ltac:(rewrite Hpc'; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); apply Htf_split; lia))
          as (tr_d & st_d & p_d & Hkd & Hid & Hld & Hpd).
        exists (tr_a ++ tr_b ++ tr_c ++ tr_d), st_d, p_d; split_and; try assumption;
          [eapply tr_ksched_trans; [exact Hka | eapply tr_ksched_trans; [exact Hkb | eapply tr_ksched_trans; [exact Hkc | exact Hkd]]]| | |].
        + intros k Hk; rewrite Hpd; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hpc'; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact (Hpp k Hk).
        + intros k c Hk Hc; destruct k as [|[|?]]; destruct c as [|[|?]]; try lia;
            rewrite Hpd; unfold set_prog; rewrite ?Nat.eqb_refl; try reflexivity;
            rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hpc'; unfold set_prog; rewrite ?Nat.eqb_refl; try reflexivity;
            rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hpb; unfold set_prog; rewrite ?Nat.eqb_refl; try reflexivity;
            rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hpa; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
        + intros r Hr; rewrite Hpd; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); rewrite Hpc'; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); exact (Hoob r Hr). }
    destruct Hpre as (tr1 & st1 & p1 & Hk1 & Hi1 & Hl1 & Hp1_p & Hp1_c & Hp1_o).
    (* 2. Run C chunks *)
    destruct (tr_know_chunks t 0 C st1 ks p1 Ht ltac:(lia) Hi1 Hl1
                ltac:(intros k Hk; rewrite Nat.add_0_r; exact (Hp1_p k Hk)) Hp1_c Hp1_o)
      as (tr2 & st2 & ks2 & p2 & Hk2 & Hi2 & Hl2 & Hp2_p & Hp2_c & Hp2_o); cbn [Nat.add] in *.
    (* 3. Run optional tile drain ActWgmmaWait 0 for all consumers *)
    assert (Hp2_dr : forall k c, k < NC -> c < 2 ->
      p2 (tr_role k c) = (if negb (tr_split tp) then [ActWgmmaWait (tr_role k c) 0] else []) ++
        (tr_cons_vote_acts tp P k c t ++ flat_map (tr_epi_item_acts tp k c) (trp_cons_tile_epi P k c t) ++ tr_cons_from_tile k c (S t))).
    { intros k c Hk Hc; rewrite (Hp2_c k c Hk Hc); unfold tr_cons_from_chunk; rewrite Nat.sub_diag; cbn [seq flat_map app]; rewrite <- ?app_assoc; reflexivity. }
    assert (Hdr : exists tr3 st3 p3,
      tr_ksched tp st2 ks2 p2 tr3 st3 ks2 p3 /\ tr_inv tp P st3 p3 /\ tr_lock_inv t C st3 ks2 /\
      (forall k, k < NC -> p3 (tr_prod k) = tr_prod_from_chunk k (t * C + C)) /\
      (forall k c, k < NC -> c < 2 -> p3 (tr_role k c) = tr_cons_vote_acts tp P k c t ++ flat_map (tr_epi_item_acts tp k c) (trp_cons_tile_epi P k c t) ++ tr_cons_from_tile k c (S t)) /\
      (forall r, NC * tr_n_roles_cta <= r -> p3 r = []) /\
      (forall k c, k < NC -> c < 2 ->
        rs_wgmma_queue (es_roles st3 (tr_role k c)) = [] /\
        rs_wgmma_pending_smem (es_roles st3 (tr_role k c)) = [])).
    { destruct (tr_know_tile_drain_one 0 0 t st2 ks2 p2 _ ltac:(destruct tr_HNC; lia) ltac:(lia) Hi2 Hl2 (Hp2_dr 0 0 ltac:(destruct tr_HNC; lia) ltac:(lia)))
        as (tr_a & st_a & p_a & Hka & Hia & Hla & Hpa & Hqa & Hpa_pd & Hqoa).
      destruct (tr_know_tile_drain_one 0 1 t st_a ks2 p_a _ ltac:(destruct tr_HNC; lia) ltac:(lia) Hia Hla
                  ltac:(rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); apply Hp2_dr; [destruct tr_HNC; lia | lia]))
        as (tr_b & st_b & p_b & Hkb & Hib & Hlb & Hpb & Hqb & Hpb_pd & Hqob).
      destruct tr_HNC as [HNC1 | HNC2].
      - exists (tr_a ++ tr_b), st_b, p_b; split_and; try assumption; [eapply tr_ksched_trans; [exact Hka | exact Hkb]| | | |].
        + intros k Hk; rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact (Hp2_p k Hk).
        + intros k c Hk Hc; replace k with 0 by lia; destruct c as [|[|?]]; try lia;
            [rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hpa; unfold set_prog; rewrite Nat.eqb_refl; reflexivity
            |rewrite Hpb; unfold set_prog; rewrite Nat.eqb_refl; reflexivity].
        + intros r Hr; rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); exact (Hp2_o r Hr).
        + intros k c Hk Hc; replace k with 0 by lia; destruct c as [|[|?]]; try lia;
            [destruct (Hqob (tr_role 0 0) ltac:(unfold tr_role, tr_n_roles_cta; lia)) as [-> ->]; split; assumption
            |split; assumption].
      - destruct (tr_know_tile_drain_one 1 0 t st_b ks2 p_b _ ltac:(lia) ltac:(lia) Hib Hlb
                    ltac:(rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); apply Hp2_dr; lia))
          as (tr_c & st_c & p_c & Hkc & Hic & Hlc & Hpc' & Hqc & Hpc_pd & Hqoc).
        destruct (tr_know_tile_drain_one 1 1 t st_c ks2 p_c _ ltac:(lia) ltac:(lia) Hic Hlc
                    ltac:(rewrite Hpc'; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); apply Hp2_dr; lia))
          as (tr_d & st_d & p_d & Hkd & Hid & Hld & Hpd & Hqd & Hpd_pd & Hqod).
        exists (tr_a ++ tr_b ++ tr_c ++ tr_d), st_d, p_d; split_and; try assumption;
          [eapply tr_ksched_trans; [exact Hka | eapply tr_ksched_trans; [exact Hkb | eapply tr_ksched_trans; [exact Hkc | exact Hkd]]]| | | |].
        + intros k Hk; rewrite Hpd; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hpc'; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact (Hp2_p k Hk).
        + intros k c Hk Hc; destruct k as [|[|?]]; destruct c as [|[|?]]; try lia;
            rewrite Hpd; unfold set_prog; rewrite ?Nat.eqb_refl; try reflexivity;
            rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hpc'; unfold set_prog; rewrite ?Nat.eqb_refl; try reflexivity;
            rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hpb; unfold set_prog; rewrite ?Nat.eqb_refl; try reflexivity;
            rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hpa; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
        + intros r Hr; rewrite Hpd; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); rewrite Hpc'; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); exact (Hp2_o r Hr).
        + intros k c Hk Hc; destruct k as [|[|?]]; destruct c as [|[|?]]; try lia;
            [destruct (Hqod (tr_role 0 0) ltac:(unfold tr_role, tr_n_roles_cta; lia)) as [-> ->];
             destruct (Hqoc (tr_role 0 0) ltac:(unfold tr_role, tr_n_roles_cta; lia)) as [-> ->];
             destruct (Hqob (tr_role 0 0) ltac:(unfold tr_role, tr_n_roles_cta; lia)) as [-> ->]; split; assumption
            |destruct (Hqod (tr_role 0 1) ltac:(unfold tr_role, tr_n_roles_cta; lia)) as [-> ->];
             destruct (Hqoc (tr_role 0 1) ltac:(unfold tr_role, tr_n_roles_cta; lia)) as [-> ->]; split; assumption
            |destruct (Hqod (tr_role 1 0) ltac:(unfold tr_role, tr_n_roles_cta; lia)) as [-> ->]; split; assumption
            |split; assumption]. }
    destruct Hdr as (tr3 & st3 & p3 & Hk3 & Hi3 & Hl3 & Hp3_p & Hp3_c & Hp3_o & Hwq3).
    (* 4. Run tile vote across CTAs -> upgrades tr_lock_inv t C to tr_lock_inv (S t) 0! *)
    assert (Hgt_eq : S t * C + 0 = t * C + C) by lia.
    assert (Hvote : exists tr4 st4 ks4 p4,
      tr_ksched tp st3 ks2 p3 tr4 st4 ks4 p4 /\ tr_inv tp P st4 p4 /\ tr_lock_inv (S t) 0 st4 ks4 /\
      (forall k, k < NC -> p4 (tr_prod k) = tr_prod_from_chunk k (S t * C)) /\
      (forall k c, k < NC -> c < 2 -> p4 (tr_role k c) = flat_map (tr_epi_item_acts tp k c) (trp_cons_tile_epi P k c t) ++ tr_cons_from_tile k c (S t)) /\
      (forall r, NC * tr_n_roles_cta <= r -> p4 r = [])).
    { destruct (tr_know_tile_vote_cta 0 t st3 ks2 p3 _ _ ltac:(destruct tr_HNC; lia) Ht Hi3 Hl3 (Hp3_c 0 0 ltac:(destruct tr_HNC; lia) ltac:(lia)) (Hp3_c 0 1 ltac:(destruct tr_HNC; lia) ltac:(lia)))
        as (tr_v0 & st_v0 & ks_v0 & p_v0 & Hkv0 & Hiv0 & Hlv0 & Hp_v00 & Hp_v01 & Hp_v0o & Hacc0 & Hka0 & Hsl0 & Hown0 & Hwq0).
      destruct tr_HNC as [HNC1 | HNC2].
      - exists tr_v0, st_v0, ks_v0, p_v0; split_and; try assumption.
        + constructor; try exact (tlk_meta _ _ _ _ Hlv0); try exact (tlk_ks_ok _ _ _ _ Hlv0);
            try exact (tlk_unfenced _ _ _ _ Hlv0); try exact (tlk_no_gen _ _ _ _ Hlv0);
            try exact (tlk_env_bound _ _ _ _ Hlv0); try exact (tlk_inits _ _ _ _ Hlv0); try exact (tlk_all_mbar _ _ _ _ Hlv0);
            try (rewrite Hgt_eq; exact (tlk_full_ph _ _ _ _ Hlv0));
            try (rewrite Hgt_eq; exact (tlk_empty_ph _ _ _ _ Hlv0));
            try (rewrite Hgt_eq; exact (tlk_prod_know _ _ _ _ Hlv0));
            try (rewrite Hgt_eq; exact (tlk_cons_know _ _ _ _ Hlv0));
            try (rewrite Hgt_eq; exact (tlk_raw_slot _ _ _ _ Hlv0)).
          * intros k0 c0 s0 isB0 Hk0 Hc0 Hs0; cbv zeta; assert (Ek0 : k0 = 0) by lia; subst k0;
              destruct (tlk_op_slot _ _ _ _ Hlv0 0 c0 s0 isB0 Hk0 Hc0 Hs0) as [Ow Or]; split; [exact Ow|];
              intros rr re Hin; rewrite (Hsl0 0 c0 s0 isB0 Hk0 Hc0 Hs0) in Hin;
              destruct (proj2 (tlk_op_slot _ _ _ _ Hl3 0 c0 s0 isB0 Hk0 Hc0 Hs0) rr re Hin) as (c' & Hc' & -> & Hle3 & _);
              exists c'; split_and; [exact Hc' | reflexivity | pose proof (Hown0 (tr_role 0 c')); lia | intros _ c2 Hc2; eapply Nat.le_trans; [exact Hle3 | exact (Hacc0 c' c2 Hc' Hc2)]].
          * intros k0 c0 Hk0 Hc0; unfold tr_expected_wq; cbn [Nat.eqb orb];
              destruct (Hwq0 (tr_role k0 c0)) as [Hq Hp]; destruct (Hwq3 k0 c0 Hk0 Hc0) as [Hq3 Hp3];
              rewrite Hq, Hp, Hq3, Hp3; split; [reflexivity | intros _; constructor].
        + intros k Hk; replace k with 0 by lia; rewrite Hp_v0o by (unfold tr_prod, tr_role, tr_n_roles_cta; lia);
            replace (S t * C) with (t * C + C) by lia; exact (Hp3_p 0 ltac:(lia)).
        + intros k c Hk Hc; replace k with 0 by lia; destruct c as [|[|?]]; [exact Hp_v00 | exact Hp_v01 | lia].
        + intros r Hr; rewrite Hp_v0o by (unfold tr_role, tr_n_roles_cta in *; lia); exact (Hp3_o r Hr).
      - destruct (tr_know_tile_vote_cta 1 t st_v0 ks_v0 p_v0 _ _ ltac:(lia) Ht Hiv0 Hlv0
                    ltac:(rewrite Hp_v0o by (unfold tr_role, tr_n_roles_cta; lia); apply Hp3_c; lia)
                    ltac:(rewrite Hp_v0o by (unfold tr_role, tr_n_roles_cta; lia); apply Hp3_c; lia))
          as (tr_v1 & st_v1 & ks_v1 & p_v1 & Hkv1 & Hiv1 & Hlv1 & Hp_v10 & Hp_v11 & Hp_v1o & Hacc1 & Hka1 & Hsl1 & Hown1 & Hwq1).
        exists (tr_v0 ++ tr_v1), st_v1, ks_v1, p_v1; split_and; try assumption; [eapply tr_ksched_trans; [exact Hkv0 | exact Hkv1]| | | |].
        + constructor; try exact (tlk_meta _ _ _ _ Hlv1); try exact (tlk_ks_ok _ _ _ _ Hlv1);
            try exact (tlk_unfenced _ _ _ _ Hlv1); try exact (tlk_no_gen _ _ _ _ Hlv1);
            try exact (tlk_env_bound _ _ _ _ Hlv1); try exact (tlk_inits _ _ _ _ Hlv1); try exact (tlk_all_mbar _ _ _ _ Hlv1);
            try (rewrite Hgt_eq; exact (tlk_full_ph _ _ _ _ Hlv1));
            try (rewrite Hgt_eq; exact (tlk_empty_ph _ _ _ _ Hlv1));
            try (rewrite Hgt_eq; exact (tlk_prod_know _ _ _ _ Hlv1));
            try (rewrite Hgt_eq; exact (tlk_cons_know _ _ _ _ Hlv1));
            try (rewrite Hgt_eq; exact (tlk_raw_slot _ _ _ _ Hlv1)).
          * intros k0 c0 s0 isB0 Hk0 Hc0 Hs0; cbv zeta;
              destruct (tlk_op_slot _ _ _ _ Hlv1 k0 c0 s0 isB0 Hk0 Hc0 Hs0) as [Ow Or]; split; [exact Ow|];
              intros rr re Hin; rewrite (Hsl1 k0 c0 s0 isB0 Hk0 Hc0 Hs0), (Hsl0 k0 c0 s0 isB0 Hk0 Hc0 Hs0) in Hin;
              destruct (proj2 (tlk_op_slot _ _ _ _ Hl3 k0 c0 s0 isB0 Hk0 Hc0 Hs0) rr re Hin) as (c' & Hc' & -> & Hle3 & _);
              exists c'; split_and; [exact Hc' | reflexivity | pose proof (Hown0 (tr_role k0 c')); pose proof (Hown1 (tr_role k0 c')); lia|];
              intros _ c2 Hc2; destruct k0 as [|[|?]]; try lia;
              [eapply Nat.le_trans; [exact Hle3 | eapply Nat.le_trans; [exact (Hacc0 c' c2 Hc' Hc2) | apply Hka1]]
              |eapply Nat.le_trans; [exact Hle3 | eapply Nat.le_trans; [exact (Hown0 (tr_role 1 c')) | exact (Hacc1 c' c2 Hc' Hc2)]]].
          * intros k0 c0 Hk0 Hc0; unfold tr_expected_wq; cbn [Nat.eqb orb];
              destruct (wgmma_q_eq_trans st3 st_v0 st_v1 Hwq1 Hwq0 (tr_role k0 c0)) as [Hq Hp];
              destruct (Hwq3 k0 c0 Hk0 Hc0) as [Hq3 Hp3];
              rewrite Hq, Hp, Hq3, Hp3; split; [reflexivity | intros _; constructor].
        + intros k Hk; rewrite Hp_v1o, Hp_v0o by (unfold tr_prod, tr_role, tr_n_roles_cta; lia);
            replace (S t * C) with (t * C + C) by lia; exact (Hp3_p k Hk).
        + intros k c Hk Hc; destruct k as [|[|?]]; try lia;
            [rewrite Hp_v1o by (unfold tr_role, tr_n_roles_cta; lia); destruct c as [|[|?]]; [exact Hp_v00 | exact Hp_v01 | lia]
            |destruct c as [|[|?]]; [exact Hp_v10 | exact Hp_v11 | lia]].
        + intros r Hr; rewrite Hp_v1o, Hp_v0o by (unfold tr_role, tr_n_roles_cta in *; lia); exact (Hp3_o r Hr). }
    destruct Hvote as (tr4 & st4 & ks4 & p4 & Hk4 & Hi4 & Hl4 & Hp4_p & Hp4_c & Hp4_o).
    (* 5. Run consumer epilogues across all (k, c) *)
    destruct (tr_know_epi_list 0 0 _ (S t) st4 ks4 p4 _ ltac:(destruct tr_HNC; lia) ltac:(lia) (trp_Hcons_epi tp P Hpok 0 0 t ltac:(destruct tr_HNC; lia) ltac:(lia) Ht) Hi4 Hl4 (Hp4_c 0 0 ltac:(destruct tr_HNC; lia) ltac:(lia)))
      as (tr5a & st5a & ks5a & p5a & Hk5a & Hi5a & Hl5a & Hp5a).
    destruct (tr_know_epi_list 0 1 _ (S t) st5a ks5a p5a _ ltac:(destruct tr_HNC; lia) ltac:(lia) (trp_Hcons_epi tp P Hpok 0 1 t ltac:(destruct tr_HNC; lia) ltac:(lia) Ht) Hi5a Hl5a
                ltac:(rewrite Hp5a; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); apply Hp4_c; [destruct tr_HNC; lia | lia]))
      as (tr5b & st5b & ks5b & p5b & Hk5b & Hi5b & Hl5b & Hp5b).
    destruct tr_HNC as [HNC1 | HNC2].
    - exists (tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5a ++ tr5b), st5b, ks5b, p5b; split_and; try assumption.
      + eapply tr_ksched_trans; [exact Hk1 | eapply tr_ksched_trans; [exact Hk2 | eapply tr_ksched_trans; [exact Hk3 | eapply tr_ksched_trans; [exact Hk4 | eapply tr_ksched_trans; [exact Hk5a | exact Hk5b]]]]].
      + intros k Hk; rewrite Hp5b; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hp5a; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact (Hp4_p k Hk).
      + intros k c Hk Hc; replace k with 0 by lia; destruct c as [|[|?]]; try lia;
          [rewrite Hp5b; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hp5a; unfold set_prog; rewrite Nat.eqb_refl; reflexivity
          |rewrite Hp5b; unfold set_prog; rewrite Nat.eqb_refl; reflexivity].
      + intros r Hr; rewrite Hp5b; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); rewrite Hp5a; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); exact (Hp4_o r Hr).
    - destruct (tr_know_epi_list 1 0 _ (S t) st5b ks5b p5b _ ltac:(lia) ltac:(lia) (trp_Hcons_epi tp P Hpok 1 0 t ltac:(lia) ltac:(lia) Ht) Hi5b Hl5b
                  ltac:(rewrite Hp5b; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hp5a; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); apply Hp4_c; lia))
        as (tr5c & st5c & ks5c & p5c & Hk5c & Hi5c & Hl5c & Hp5c).
      destruct (tr_know_epi_list 1 1 _ (S t) st5c ks5c p5c _ ltac:(lia) ltac:(lia) (trp_Hcons_epi tp P Hpok 1 1 t ltac:(lia) ltac:(lia) Ht) Hi5c Hl5c
                  ltac:(rewrite Hp5c; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hp5b; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hp5a; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); apply Hp4_c; lia))
        as (tr5d & st5d & ks5d & p5d & Hk5d & Hi5d & Hl5d & Hp5d).
      exists (tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5a ++ tr5b ++ tr5c ++ tr5d), st5d, ks5d, p5d; split_and; try assumption.
      + eapply tr_ksched_trans; [exact Hk1 | eapply tr_ksched_trans; [exact Hk2 | eapply tr_ksched_trans; [exact Hk3 | eapply tr_ksched_trans; [exact Hk4 | eapply tr_ksched_trans; [exact Hk5a | eapply tr_ksched_trans; [exact Hk5b | eapply tr_ksched_trans; [exact Hk5c | exact Hk5d]]]]]]].
      + intros k Hk; rewrite Hp5d; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hp5c; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hp5b; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hp5a; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact (Hp4_p k Hk).
      + intros k c Hk Hc; destruct k as [|[|?]]; destruct c as [|[|?]]; try lia;
          rewrite Hp5d; unfold set_prog; rewrite ?Nat.eqb_refl; try reflexivity;
          rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hp5c; unfold set_prog; rewrite ?Nat.eqb_refl; try reflexivity;
          rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hp5b; unfold set_prog; rewrite ?Nat.eqb_refl; try reflexivity;
          rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hp5a; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
      + intros r Hr; rewrite Hp5d; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); rewrite Hp5c; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); rewrite Hp5b; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); rewrite Hp5a; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); exact (Hp4_o r Hr).
  Qed.

  Lemma tr_know_tiles : forall t count st ks p,
    t + count <= T ->
    tr_inv tp P st p ->
    tr_lock_inv t 0 st ks ->
    (forall k, k < NC -> p (tr_prod k) = tr_prod_from_chunk k (t * C)) ->
    (forall k c, k < NC -> c < 2 -> p (tr_role k c) = tr_cons_from_tile k c t) ->
    (forall r, NC * tr_n_roles_cta <= r -> p r = []) ->
    exists tr st' ks' p',
      tr_ksched tp st ks p tr st' ks' p' /\
      tr_inv tp P st' p' /\
      tr_lock_inv (t + count) 0 st' ks' /\
      (forall k, k < NC -> p' (tr_prod k) = tr_prod_from_chunk k ((t + count) * C)) /\
      (forall k c, k < NC -> c < 2 -> p' (tr_role k c) = tr_cons_from_tile k c (t + count)) /\
      (forall r, NC * tr_n_roles_cta <= r -> p' r = []).
  Proof.
    intros t count; revert t; induction count as [|cnt IH]; intros t st ks p Hle Hinv Hlk Hpp Hpc Hoob.
    - replace (t + 0) with t by lia; exists [], st, ks, p; split_and; try exact (TrKsNil _ _ _ _); assumption.
    - destruct (tr_know_tile t st ks p ltac:(lia) Hinv Hlk Hpp Hpc Hoob)
        as (tr1 & st1 & ks1 & p1 & Hk1 & Hi1 & Hl1 & Hp1_p & Hp1_c & Hp1_o).
      destruct (IH (S t) st1 ks1 p1 ltac:(lia) Hi1 Hl1 Hp1_p Hp1_c Hp1_o)
        as (tr2 & st2 & ks2 & p2 & Hk2 & Hi2 & Hl2 & Hp2_p & Hp2_c & Hp2_o).
      replace (t + S cnt) with (S t + cnt) by lia.
      exists (tr1 ++ tr2), st2, ks2, p2; split_and; try assumption; eapply tr_ksched_trans; [exact Hk1 | exact Hk2].
  Qed.


(** ** 7. Producer Tail Drain, Consumer Tail, Closing Csync, and Top-Level Theorems *)

  Lemma tr_know_prod_tail_step : forall k d st ks p tail,
    k < NC -> d < SR ->
    tr_inv tp P st p ->
    tr_lock_inv T 0 st ks ->
    p (tr_prod k) = tr_prod_tail_step tp P k d ++ tail ->
    exists tr st' ks' p',
      tr_ksched tp st ks p tr st' ks' p' /\
      tr_inv tp P st' p' /\
      tr_lock_inv T 0 st' ks' /\
      (forall q, p' q = set_prog p (tr_prod k) tail q).
  Proof.
    intros k d st ks p tail Hk Hd Hinv Hlk Hpr.
    unfold tr_prod_tail_step in Hpr; rewrite <- ?app_assoc in Hpr; cbn [app] in Hpr.
    set (qg := trp_T P * trp_C P + d).
    set (r := qg mod tr_SR tp).
    set (q := qg / tr_SR tp).
    fold qg r q in Hpr.
    assert (Hr_lt : r < SR) by (unfold r; apply Nat.mod_upper_bound; pose proof tr_HSR_pos; lia).
    assert (Hrev_eq : rev_of SR (T * C + 0) r = q).
    { rewrite Nat.add_0_r; unfold r, q, qg; exact (rev_of_tail_eq (tr_SR tp) (trp_T P * trp_C P) d ltac:(pose proof tr_HSR_pos;  lia) Hd). }
    (* 1. trp_prod_tail_pre *)
    destruct (tr_lock_inv_sc (tr_prod k) _ T 0 st ks p _ Hinv Hlk (trp_Hprod_tail_pre tp P Hpok k d Hk Hd) Hpr)
      as (tr1 & st1 & p1 & Hk1 & Hi1 & Hl1 & Hp1).
    (* 2. ActMbarTryWait (tr_prod k) (tr_mempty tp k r) (negb (Nat.odd q)) true *)
    set (atw := ActMbarTryWait (tr_prod k) (tr_mempty tp k r) (negb (Nat.odd q)) true).
    set (tl2 := trp_prod_tail_post P k d ++ tail).
    assert (Hp1_r : p1 (tr_prod k) = atw :: tl2) by (rewrite Hp1; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
    assert (Hrd2 : tr_ready tp st1 p1 atw (set_prog p1 (tr_prod k) tl2)) by (eapply tr_ready_role; [exact Hp1_r | reflexivity]).
    destruct (tr_inv_step tp P Hwf Hpok st1 p1 atw _ Hi1 Hrd2) as [Hne2 Hnext2].
    destruct (tlk_empty_ph _ _ _ _ Hl1 k r Hk Hr_lt) as (mbe & Embe & _ & Hpe & _).
    assert (Hpar : Nat.odd (mb_phase mbe) <> negb (Nat.odd q))
      by (rewrite Hpe, Hrev_eq; destruct (Nat.odd q); discriminate).
    destruct (trywait_step_some st1 (tr_prod k) (tr_mempty tp k r) (negb (Nat.odd q)) true mbe Embe Hpar Hne2) as [st2 Hs2].
    set (ks2 := tr_teach tp st1 st2 ks atw).
    assert (Hks2 : ks_ok st2 ks2) by (exact (tr_ks_ok_step tp st1 atw st2 ks Hs2 (tlk_ks_ok _ _ _ _ Hl1))).
    specialize (Hnext2 st2 Hs2).
    assert (Hnm2 : tr_needs_met tp st1 ks atw = true).
    { assert (Hkm : knows_mbar ks (kn_lead ks (tr_prod k)) (tr_mempty tp k r) = true)
        by (exact (proj2 (proj2 (proj2 (tlk_all_mbar _ _ _ _ Hl1 (tr_prod k) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia) k r Hk Hr_lt))))).
      assert (Hph_le : phase_of st1 (tr_mempty tp k r) <= S (count_of (kn_lead ks (tr_prod k)) (FPhase (tr_mempty tp k r)))).
      { unfold phase_of; rewrite Embe, Hpe; pose proof (tlk_prod_know _ _ _ _ Hl1 k r Hk Hr_lt); lia. }
      unfold tr_needs_met, cluster_needs_met, needs_met, atw; destruct (tr_clustered tp); cbn;
        rewrite Hkm, (proj2 (Nat.leb_le _ _) Hph_le); reflexivity. }
    destruct (tr_kn_all_lead_step_mono tp st1 atw st2 ks Hs2 (tlk_ks_ok _ _ _ _ Hl1)) as [K2a K2l].
    assert (Hst2_m : es_n_roles st2 = es_n_roles st1 /\ es_n_slots st2 = es_n_slots st1 /\
                     es_role_threads st2 = es_role_threads st1 /\ es_slots st2 = es_slots st1 /\
                     es_mbars st2 = es_mbars st1 /\ es_unfenced st2 = es_unfenced st1 /\
                     wgmma_q_eq st2 st1 /\
                     (forall q0, own_epoch st1 q0 <= own_epoch st2 q0)).
    { assert (Hown_m : forall q0, own_epoch st1 q0 <= own_epoch st2 q0) by (intro q0; exact (epoch_step_own_epoch_mono st1 atw st2 q0 Hs2)).
      unfold epoch_step in Hs2; destruct (act_wf st1 _); [|discriminate]; cbn [epoch_step_core] in Hs2;
        rewrite Embe in Hs2; destruct (mbar_visible_to _ _ _); [|discriminate];
        destruct (Bool.eqb _ _); [discriminate|];
        destruct (mb_phase mbe) as [|prev];
        [injection Hs2 as <-; split_and; try reflexivity; try exact (wgmma_q_eq_refl st1); exact Hown_m
        |destruct (mb_completed_vcs mbe prev); [|discriminate]; injection Hs2 as <-;
         split_and; try reflexivity; try exact Hown_m;
         intro q0; cbn [es_roles]; destruct (Nat.eqb_spec q0 (tr_prod k)) as [->|Hne0];
           [rewrite upd_role_same; split; reflexivity | rewrite upd_role_other by exact Hne0; split; reflexivity]]. }
    destruct Hst2_m as (A1 & A2 & A3 & A4 & A5 & A6 & Awq2 & Aown).
    assert (Hks2_eq : kn_done ks2 = kn_done ks /\ kn_now ks2 = kn_now ks /\ kn_env ks2 = kn_env ks /\
                      kn_init ks2 = kn_init ks /\ kn_rf ks2 = kn_rf ks /\ kn_fence ks2 = kn_fence ks /\ kn_px ks2 = kn_px ks)
      by (unfold ks2, atw, tr_teach; destruct (tr_clustered tp); repeat split).
    destruct Hks2_eq as (K2d & K2n & K2e & K2i & K2rf & K2f & K2px).
    assert (Hl2 : tr_lock_inv T 0 st2 ks2).
    { constructor; try exact Hks2; try (rewrite A1, A2, A3; exact (tlk_meta _ _ _ _ Hl1)); try (rewrite A6; exact (tlk_unfenced _ _ _ _ Hl1));
        try (intro s0; rewrite A4; exact (tlk_no_gen _ _ _ _ Hl1 s0)); try (rewrite K2i; exact (tlk_inits _ _ _ _ Hl1)).
      - intros e v Hin; rewrite K2e in Hin; pose proof (tlk_env_bound _ _ _ _ Hl1 e v Hin); pose proof (Aown env_r); lia.
      - intros q0 Hq0 k0 r0 Hk0 Hr0; destruct (tlk_all_mbar _ _ _ _ Hl1 q0 Hq0 k0 r0 Hk0 Hr0) as (X1 & X2 & X3 & X4);
          split_and;
          [eapply knows_mbar_mono; [rewrite K2i; reflexivity | apply K2a | exact X1]
          |eapply knows_mbar_mono; [rewrite K2i; reflexivity | apply K2a | exact X2]
          |eapply knows_mbar_mono; [rewrite K2i; reflexivity | apply K2l | exact X3]
          |eapply knows_mbar_mono; [rewrite K2i; reflexivity | apply K2l | exact X4]].
      - intros k0 r0 Hk0 Hr0; rewrite A5; exact (tlk_full_ph _ _ _ _ Hl1 k0 r0 Hk0 Hr0).
      - intros k0 r0 Hk0 Hr0; rewrite A5, K2d; destruct (tlk_empty_ph _ _ _ _ Hl1 k0 r0 Hk0 Hr0) as (mb & Emb & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8);
          exists mb; split_and; try assumption; intros p' Ep'; destruct (E8 p' Ep') as (X1 & X2 & X3 & X4 & X5); split_and; try assumption;
          [intros x Hx; unfold knows_readers, knows_read_fences; rewrite A4, K2rf; exact (X4 x Hx)
          |intros Hcl x Hx; unfold knows_readers, knows_read_fences; rewrite A4, K2rf; exact (X5 Hcl x Hx)].
      - intros k0 r0 Hk0 Hr0; eapply Nat.le_trans; [exact (tlk_prod_know _ _ _ _ Hl1 k0 r0 Hk0 Hr0) | apply le_n_S, K2l].
      - intros k0 c0 r0 Hk0 Hc0 Hr0; eapply Nat.le_trans; [exact (tlk_cons_know _ _ _ _ Hl1 k0 c0 r0 Hk0 Hc0 Hr0) | apply K2a].
      - intros k0 r0 x Hk0 Hr0 Hx; cbv zeta; rewrite A4, K2rf, K2f, K2e; exact (tlk_raw_slot _ _ _ _ Hl1 k0 r0 x Hk0 Hr0 Hx).
      - intros k0 c0 s0 isB0 Hk0 Hc0 Hs0; cbv zeta; rewrite A4; destruct (tlk_op_slot _ _ _ _ Hl1 k0 c0 s0 isB0 Hk0 Hc0 Hs0) as [Ow Or]; split.
        + intros wr we Hw; destruct (Ow wr we Hw) as [-> Hwe]; split; [reflexivity | intros c' Hc'; eapply Nat.le_trans; [exact (Hwe c' Hc') | apply K2a]].
        + intros rr re Hin; destruct (Or rr re Hin) as (c' & Hc' & Err & Hle & Hkn); exists c'; pose proof (Aown rr);
            split_and; try assumption; try lia; intros Hcond c2 Hc2; eapply Nat.le_trans; [exact (Hkn Hcond c2 Hc2) | apply K2a].
      - intros k0 c0 Hk0 Hc0; destruct (Awq2 (tr_role k0 c0)) as [Hq Hp]; rewrite Hq, Hp; exact (tlk_wq _ _ _ _ Hl1 k0 c0 Hk0 Hc0). }
    (* 3. trp_prod_tail_post *)
    set (p2 := set_prog p1 (tr_prod k) tl2).
    assert (Hp2_r : p2 (tr_prod k) = trp_prod_tail_post P k d ++ tail) by (unfold p2, set_prog, tl2; rewrite Nat.eqb_refl; reflexivity).
    destruct (tr_lock_inv_sc (tr_prod k) _ T 0 st2 ks2 p2 tail Hnext2 Hl2 (trp_Hprod_tail_post tp P Hpok k d Hk Hd) Hp2_r)
      as (tr3 & st3 & p3 & Hk3 & Hi3 & Hl3 & Hp3).
    exists (tr1 ++ [(atw, tr_act_phase tp st1 atw)] ++ tr3), st3, ks2, p3; split_and; try assumption.
    - eapply tr_ksched_trans; [exact Hk1 | eapply tr_ksched_trans; [apply tr_ksched_one; [exact Hrd2 | exact Hs2 | exact Hnm2] | exact Hk3]].
    - intro q0; rewrite Hp3; unfold p2, set_prog; destruct (Nat.eqb_spec q0 (tr_prod k)) as [->|Hne];
        [reflexivity | rewrite Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hne); reflexivity].
  Qed.

  Lemma tr_know_prod_tail_cta : forall k st ks p,
    k < NC ->
    tr_inv tp P st p ->
    tr_lock_inv T 0 st ks ->
    p (tr_prod k) = tr_prod_from_chunk k (T * C) ->
    exists tr st' ks' p',
      tr_ksched tp st ks p tr st' ks' p' /\
      tr_inv tp P st' p' /\
      tr_lock_inv T 0 st' ks' /\
      (forall q, p' q = set_prog p (tr_prod k) (if tr_clustered tp then [csync L] else []) q).
  Proof.
    intros k st ks p Hk Hinv Hlk Hpr.
    assert (Hloop : forall d cnt st0 ks0 p0 tail0,
      d + cnt <= SR ->
      tr_inv tp P st0 p0 ->
      tr_lock_inv T 0 st0 ks0 ->
      p0 (tr_prod k) = flat_map (fun i => tr_prod_tail_step tp P k i) (seq d cnt) ++ tail0 ->
      exists tr st' ks' p',
        tr_ksched tp st0 ks0 p0 tr st' ks' p' /\
        tr_inv tp P st' p' /\
        tr_lock_inv T 0 st' ks' /\
        (forall q, p' q = set_prog p0 (tr_prod k) tail0 q)).
    { intros d cnt; revert d; induction cnt as [|cnt IH]; intros d st0 ks0 p0 tail0 Hle Hi0 Hl0 Hp0.
      - cbn [seq flat_map app] in Hp0; exists [], st0, ks0, p0; split_and; try assumption; try exact (TrKsNil _ _ _ _);
          intro q; unfold set_prog; destruct (Nat.eqb_spec q (tr_prod k)) as [->|]; [exact Hp0 | reflexivity].
      - cbn [seq flat_map] in Hp0; rewrite <- app_assoc in Hp0.
        destruct (tr_know_prod_tail_step k d st0 ks0 p0 _ Hk ltac:(lia) Hi0 Hl0 Hp0) as (tr1 & st1 & ks1 & p1 & Hk1 & Hi1 & Hl1 & Hp1).
        assert (Hp1_r : p1 (tr_prod k) = flat_map (fun i => tr_prod_tail_step tp P k i) (seq (S d) cnt) ++ tail0)
          by (rewrite Hp1; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
        destruct (IH (S d) st1 ks1 p1 tail0 ltac:(lia) Hi1 Hl1 Hp1_r) as (tr2 & st2 & ks2 & p2 & Hk2 & Hi2 & Hl2 & Hp2).
        exists (tr1 ++ tr2), st2, ks2, p2; split_and; try assumption;
          [eapply tr_ksched_trans; [exact Hk1 | exact Hk2]
          |intro q; rewrite Hp2; unfold set_prog; destruct (Nat.eqb_spec q (tr_prod k)) as [->|Hne];
            [reflexivity | rewrite Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hne); reflexivity]]. }
    unfold TwoRingKnowBase.tr_prod_from_chunk in Hpr; rewrite Nat.sub_diag in Hpr; cbn [seq flat_map app] in Hpr.
    destruct (Hloop 0 SR st ks p (trp_prod_post P k ++ (if tr_clustered tp then [csync L] else [])) ltac:(lia) Hinv Hlk Hpr)
      as (tr1 & st1 & ks1 & p1 & Hk1 & Hi1 & Hl1 & Hp1).
    assert (Hp1_r : p1 (tr_prod k) = trp_prod_post P k ++ (if tr_clustered tp then [csync L] else []))
      by (rewrite Hp1; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
    destruct (tr_lock_inv_sc (tr_prod k) _ T 0 st1 ks1 p1 _ Hi1 Hl1 (trp_Hprod_post tp P Hpok k Hk) Hp1_r)
      as (tr2 & st2 & p2 & Hk2 & Hi2 & Hl2 & Hp2).
    exists (tr1 ++ tr2), st2, ks1, p2; split_and; try assumption;
      [eapply tr_ksched_trans; [exact Hk1 | exact Hk2]
      |intro q; rewrite Hp2; unfold set_prog; destruct (Nat.eqb_spec q (tr_prod k)) as [->|Hne];
        [reflexivity | rewrite Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hne); reflexivity]].
  Qed.

  Lemma tr_know_cons_tail_one : forall k c st ks p,
    k < NC -> c < 2 ->
    tr_inv tp P st p ->
    tr_lock_inv T 0 st ks ->
    p (tr_role k c) = tr_cons_from_tile k c T ->
    exists tr st' p',
      tr_ksched tp st ks p tr st' ks p' /\
      tr_inv tp P st' p' /\
      tr_lock_inv T 0 st' ks /\
      (forall q, p' q = set_prog p (tr_role k c) (if tr_clustered tp then [csync L] else []) q).
  Proof.
    intros k c st ks p Hk Hc Hinv Hlk Hpr.
    unfold tr_cons_from_tile in Hpr; rewrite Nat.sub_diag in Hpr; cbn [seq flat_map app] in Hpr.
    set (rid := tr_role k c); fold rid in Hpr.
    assert (Hbw : exists tr1 st1 p1,
      tr_ksched tp st ks p tr1 st1 ks p1 /\ tr_inv tp P st1 p1 /\ tr_lock_inv T 0 st1 ks /\
      (forall q, p1 q = set_prog p rid (trp_cons_post P k c ++ (if tr_clustered tp then [csync L] else [])) q)).
    { destruct (tr_store tp).
      - cbn [app] in Hpr; set (abw := ActBulkWait rid 0); set (tl1 := trp_cons_post P k c ++ (if tr_clustered tp then [csync L] else [])).
        assert (Hrd1 : tr_ready tp st p abw (set_prog p rid tl1)) by (eapply tr_ready_role; [exact Hpr | reflexivity]).
        destruct (tr_inv_step tp P Hwf Hpok st p abw _ Hinv Hrd1) as [Hne1 Hnext1].
        destruct (non_trywait_step_some st abw I Hne1) as [st1 Hs1].
        specialize (Hnext1 st1 Hs1).
        assert (Htc1 : tr_teach tp st st1 ks abw = ks) by (unfold tr_teach, abw; destruct (tr_clustered tp); reflexivity).
        assert (Hks1 : ks_ok st1 ks) by (pose proof (tr_ks_ok_step tp st abw st1 ks Hs1 (tlk_ks_ok _ _ _ _ Hlk)) as H; rewrite Htc1 in H; exact H).
        set (bslot := tr_bulk_slot tp k c).
        assert (Hbs_ne_raw : forall k0 r0 x0, r0 < SR -> In x0 (tr_raw_stage_slots tp r0) -> bslot <> tr_slot tp k0 x0).
        { intros k0 r0 x0 Hr0 Hx0 Heq; unfold bslot, tr_bulk_slot in Heq;
            destruct (tr_slot_inj tp P Hwf k (tr_bulk_loc tp c) k0 x0 ltac:(pose proof (tr_bulk_slot_bounds tp P c Hc); unfold tr_S in *; lia) (tr_raw_slot_lt_S tp P r0 x0 Hr0 Hx0) Heq) as [_ El];
            pose proof (tr_bulk_slot_bounds tp P c Hc); pose proof (tr_raw_slot_bounds tp P r0 x0 Hr0 Hx0); lia. }
        assert (Hbs_ne_op : forall k0 c0 s0 (isB : bool), c0 < 2 -> s0 < OP -> bslot <> tr_slot tp k0 (if isB return slot_id then tr_opB_loc tp c0 s0 else tr_opA_loc tp c0 s0)).
        { intros k0 c0 s0 isB Hc0 Hs0 Heq; unfold bslot, tr_bulk_slot in Heq;
            destruct (tr_slot_inj tp P Hwf k (tr_bulk_loc tp c) k0 _ ltac:(pose proof (tr_bulk_slot_bounds tp P c Hc); unfold tr_S in *; lia) (tr_op_slot_lt_S tp P c0 s0 isB Hc0 Hs0) Heq) as [_ El];
            pose proof (tr_bulk_slot_bounds tp P c Hc); pose proof (tr_op_slot_bounds tp P c0 s0 isB Hc0 Hs0); cbv zeta in *; destruct isB; lia. }
        assert (Hbq0 : rs_bulk_queue (es_roles st rid) = [] \/ rs_bulk_queue (es_roles st rid) = [[bslot]])
          by (exact (tr_inv_bulk_queue st p abw tl1 k c Hinv Hk Hc Hpr)).
        assert (Hbw_meta : es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
                           es_role_threads st1 = es_role_threads st /\ es_mbars st1 = es_mbars st /\
                           es_unfenced st1 = es_unfenced st /\
                           wgmma_q_eq st1 st /\
                           (forall s0, sl_writer (es_slots st1 s0) = sl_writer (es_slots st s0) /\
                                       sl_proxy (es_slots st1 s0) = sl_proxy (es_slots st s0)) /\
                           (forall s0, s0 <> bslot -> es_slots st1 s0 = es_slots st s0) /\
                           (forall q0, own_epoch st q0 <= own_epoch st1 q0)).
        { unfold epoch_step in Hs1; destruct (act_wf st abw); [|discriminate]; unfold abw in Hs1; cbn [epoch_step_core] in Hs1; injection Hs1 as Hs1_eq.
          set (rs := es_roles st rid).
          set (vc' := vc_inc rid (rs_vc rs)).
          set (ret_l := concat (firstn (length (rs_bulk_queue rs) - 0) (rs_bulk_queue rs))).
          set (still_l := rs_bulk_pending rs ++ concat (skipn (length (rs_bulk_queue rs) - 0) (rs_bulk_queue rs))).
          set (st_mid := upd_role st rid (mk_role_state vc' (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs) (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs) (skipn (length (rs_bulk_queue rs) - 0) (rs_bulk_queue rs)) (rs_bulk_pending rs))).
          destruct (fold_left_bulk_wait rid (vc' rid) still_l ret_l st_mid) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
          match type of F6 with es_roles ?sf = _ => set (st_f := sf) in *; assert (Hst_eq : st1 = st_f) by (rewrite <- Hs1_eq; reflexivity); rewrite Hst_eq; clear Hst_eq Hs1_eq end.
          assert (Hret_only : forall s0, In s0 ret_l -> s0 = bslot).
          { intros s0 Hin; unfold ret_l, rs in Hin; destruct Hbq0 as [Heq | Heq]; rewrite Heq in Hin; cbn in Hin; [destruct Hin | destruct Hin as [<- | []]; reflexivity]. }
          split_and; try exact F1; try exact F2; try exact F3; try exact F4; try exact F5; try exact F7.
          - intro q0; rewrite F6; unfold st_mid;
              destruct (Nat.eqb_spec q0 rid) as [->|Hne0]; [rewrite upd_role_same; split; reflexivity | rewrite upd_role_other by exact Hne0; split; reflexivity].
          - intros s0 Hs0; apply F8; intro Hin; exact (Hs0 (Hret_only s0 Hin)).
          - intro q0; unfold own_epoch; rewrite F6; unfold st_mid;
              destruct (Nat.eqb_spec q0 rid) as [->|Hne0]; [rewrite upd_role_same; cbn [rs_vc]; unfold vc', vc_inc, rs; rewrite Nat.eqb_refl; lia | rewrite upd_role_other by exact Hne0; lia]. }
        destruct Hbw_meta as (B1 & B2 & B3 & B4 & B5 & Bwq1 & B6 & Bslo & B7).
        assert (Hl1 : tr_lock_inv T 0 st1 ks).
        { constructor; try exact Hks1; try (rewrite B1, B2, B3; exact (tlk_meta _ _ _ _ Hlk)); try (rewrite B5; exact (tlk_unfenced _ _ _ _ Hlk));
            try exact (tlk_inits _ _ _ _ Hlk); try exact (tlk_all_mbar _ _ _ _ Hlk);
            try exact (tlk_prod_know _ _ _ _ Hlk); try exact (tlk_cons_know _ _ _ _ Hlk).
          - intro s0; rewrite (proj2 (B6 s0)); exact (tlk_no_gen _ _ _ _ Hlk s0).
          - intros e v Hin; pose proof (tlk_env_bound _ _ _ _ Hlk e v Hin); pose proof (B7 env_r); lia.
          - intros k0 r0 Hk0 Hr0; rewrite B4; exact (tlk_full_ph _ _ _ _ Hlk k0 r0 Hk0 Hr0).
          - intros k0 r0 Hk0 Hr0; rewrite B4; destruct (tlk_empty_ph _ _ _ _ Hlk k0 r0 Hk0 Hr0) as (mb & Emb & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8);
              exists mb; split_and; try assumption; intros p' Ep'; destruct (E8 p' Ep') as (X1 & X2 & X3 & X4 & X5); split_and; try assumption;
              [intros x Hx; unfold knows_readers; rewrite (Bslo _ (fun Heq => Hbs_ne_raw k0 r0 x Hr0 Hx (eq_sym Heq))); exact (X4 x Hx)
              |intros Hcl x Hx; unfold knows_readers; rewrite (Bslo _ (fun Heq => Hbs_ne_raw (1 - k0) r0 x Hr0 Hx (eq_sym Heq))); exact (X5 Hcl x Hx)].
          - intros k0 r0 x Hk0 Hr0 Hx; cbv zeta; rewrite (Bslo _ (fun Heq => Hbs_ne_raw k0 r0 x Hr0 Hx (eq_sym Heq))); exact (tlk_raw_slot _ _ _ _ Hlk k0 r0 x Hk0 Hr0 Hx).
          - intros k0 c0 s0 isB0 Hk0 Hc0 Hs0; cbv zeta; rewrite (Bslo _ (fun Heq => Hbs_ne_op k0 c0 s0 isB0 Hc0 Hs0 (eq_sym Heq)));
              destruct (tlk_op_slot _ _ _ _ Hlk k0 c0 s0 isB0 Hk0 Hc0 Hs0) as [Ow Or]; split; [exact Ow|];
              intros rr re Hin; destruct (Or rr re Hin) as (c' & Hc' & Err & Hle & Hkn); exists c'; pose proof (B7 rr); split_and; try assumption; lia.
          - intros k0 c0 Hk0 Hc0; destruct (Bwq1 (tr_role k0 c0)) as [Hq Hp]; rewrite Hq, Hp; exact (tlk_wq _ _ _ _ Hlk k0 c0 Hk0 Hc0). }
        exists [(abw, tr_act_phase tp st abw)], st1, (set_prog p rid tl1); split_and; try assumption; try (intro q; reflexivity).
        eapply tr_ksched_one_eq; [exact Hrd1 | exact Hs1 | unfold tr_needs_met, abw; destruct (tr_clustered tp); reflexivity | exact Htc1].
      - cbn [app] in Hpr; exists [], st, p; split_and; try assumption; try exact (TrKsNil _ _ _ _);
          intro q; unfold set_prog; destruct (Nat.eqb_spec q rid) as [->|]; [exact Hpr | reflexivity]. }
    destruct Hbw as (tr1 & st1 & p1 & Hk1 & Hi1 & Hl1 & Hp1).
    assert (Hp1_r : p1 rid = trp_cons_post P k c ++ (if tr_clustered tp then [csync L] else []))
      by (rewrite Hp1; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
    destruct (tr_lock_inv_sc rid _ T 0 st1 ks p1 _ Hi1 Hl1 (trp_Hcons_post tp P Hpok k c Hk Hc) Hp1_r)
      as (tr2 & st2 & p2 & Hk2 & Hi2 & Hl2 & Hp2).
    exists (tr1 ++ tr2), st2, p2; split_and; try assumption;
      [eapply tr_ksched_trans; [exact Hk1 | exact Hk2]
      |intro q; rewrite Hp2; unfold set_prog; destruct (Nat.eqb_spec q rid) as [->|Hne];
        [reflexivity | rewrite Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hne); reflexivity]].
  Qed.

  (** Any state satisfying [tr_inv] and [tr_lock_inv T 0] has [tma_quiet st = true]. *)
  Lemma tr_lock_inv_tma_quiet : forall st ks p,
    tr_inv tp P st p ->
    tr_lock_inv T 0 st ks ->
    tma_quiet st = true.
  Proof.
    intros st ks p Hinv Hlk; unfold tma_quiet; apply forallb_forall; intros m _.
    destruct (es_mbars st m) as [mb|] eqn:Em; [|reflexivity].
    destruct (tr_mbar_dec tp P Hwf m) as [(k & r & Hk & Hr & ->) | [(k & r & Hk & Hr & ->) | Hoth]].
    - destruct (tlk_full_ph _ _ _ _ Hlk k r Hk Hr) as (mbf & Ef & _ & _ & _ & _ & His & Hcp & _).
      rewrite Ef in Em; injection Em as <-; rewrite His, Hcp; reflexivity.
    - destruct (tlk_empty_ph _ _ _ _ Hlk k r Hk Hr) as (mbe & Ee & _ & _ & _ & _ & His & Hcp & _).
      rewrite Ee in Em; injection Em as <-; rewrite His, Hcp; reflexivity.
    - destruct Hinv as (ppc & cpc & gp & Hb).
      destruct gp as [|[|[|?]]].
      + destruct (ti_phase0 tp P st p ppc cpc 0 Hb eq_refl) as (_ & _ & _ & _ & _ & _ & Hnone & _).
        rewrite Hnone in Em by exact Hoth; discriminate.
      + destruct (ti_phase1 tp P st p ppc cpc 1 Hb eq_refl) as (_ & _ & _ & Hnone & _).
        rewrite Hnone in Em by exact Hoth; discriminate.
      + destruct (ti_phase2 tp P st p ppc cpc 2 Hb eq_refl) as (_ & _ & _ & _ & Hq).
        rewrite (Hq m mb Em); apply Nat.eqb_refl.
      + pose proof (ti_gphase_bound tp P st p ppc cpc _ Hb); destruct (tr_clustered tp); lia.
  Qed.

  (** Full complete run from [tr_st0 tp] to all-empty programs and [tma_quiet st' = true]. *)
  Lemma tr_know_full_run :
    exists tr st' ks' p',
      tr_ksched tp (tr_st0 tp) kstate0 (tr_progs tp P) tr st' ks' p' /\
      (forall r, p' r = []) /\
      tma_quiet st' = true.
  Proof.
    (* 1. Init -> tr_lock_inv 0 0 *)
    destruct tr_know_init as (tr0 & st0 & ks0 & p0 & Hk0 & Hi0 & Hl0 & Hp0_p & Hp0_c & Hp0_o).
    (* 2. T tiles -> tr_lock_inv T 0 *)
    destruct (tr_know_tiles 0 T st0 ks0 p0 ltac:(lia) Hi0 Hl0
                ltac:(intros k Hk; exact (Hp0_p k Hk)) Hp0_c Hp0_o)
      as (tr1 & st1 & ks1 & p1 & Hk1 & Hi1 & Hl1 & Hp1_p & Hp1_c & Hp1_o); cbn [Nat.add] in *.
    (* 3. Producer tails + post across CTAs *)
    assert (Hpt : exists tr2 st2 ks2 p2,
      tr_ksched tp st1 ks1 p1 tr2 st2 ks2 p2 /\ tr_inv tp P st2 p2 /\ tr_lock_inv T 0 st2 ks2 /\
      (forall k, k < NC -> p2 (tr_prod k) = (if tr_clustered tp then [csync L] else [])) /\
      (forall k c, k < NC -> c < 2 -> p2 (tr_role k c) = tr_cons_from_tile k c T) /\
      (forall r, NC * tr_n_roles_cta <= r -> p2 r = [])).
    { destruct (tr_know_prod_tail_cta 0 st1 ks1 p1 ltac:(destruct tr_HNC; lia) Hi1 Hl1 (Hp1_p 0 ltac:(destruct tr_HNC; lia)))
        as (tr_a & st_a & ks_a & p_a & Hka & Hia & Hla & Hpa).
      destruct tr_HNC as [HNC1 | HNC2].
      - exists tr_a, st_a, ks_a, p_a; split_and; try assumption.
        + intros k Hk; replace k with 0 by lia; rewrite Hpa; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
        + intros k c Hk Hc; rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact (Hp1_c k c Hk Hc).
        + intros r Hr; rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta in *; lia); exact (Hp1_o r Hr).
      - destruct (tr_know_prod_tail_cta 1 st_a ks_a p_a ltac:(lia) Hia Hla
                    ltac:(rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); apply Hp1_p; lia))
          as (tr_b & st_b & ks_b & p_b & Hkb & Hib & Hlb & Hpb).
        exists (tr_a ++ tr_b), st_b, ks_b, p_b; split_and; try assumption; [eapply tr_ksched_trans; [exact Hka | exact Hkb]| | |].
        + intros k Hk; destruct k as [|[|?]]; try lia;
            [rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hpa; unfold set_prog; rewrite Nat.eqb_refl; reflexivity
            |rewrite Hpb; unfold set_prog; rewrite Nat.eqb_refl; reflexivity].
        + intros k c Hk Hc; rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact (Hp1_c k c Hk Hc).
        + intros r Hr; rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta in *; lia); rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta in *; lia); exact (Hp1_o r Hr). }
    destruct Hpt as (tr2 & st2 & ks2 & p2 & Hk2 & Hi2 & Hl2 & Hp2_p & Hp2_c & Hp2_o).
    (* 4. Consumer tails + post across all (k, c) *)
    assert (Hct : exists tr3 st3 p3,
      tr_ksched tp st2 ks2 p2 tr3 st3 ks2 p3 /\ tr_inv tp P st3 p3 /\ tr_lock_inv T 0 st3 ks2 /\
      (forall q, q < NC * tr_n_roles_cta -> p3 q = (if tr_clustered tp then [csync L] else [])) /\
      (forall r, NC * tr_n_roles_cta <= r -> p3 r = [])).
    { destruct (tr_know_cons_tail_one 0 0 st2 ks2 p2 ltac:(destruct tr_HNC; lia) ltac:(lia) Hi2 Hl2 (Hp2_c 0 0 ltac:(destruct tr_HNC; lia) ltac:(lia)))
        as (tr_a & st_a & p_a & Hka & Hia & Hla & Hpa).
      destruct (tr_know_cons_tail_one 0 1 st_a ks2 p_a ltac:(destruct tr_HNC; lia) ltac:(lia) Hia Hla
                  ltac:(rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); apply Hp2_c; [destruct tr_HNC; lia | lia]))
        as (tr_b & st_b & p_b & Hkb & Hib & Hlb & Hpb).
      destruct tr_HNC as [HNC1 | HNC2].
      - exists (tr_a ++ tr_b), st_b, p_b; split_and; try assumption; [eapply tr_ksched_trans; [exact Hka | exact Hkb]| |].
        + intros q Hq; destruct (tr_role_decomp tp P q Hq) as [(k & Hk & ->) | (k & c & Hk & Hc & ->)].
          * rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact (Hp2_p k Hk).
          * replace k with 0 by lia; destruct c as [|[|?]]; try lia;
              [rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hpa; unfold set_prog; rewrite Nat.eqb_refl; reflexivity
              |rewrite Hpb; unfold set_prog; rewrite Nat.eqb_refl; reflexivity].
        + intros r Hr; rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); exact (Hp2_o r Hr).
      - destruct (tr_know_cons_tail_one 1 0 st_b ks2 p_b ltac:(lia) ltac:(lia) Hib Hlb
                    ltac:(rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); apply Hp2_c; lia))
          as (tr_c & st_c & p_c & Hkc & Hic & Hlc & Hpc).
        destruct (tr_know_cons_tail_one 1 1 st_c ks2 p_c ltac:(lia) ltac:(lia) Hic Hlc
                    ltac:(rewrite Hpc; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); apply Hp2_c; lia))
          as (tr_d & st_d & p_d & Hkd & Hid & Hld & Hpd).
        exists (tr_a ++ tr_b ++ tr_c ++ tr_d), st_d, p_d; split_and; try assumption;
          [eapply tr_ksched_trans; [exact Hka | eapply tr_ksched_trans; [exact Hkb | eapply tr_ksched_trans; [exact Hkc | exact Hkd]]]| |].
        + intros q Hq; destruct (tr_role_decomp tp P q Hq) as [(k & Hk & ->) | (k & c & Hk & Hc & ->)].
          * rewrite Hpd; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hpc; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact (Hp2_p k Hk).
          * destruct k as [|[|?]]; destruct c as [|[|?]]; try lia;
              rewrite Hpd; unfold set_prog; rewrite ?Nat.eqb_refl; try reflexivity;
              rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hpc; unfold set_prog; rewrite ?Nat.eqb_refl; try reflexivity;
              rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hpb; unfold set_prog; rewrite ?Nat.eqb_refl; try reflexivity;
              rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hpa; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
        + intros r Hr; rewrite Hpd; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); rewrite Hpc; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); rewrite Hpb; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); rewrite Hpa; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _)) by (unfold tr_role, tr_n_roles_cta in *; lia); exact (Hp2_o r Hr). }
    destruct Hct as (tr3 & st3 & p3 & Hk3 & Hi3 & Hl3 & Hp3_in & Hp3_o).
    (* 5. Closing: empty (1-CTA) or final csync L (2-CTA) *)
    destruct (tr_clustered tp) eqn:Hcl.
    - assert (HNC2 : NC = 2) by (unfold tr_n_ctas; rewrite Hcl; reflexivity).
      set (ac := csync L).
      assert (Hac_eq : ac = ActClusterSync (PtxClusterWf.all_roles L) (2 * tr_cta_threads)) by reflexivity.
      assert (Hin_cl : forall q, q < 6 <-> In q (PtxClusterWf.all_roles L))
        by (intro q; unfold PtxClusterWf.all_roles, tr_layout; cbn; lia).
      assert (Hrd_cs : tr_ready tp st3 p3 ac (pass_barrier p3 (PtxClusterWf.all_roles L))).
      { rewrite Hac_eq; apply tr_ready_cluster; [exact Hcl | unfold PtxClusterWf.all_roles, tr_layout; cbn; discriminate|].
        intros q Hin; apply Hin_cl in Hin; exists []; exact (Hp3_in q ltac:(unfold tr_n_roles_cta; lia)). }
      destruct (tr_inv_step tp P Hwf Hpok st3 p3 ac _ Hi3 Hrd_cs) as [Hne_cs Hnext_cs].
      destruct (non_trywait_step_some st3 ac I Hne_cs) as [st4 Hs4].
      specialize (Hnext_cs st4 Hs4).
      assert (Hq4 : tma_quiet st4 = true).
      { assert (Hq3 : tma_quiet st3 = true) by (exact (tr_lock_inv_tma_quiet st3 ks2 p3 Hi3 Hl3)).
        unfold epoch_step in Hs4; destruct (act_wf st3 ac); [|discriminate]; rewrite Hac_eq in Hs4; cbn [epoch_step_core] in Hs4;
          rewrite Hq3 in Hs4; injection Hs4 as <-;
          pose proof (bar_sync_keeps_queues st3 (PtxClusterWf.all_roles L) 0) as (_ & _ & _ & _ & Emb & Emids & _);
          unfold tma_quiet in *; rewrite Emb, Emids; exact Hq3. }
      exists (tr0 ++ tr1 ++ tr2 ++ tr3 ++ [(ac, tr_act_phase tp st3 ac)]), st4, (tr_teach tp st3 st4 ks2 ac), (pass_barrier p3 (PtxClusterWf.all_roles L)); split_and; try exact Hq4.
      + eapply tr_ksched_trans; [exact Hk0 | eapply tr_ksched_trans; [exact Hk1 | eapply tr_ksched_trans; [exact Hk2 | eapply tr_ksched_trans; [exact Hk3|]]]].
        apply tr_ksched_one; [exact Hrd_cs | exact Hs4 | unfold tr_needs_met, ac; rewrite Hcl; reflexivity].
      + intro r; unfold pass_barrier; destruct (nat_in_list r (PtxClusterWf.all_roles L)) eqn:Hin.
        * apply nat_in_list_true_iff, Hin_cl in Hin; rewrite (Hp3_in r ltac:(unfold tr_n_roles_cta; lia)); reflexivity.
        * apply nat_in_list_false_iff in Hin; apply Hp3_o; unfold tr_n_roles_cta; assert (~ r < 6) by (intro Hlt; apply Hin, Hin_cl; exact Hlt); lia.
    - exists (tr0 ++ tr1 ++ tr2 ++ tr3), st3, ks2, p3; split_and.
      + eapply tr_ksched_trans; [exact Hk0 | eapply tr_ksched_trans; [exact Hk1 | eapply tr_ksched_trans; [exact Hk2 | exact Hk3]]].
      + intro r; destruct (Nat.lt_ge_cases r (NC * tr_n_roles_cta)) as [Hlt | Hge]; [exact (Hp3_in r Hlt) | exact (Hp3_o r Hge)].
      + exact (tr_lock_inv_tma_quiet st3 ks2 p3 Hi3 Hl3).
  Qed.

End TrKnowTail.

(** ** 8. Exported Phased Knowledge & Combined Soundness Theorems *)

Theorem tr_program_phased_one_cta : forall tp P,
  tr_clustered tp = false ->
  tr_wf tp ->
  tr_program_ok tp P ->
  thread_phased (tr_st0 tp) (tr_progs tp P).
Proof.
  intros tp P Hcl Hwf Hpok.
  destruct (tr_know_full_run tp P Hwf Hpok) as (tr & st' & ks' & p' & Hks & Hemp & Hq).
  exists tr, st', p'; split_and; [exact (tr_ksched_to_one_cta tp _ _ _ _ _ _ _ Hcl Hks) | exact Hemp | exact Hq].
Qed.

Theorem tr_program_phased_cluster : forall tp P,
  tr_clustered tp = true ->
  tr_wf tp ->
  tr_program_ok tp P ->
  cluster_phased_mc (tr_st0 tp) (tr_progs tp P).
Proof.
  intros tp P Hcl Hwf Hpok.
  destruct (tr_know_full_run tp P Hwf Hpok) as (tr & st' & ks' & p' & Hks & Hemp & Hq).
  exists tr, st', p'; split_and; [exact (tr_ksched_to_cluster_mc tp _ _ _ _ _ _ _ Hcl Hks) | exact Hemp | exact Hq].
Qed.

Theorem tr_program_sound_one_cta : forall tp P,
  tr_clustered tp = false ->
  tr_wf tp ->
  tr_program_ok tp P ->
  bridge_safe (tr_st0 tp) (tr_progs tp P) /\
  thread_phased (tr_st0 tp) (tr_progs tp P).
Proof.
  intros tp P Hcl Hwf Hpok; split;
    [exact (tr_program_safe_one_cta tp P Hcl Hwf Hpok)
    |exact (tr_program_phased_one_cta tp P Hcl Hwf Hpok)].
Qed.

Theorem tr_program_sound_cluster : forall tp P,
  tr_clustered tp = true ->
  tr_wf tp ->
  tr_program_ok tp P ->
  cluster_wf (tr_layout tp) (tr_role_lists tp P) /\
  cluster_safe (tr_st0 tp) (tr_progs tp P) /\
  cluster_phased_mc (tr_st0 tp) (tr_progs tp P) /\
  exists tr, cluster_phased_run_mc (tr_st0 tp) (tr_progs tp P) tr /\
    forall t r i a m,
      ctreach tr_threads (tr_progs tp P) t ->
      i < tr_threads r ->
      nth_error (tr_progs tp P r) (tm_pc t r i) = Some a ->
      lead_only a = false \/ i = 0 ->
      cluster_act_mbar a = Some m ->
      ctact t r i a <> None ->
      match a with
      | ActMbarTryWait _ _ _ _ => run_phase tr r (tm_pc t r i) <= tm_phase t m
      | _ => tm_phase t m = run_phase tr r (tm_pc t r i)
      end.
Proof.
  intros tp P Hcl Hwf Hpok.
  split; [exact (tr_program_wf tp P Hcl Hwf Hpok)|].
  split; [exact (tr_program_safe_cluster tp P Hcl Hwf Hpok)|].
  pose proof (tr_program_phased_cluster tp P Hcl Hwf Hpok) as Hph.
  split; [exact Hph|].
  destruct Hph as [tr Hrun].
  exists tr; split; [exact Hrun|].
  exact (cluster_phase_sound_mc_holds (tr_n_ctas tp * tr_n_roles_cta) (tr_n_ctas tp * tr_S tp) tr_threads (tr_progs tp P) tr Hrun).
Qed.
