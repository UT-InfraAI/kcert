(** * 2-CTA Cluster Direct-RNE Knowledge & Phased-Run Proof — Part 2 (KCert #1702 Part 2, #1706 Wave 3 Slice 4)

    Continues [ClusterDirectKnow.v] with:
    - Consumer chunk execution ([cksched_cons_iss], [cksched_cons_compute_one]);
    - Consumer WGMMA retirement & local/remote empty-mbarrier releases ([cksched_cons_release_all]);
    - Full chunk lockstep transition ([cksched_chunk]);
    - Epilogue execution ([CldEpiSc], [CldEpiBulk], [CldEpiCarryWrite], [CldEpiCarryRead], [CldEpiConsBar]);
    - Tile induction, closing cluster barrier, and main theorem [cld_program_sound].

    Definitions and proofs only; zero axioms, zero [Admitted]. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxClusterSched PtxClusterPhases PtxClusterWf.
From Kcert.Analyses.staged Require Import MbarPhaseSound PhasedRingDef ClusterLower ClusterPhaseSoundMc
  ClusterDirectDef ClusterDirectSafe ClusterDirectSafeInit ClusterDirectSafeProd ClusterDirectSafeCons
  ClusterDirectSafeEnd ClusterDirectKnow.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Arguments Nat.div _ _ : simpl never.
Local Arguments Nat.modulo _ _ : simpl never.

Section CldKnowEnd.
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

  Local Ltac split_and := repeat (cbv zeta; match goal with |- _ /\ _ => split end).

  (** ** 5.3 Consumer Chunk Execution & Release *)

  Lemma is_scx_step_meta : forall r a st st',
    is_scx_r (cld_AR cp) r a = true ->
    epoch_step st a = Some st' ->
    es_n_roles st' = es_n_roles st /\
    es_role_threads st' = es_role_threads st /\
    es_slots st' = es_slots st /\
    es_mbars st' = es_mbars st /\
    same_queues st st' /\
    (forall q, own_epoch st' q = own_epoch st q) /\
    (forall ks, cluster_needs_met st ks a = true) /\
    (forall ks, cluster_teach_mc st st' ks a = ks).
  Proof.
    intros r a st st' Hsc Hs;
      pose proof (step_same_queues st a st' ltac:(destruct a; cbn [is_scx_r] in Hsc; try discriminate; exact I) Hs) as Hsq;
      destruct a; cbn [is_scx_r] in Hsc; try discriminate;
      unfold epoch_step in Hs; destruct (act_wf st _); try discriminate; cbn [epoch_step_core] in Hs;
      match type of Hs with (if ?b then _ else _) = _ => destruct b; try discriminate end;
      injection Hs as <-; split_and; try reflexivity; try exact Hsq.
    intro q; unfold own_epoch; cbn [es_roles];
      destruct (Nat.eqb_spec q r0) as [-> | Hne]; [rewrite upd_role_same; reflexivity | rewrite upd_role_other by exact Hne; reflexivity].
  Qed.

  Lemma cksched_scx_list : forall r l st ks p tail,
    cld_inv cp P st p ->
    forallb (is_scx_r (cld_AR cp) r) l = true ->
    p r = l ++ tail ->
    exists tr st' p',
      cksched st ks p tr st' ks p' /\
      cld_inv cp P st' p' /\
      (forall q, p' q = set_prog p r tail q) /\
      es_n_roles st' = es_n_roles st /\
      es_role_threads st' = es_role_threads st /\
      es_slots st' = es_slots st /\
      es_mbars st' = es_mbars st /\
      same_queues st st' /\
      (forall q, own_epoch st' q = own_epoch st q).
  Proof.
    intros r l; induction l as [|a rest IH]; intros st ks p tail Hinv Hsc Hpr.
    - cbn [app] in Hpr; exists [], st, p; split_and; try apply CksNil; try assumption; try reflexivity; try apply same_queues_refl.
      intro q; unfold set_prog; destruct (Nat.eqb_spec q r) as [-> |]; [exact Hpr | reflexivity].
    - cbn [forallb app] in Hsc, Hpr; apply andb_prop in Hsc as [Ha Hrest].
      assert (Hact : act_role a = Some r) by (destruct a; cbn [is_scx_r act_role] in *; try discriminate; apply andb_prop in Ha as [Er _]; apply Nat.eqb_eq in Er; subst; reflexivity).
      assert (Hntw : match a with ActMbarTryWait _ _ _ _ => False | _ => True end) by (destruct a; cbn in Ha; try discriminate; exact I).
      assert (Hrd : cluster_ready st p a (set_prog p r (rest ++ tail))) by (eapply CReadyRole; [exact Hpr | exact Hact]).
      destruct (cld_step_preserves cp P Hwf Hpok st p a (set_prog p r (rest ++ tail)) Hinv Hrd) as [Hne Hnext].
      destruct (non_trywait_step_some st a Hntw Hne) as [st1 Hs1].
      destruct (is_scx_step_meta r a st st1 Ha Hs1) as (M1 & M2 & M3 & M4 & Msq & M8 & Mnm & Mtc).
      specialize (Hnext st1 Hs1).
      assert (Hpr1 : set_prog p r (rest ++ tail) r = rest ++ tail) by (unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
      destruct (IH st1 ks (set_prog p r (rest ++ tail)) tail Hnext Hrest Hpr1)
        as (tr2 & st2 & p2 & Hck2 & Hinv2 & Hp2 & N1 & N2 & N3 & N4 & Nsq & N8).
      exists ((a, cluster_act_phase st a) :: tr2), st2, p2.
      split_and; try assumption; try reflexivity; try congruence.
      + econstructor; [exact Hrd | exact Hs1 | apply Mnm | rewrite Mtc; exact Hck2].
      + intro q; rewrite Hp2; unfold set_prog; destruct (q =? r); reflexivity.
      + eapply same_queues_trans; [exact Msq | exact Nsq].
  Qed.

  Lemma cksched_cons_iss : forall k c s q l st ks p tail,
    k < 2 -> c < cld_n_cons cp -> s < R ->
    let r := cld_role cp k c in
    cld_inv cp P st p ->
    es_n_roles st = 2 * n ->
    S q <= count_of (kn_all ks r) (FPhase (cld_mfull cp k s)) ->
    (forall x, In x (cld_stage_slots cp k s) ->
      exists e, sl_writer (es_slots st (cld_slot cp k x)) = Some (env_r, e) /\
                find (fun z => fst z =? e) (kn_env ks) = Some (e, (cld_mfull cp k s, S q))) ->
    Forall (fun y => exists x, In x (cld_stage_slots cp k s) /\ y = cld_slot cp k x) (rs_wgmma_pending_smem (es_roles st r)) ->
    forallb (cld_is_iss cp k c s) l = true ->
    p r = l ++ tail ->
    exists tr st' p',
      cksched st ks p tr st' ks p' /\
      cld_inv cp P st' p' /\
      (forall q0, p' q0 = set_prog p r tail q0) /\
      es_n_roles st' = es_n_roles st /\
      es_role_threads st' = es_role_threads st /\
      es_mbars st' = es_mbars st /\
      (forall q0, own_epoch st' q0 = own_epoch st q0) /\
      (forall y, sl_writer (es_slots st' y) = sl_writer (es_slots st y) /\
                 sl_readers (es_slots st' y) = sl_readers (es_slots st y)) /\
      (forall q0, q0 <> r -> es_roles st' q0 = es_roles st q0) /\
      rs_wgmma_queue (es_roles st' r) = rs_wgmma_queue (es_roles st r) /\
      rs_bulk_queue (es_roles st' r) = rs_bulk_queue (es_roles st r) /\
      rs_bulk_pending (es_roles st' r) = rs_bulk_pending (es_roles st r) /\
      Forall (fun y => exists x, In x (cld_stage_slots cp k s) /\ y = cld_slot cp k x) (rs_wgmma_pending_smem (es_roles st' r)).
  Proof.
    intros k c s q l; induction l as [|a rest IH]; intros st ks p tail Hk Hc Hs r Hinv Hnr Hkq Hwr Hpend Hiss Hpr.
    - cbn [app] in Hpr; exists [], st, p; split_and; try apply CksNil; try assumption; try reflexivity.
      + intro q0; unfold set_prog; destruct (Nat.eqb_spec q0 r) as [-> |]; [exact Hpr | reflexivity].
      + intro y; split; reflexivity.
    - cbn [forallb app] in Hiss, Hpr; apply andb_prop in Hiss as [Ha Hrest].
      unfold cld_is_iss in Ha; fold r in Ha.
      destruct (is_scx_r (cld_AR cp) r a) eqn:Escx.
      + (* Scalar reg action *)
        assert (Hact : act_role a = Some r)
          by (destruct a; cbn [is_scx_r act_role] in *; try discriminate; apply andb_prop in Escx as [Er _]; apply Nat.eqb_eq in Er; subst; reflexivity).
        assert (Hntw : match a with ActMbarTryWait _ _ _ _ => False | _ => True end) by (destruct a; cbn in Escx; try discriminate; exact I).
        assert (Hrd : cluster_ready st p a (set_prog p r (rest ++ tail))) by (eapply CReadyRole; [exact Hpr | exact Hact]).
        destruct (cld_step_preserves cp P Hwf Hpok st p a _ Hinv Hrd) as [Hne Hnext].
        destruct (non_trywait_step_some st a Hntw Hne) as [st1 Hs1].
        specialize (Hnext st1 Hs1).
        destruct (is_scx_step_meta r a st st1 Escx Hs1) as (M1 & M2 & M3 & M4 & Msq & Mown & Mnm & Mtc).
        assert (Hwr1 : forall x, In x (cld_stage_slots cp k s) ->
          exists e, sl_writer (es_slots st1 (cld_slot cp k x)) = Some (env_r, e) /\
                    find (fun z => fst z =? e) (kn_env ks) = Some (e, (cld_mfull cp k s, S q)))
          by (intros x Hx; rewrite M3; exact (Hwr x Hx)).
        assert (Hpend1 : Forall (fun y => exists x, In x (cld_stage_slots cp k s) /\ y = cld_slot cp k x) (rs_wgmma_pending_smem (es_roles st1 r)))
          by (rewrite <- (proj1 (proj2 (Msq r))); exact Hpend).
        assert (Hpr1 : set_prog p r (rest ++ tail) r = rest ++ tail) by (unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
        destruct (IH st1 ks (set_prog p r (rest ++ tail)) tail Hk Hc Hs Hnext (eq_trans M1 Hnr) Hkq Hwr1 Hpend1 Hrest Hpr1)
          as (tr2 & st2 & p2 & Hck2 & Hinv2 & Hp2 & N1 & N2 & N3 & Nown & Nsl & Nro & Nq1 & Nq2 & Nq3 & Npend).
        assert (Hro1 : forall q0, q0 <> r -> es_roles st1 q0 = es_roles st q0).
        { intros q0 Hq0; destruct a; cbn [is_scx_r] in Escx; try discriminate;
            apply andb_prop in Escx as [Er _]; apply Nat.eqb_eq in Er; subst r0;
            unfold epoch_step in Hs1; (destruct (act_wf st _); [|discriminate]); cbn [epoch_step_core] in Hs1;
            match type of Hs1 with (if ?b then _ else _) = _ => destruct b; try discriminate end;
            injection Hs1 as <-; try reflexivity; unfold upd_role; cbn [es_roles]; rewrite (proj2 (Nat.eqb_neq _ _) Hq0); reflexivity. }
        exists ((a, cluster_act_phase st a) :: tr2), st2, p2.
        split_and; try assumption; try reflexivity; try congruence.
        * econstructor; [exact Hrd | exact Hs1 | apply Mnm | rewrite Mtc; exact Hck2].
        * intro q0; rewrite Hp2; unfold set_prog, r; destruct (q0 =? cld_role cp k c); reflexivity.
        * intro y; destruct (Nsl y) as [X1 X2]; rewrite X1, X2, M3; split; reflexivity.
        * intros q0 Hq0; rewrite Nro by exact Hq0; apply Hro1; exact Hq0.
        * destruct (Msq r) as (Q1 & _ & _ & _); unfold r in *; congruence.
        * destruct (Msq r) as (_ & _ & Q3 & _); unfold r in *; congruence.
        * destruct (Msq r) as (_ & _ & _ & Q4); unfold r in *; congruence.
      + (* ActWgmmaIssue *)
        cbn [orb] in Ha; destruct a; try discriminate.
        repeat match type of Ha with (_ && _) = true => apply andb_prop in Ha as [Ha ?] end.
        apply Nat.eqb_eq in Ha; subst r0.
        assert (Hrd : cluster_ready st p (ActWgmmaIssue r smem regs) (set_prog p r (rest ++ tail)))
          by (eapply CReadyRole; [exact Hpr | reflexivity]).
        destruct (cld_step_preserves cp P Hwf Hpok st p _ _ Hinv Hrd) as [Hne Hnext].
        destruct (non_trywait_step_some st (ActWgmmaIssue r smem regs) I Hne) as [st1 Hs1].
        specialize (Hnext st1 Hs1).
        assert (Hsm_in : forall y, In y smem -> exists x, In x (cld_stage_slots cp k s) /\ y = cld_slot cp k x).
        { intros y Hy; rewrite forallb_forall in H0; specialize (H0 y Hy);
            apply nat_in_list_true_iff in H0; apply in_map_iff in H0 as (x & Heq & Hx); exists x; auto. }
        assert (Hnm : cluster_needs_met st ks (ActWgmmaIssue r smem regs) = true).
        { unfold cluster_needs_met, needs_met; rewrite forallb_forall; intros y Hy.
          destruct (Hsm_in y Hy) as (x & Hx & ->); destruct (Hwr x Hx) as (e & Hw & Hf).
          unfold knows_writer, knows_fence, role_env; rewrite Hnr, Hw; fold env_r; rewrite Nat.eqb_refl, Hf.
          apply andb_true_intro; split; [unfold knows; apply Nat.leb_le; exact Hkq | destruct (kn_px ks _) as [[? ?]|]; reflexivity]. }
        assert (Hfl : forall (ls : list slot_id) stx,
          let f acc s0 :=
            upd_slot acc s0 (mk_slot_record (sl_writer (es_slots acc s0)) (sl_readers (es_slots acc s0)) (sl_proxy (es_slots acc s0)) (add_wgmma_owner r (sl_owner (es_slots acc s0)))) in
          es_n_roles (fold_left f ls stx) = es_n_roles stx /\
          es_role_threads (fold_left f ls stx) = es_role_threads stx /\
          es_roles (fold_left f ls stx) = es_roles stx /\
          es_mbars (fold_left f ls stx) = es_mbars stx /\
          (forall y, sl_writer (es_slots (fold_left f ls stx) y) = sl_writer (es_slots stx y) /\
                     sl_readers (es_slots (fold_left f ls stx) y) = sl_readers (es_slots stx y))).
        { intros ls; induction ls as [|s0 ls IHl]; intro stx; cbn [fold_left];
            [split_and; try reflexivity; intro y; split; reflexivity|].
          set (stx1 := upd_slot stx s0 (mk_slot_record (sl_writer (es_slots stx s0)) (sl_readers (es_slots stx s0)) (sl_proxy (es_slots stx s0)) (add_wgmma_owner r (sl_owner (es_slots stx s0))))).
          cbv zeta; fold stx1; destruct (IHl stx1) as (R1 & R2 & R3 & R4 & R5); split_and;
            [etransitivity; [exact R1 | reflexivity]
            |etransitivity; [exact R2 | reflexivity]
            |etransitivity; [exact R3 | reflexivity]
            |etransitivity; [exact R4 | reflexivity]
            |intro y; destruct (R5 y) as [Y1 Y2]; split;
             [etransitivity; [exact Y1 | unfold stx1, upd_slot; cbn [es_slots]; destruct (Nat.eqb_spec y s0) as [-> |]; reflexivity]
             |etransitivity; [exact Y2 | unfold stx1, upd_slot; cbn [es_slots]; destruct (Nat.eqb_spec y s0) as [-> |]; reflexivity]]]. }
        assert (Hst1 : es_n_roles st1 = es_n_roles st /\ es_role_threads st1 = es_role_threads st /\
                       es_mbars st1 = es_mbars st /\ (forall q0, own_epoch st1 q0 = own_epoch st q0) /\
                       (forall y, sl_writer (es_slots st1 y) = sl_writer (es_slots st y) /\
                                  sl_readers (es_slots st1 y) = sl_readers (es_slots st y)) /\
                       (forall q0, q0 <> r -> es_roles st1 q0 = es_roles st q0) /\
                       rs_wgmma_queue (es_roles st1 r) = rs_wgmma_queue (es_roles st r) /\
                       rs_bulk_queue (es_roles st1 r) = rs_bulk_queue (es_roles st r) /\
                       rs_bulk_pending (es_roles st1 r) = rs_bulk_pending (es_roles st r) /\
                       rs_wgmma_pending_smem (es_roles st1 r) = smem ++ rs_wgmma_pending_smem (es_roles st r)).
        { unfold epoch_step in Hs1; destruct (act_wf st _); [|discriminate]; cbn [epoch_step_core] in Hs1.
          destruct (_ && _); [|discriminate]; injection Hs1 as <-.
          set (st1_0 := upd_role st r (mk_role_state (rs_vc (es_roles st r)) (rs_cp_queue (es_roles st r)) (rs_cp_pending (es_roles st r))
                          (rs_wgmma_queue (es_roles st r)) (smem ++ rs_wgmma_pending_smem (es_roles st r))
                          (regs ++ rs_wgmma_pending_regs (es_roles st r)) (rs_wgmma_touched_regs (es_roles st r))
                          (rs_bulk_queue (es_roles st r)) (rs_bulk_pending (es_roles st r)))).
          destruct (Hfl smem st1_0) as (F1 & F2 & F3 & F4 & F5).
          split_and;
            [etransitivity; [exact F1 | reflexivity]
            |etransitivity; [exact F2 | reflexivity]
            |etransitivity; [exact F4 | reflexivity]
            |intro q0; unfold own_epoch; rewrite F3; unfold st1_0, upd_role; cbn [es_roles]; destruct (Nat.eqb_spec q0 r) as [-> |]; reflexivity
            |intro y; destruct (F5 y) as [Y1 Y2]; rewrite Y1, Y2; split; reflexivity
            |intros q0 Hq0; rewrite F3; unfold st1_0, upd_role; cbn [es_roles]; rewrite (proj2 (Nat.eqb_neq _ _) Hq0); reflexivity
            |rewrite F3; unfold st1_0, upd_role; cbn [es_roles]; rewrite Nat.eqb_refl; reflexivity
            |rewrite F3; unfold st1_0, upd_role; cbn [es_roles]; rewrite Nat.eqb_refl; reflexivity
            |rewrite F3; unfold st1_0, upd_role; cbn [es_roles]; rewrite Nat.eqb_refl; reflexivity
            |rewrite F3; unfold st1_0, upd_role; cbn [es_roles]; rewrite Nat.eqb_refl; reflexivity]. }
        destruct Hst1 as (M1 & M2 & M3 & Mown & Msl & Mro & Mq1 & Mq2 & Mq3 & Mpend).
        assert (Hwr1 : forall x, In x (cld_stage_slots cp k s) ->
          exists e, sl_writer (es_slots st1 (cld_slot cp k x)) = Some (env_r, e) /\
                    find (fun z => fst z =? e) (kn_env ks) = Some (e, (cld_mfull cp k s, S q)))
          by (intros x Hx; rewrite (proj1 (Msl _)); exact (Hwr x Hx)).
        assert (Hpend1 : Forall (fun y => exists x, In x (cld_stage_slots cp k s) /\ y = cld_slot cp k x) (rs_wgmma_pending_smem (es_roles st1 r)))
          by (rewrite Mpend; apply Forall_app; split; [apply Forall_forall; exact Hsm_in | exact Hpend]).
        assert (Hpr1 : set_prog p r (rest ++ tail) r = rest ++ tail) by (unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
        destruct (IH st1 ks (set_prog p r (rest ++ tail)) tail Hk Hc Hs Hnext (eq_trans M1 Hnr) Hkq Hwr1 Hpend1 Hrest Hpr1)
          as (tr2 & st2 & p2 & Hck2 & Hinv2 & Hp2 & N1 & N2 & N3 & Nown & Nsl & Nro & Nq1 & Nq2 & Nq3 & Npend).
        exists ((ActWgmmaIssue r smem regs, cluster_act_phase st (ActWgmmaIssue r smem regs)) :: tr2), st2, p2.
        unfold r in *; split_and; try assumption; try congruence.
        * econstructor; [exact Hrd | exact Hs1 | exact Hnm | exact Hck2].
        * intro q0; rewrite Hp2; unfold set_prog, r; destruct (q0 =? cld_role cp k c); reflexivity.
        * intro y; destruct (Nsl y) as [X1 X2]; destruct (Msl y) as [Y1 Y2]; split; congruence.
        * intros q0 Hq0; rewrite Nro by exact Hq0; apply Mro; exact Hq0.
  Qed.

  (** Run one consumer [(k, c)]'s compute portion of chunk [(t, ck)]:
      [pre ++ [TryWait mfull; WgmmaFence] ++ iss ++ [WgmmaCommit] ++ mid]. *)
  Lemma cksched_cons_compute_one : forall k c t ck st ks p tail,
    k < 2 -> c < cld_n_cons cp -> t < T -> ck < C ->
    let g := t * C + ck in
    let s := g mod R in
    let q := g / R in
    let r := cld_role cp k c in
    cld_inv cp P st p ->
    ks_ok st ks ->
    es_n_roles st = 2 * n ->
    es_role_threads st = cld_threads ->
    all_mbars_known cp ks (kn_all ks r) ->
    (exists mbf, es_mbars st (cld_mfull cp k s) = Some mbf /\
      mb_phase mbf = S q /\
      S q <= count_of (kn_done ks (cld_mfull cp k s)) (FPhase (cld_mfull cp k s)) /\
      q <= count_of (kn_done ks (cld_mfull cp k s)) (FPhase (cld_mempty cp k s)) /\
      q <= count_of (kn_done ks (cld_mfull cp k s)) (FPhase (cld_mempty cp (1 - k) s))) ->
    q <= count_of (kn_all ks r) (FPhase (cld_mfull cp k s)) ->
    (forall x, In x (cld_stage_slots cp k s) ->
      exists e, sl_writer (es_slots st (cld_slot cp k x)) = Some (env_r, e) /\
                find (fun z => fst z =? e) (kn_env ks) = Some (e, (cld_mfull cp k s, S q))) ->
    rs_wgmma_pending_smem (es_roles st r) = [] ->
    p r = cldp_cons_chunk_pre P k c t ck ++
          [ActMbarTryWait r (cld_mfull cp k s) (Nat.odd q) false; ActWgmmaFence r] ++
          cldp_cons_chunk_iss P k c t ck ++ [ActWgmmaCommit r] ++
          cldp_cons_chunk_mid P k c t ck ++ tail ->
    exists tr st' ks' p',
      cksched st ks p tr st' ks' p' /\
      cld_inv cp P st' p' /\
      ks_ok st' ks' /\
      (forall q0, p' q0 = set_prog p r tail q0) /\
      es_n_roles st' = es_n_roles st /\
      es_role_threads st' = es_role_threads st /\
      es_mbars st' = es_mbars st /\
      (forall q0, q0 <> r -> own_epoch st' q0 = own_epoch st q0) /\
      own_epoch st r <= own_epoch st' r /\
      (forall y, sl_writer (es_slots st' y) = sl_writer (es_slots st y) /\
                 sl_readers (es_slots st' y) = sl_readers (es_slots st y)) /\
      (forall q0, q0 <> r ->
        rs_wgmma_queue (es_roles st' q0) = rs_wgmma_queue (es_roles st q0) /\
        rs_wgmma_pending_smem (es_roles st' q0) = rs_wgmma_pending_smem (es_roles st q0) /\
        rs_bulk_queue (es_roles st' q0) = rs_bulk_queue (es_roles st q0) /\
        rs_bulk_pending (es_roles st' q0) = rs_bulk_pending (es_roles st q0)) /\
      rs_wgmma_pending_smem (es_roles st' r) = [] /\
      rs_bulk_queue (es_roles st' r) = rs_bulk_queue (es_roles st r) /\
      rs_bulk_pending (es_roles st' r) = rs_bulk_pending (es_roles st r) /\
      (exists grp, rs_wgmma_queue (es_roles st' r) = rs_wgmma_queue (es_roles st r) ++ [grp] /\
        Forall (fun y => exists x, In x (cld_stage_slots cp k s) /\ y = cld_slot cp k x) (wg_smem_slots grp)) /\
      kn_fence ks' = kn_fence ks /\ kn_now ks' = kn_now ks /\ kn_done ks' = kn_done ks /\
      kn_env ks' = kn_env ks /\ kn_px ks' = kn_px ks /\ kn_init ks' = kn_init ks /\ kn_rf ks' = kn_rf ks /\
      (forall q0, q0 <> r -> kn_all ks' q0 = kn_all ks q0 /\ kn_lead ks' q0 = kn_lead ks q0) /\
      (forall f, count_of (kn_all ks r) f <= count_of (kn_all ks' r) f /\
                 count_of (kn_lead ks r) f <= count_of (kn_lead ks' r) f) /\
      S q <= count_of (kn_all ks' r) (FPhase (cld_mfull cp k s)) /\
      q <= count_of (kn_all ks' r) (FPhase (cld_mempty cp k s)) /\
      q <= count_of (kn_all ks' r) (FPhase (cld_mempty cp (1 - k) s)).
  Proof.
    intros k c t ck st ks p tail Hk Hc Ht Hck g s q r Hinv Hks Hnr Hrt Hmbar
           (mbf0 & Embf0 & Eph0 & Hd1 & Hd2 & Hd3) Hkq Hwr Hpend0 Hpr.
    pose proof (cld_pos cp P Hwf Hpok) as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    assert (Hs : s < R) by (unfold s; apply Nat.mod_upper_bound; lia).
    repeat rewrite <- app_assoc in Hpr.
    (* 1. pre *)
    destruct (cksched_scx_list r (cldp_cons_chunk_pre P k c t ck) st ks p _ Hinv (cldp_Hcons_chunk_pre cp P Hpok k c t ck Hk Hc Ht Hck) Hpr)
      as (tr1 & st1 & p1 & Hck1 & Hinv1 & Hp1 & A1 & A3 & A4 & A5 & Asq & Aown).
    assert (Hks1 : ks_ok st1 ks) by (apply (ks_ok_lift_state st st1 ks); [intro q0; rewrite Aown; lia | intro m; unfold phase_of; rewrite A5; lia | exact A1 | exact Hks]).
    (* 2. TryWait mfull *)
    set (aw := ActMbarTryWait r (cld_mfull cp k s) (Nat.odd q) false).
    set (tail2 := ActWgmmaFence r :: cldp_cons_chunk_iss P k c t ck ++ ActWgmmaCommit r :: cldp_cons_chunk_mid P k c t ck ++ tail).
    assert (Hp1_r : p1 r = aw :: tail2) by (rewrite Hp1; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
    assert (Hrd2 : cluster_ready st1 p1 aw (set_prog p1 r tail2)) by (eapply CReadyRole; [exact Hp1_r | reflexivity]).
    destruct (cld_step_preserves cp P Hwf Hpok st1 p1 aw _ Hinv1 Hrd2) as [Hne2 Hnext2].
    assert (Embf1 : es_mbars st1 (cld_mfull cp k s) = Some mbf0) by (rewrite A5; exact Embf0).
    assert (Hpar2 : Nat.odd (mb_phase mbf0) <> Nat.odd q) by (rewrite Eph0, Nat.odd_succ; destruct (Nat.even q) eqn:Ee; rewrite <- Nat.negb_odd in Ee; destruct (Nat.odd q); discriminate).
    destruct (trywait_step_some st1 r (cld_mfull cp k s) (Nat.odd q) false mbf0 Embf1 Hpar2 Hne2) as [st2 Hs2].
    specialize (Hnext2 st2 Hs2).
    assert (Hnm2 : cluster_needs_met st1 ks aw = true).
    { unfold aw, cluster_needs_met, needs_met; unfold phase_of; rewrite Embf1, Eph0.
      rewrite (proj1 (Hmbar k s Hk Hs)), (proj2 (Nat.leb_le (S q) (S (count_of (kn_all ks r) (FPhase (cld_mfull cp k s))))) ltac:(lia)); reflexivity. }
    set (ks2 := cluster_teach_mc st1 st2 ks aw).
    assert (Hks2 : ks_ok st2 ks2) by (exact (ks_ok_step st1 aw st2 ks Hs2 Hks1)).
    assert (Bsq : same_queues st1 st2) by (eapply step_same_queues; [| exact Hs2]; exact I).
    assert (Hst2 : es_n_roles st2 = es_n_roles st1 /\ es_role_threads st2 = es_role_threads st1 /\
                   es_slots st2 = es_slots st1 /\ es_mbars st2 = es_mbars st1 /\
                   (forall q0, q0 <> r -> own_epoch st2 q0 = own_epoch st1 q0) /\ own_epoch st1 r <= own_epoch st2 r).
    { pose proof (epoch_step_own_epoch_mono st1 aw st2 r Hs2) as Hm.
      fold aw in Hs2; unfold epoch_step in Hs2; destruct (act_wf st1 aw); [|discriminate]; unfold aw in Hs2; cbn [epoch_step_core] in Hs2.
      rewrite Embf1 in Hs2; repeat match type of Hs2 with (if ?b then _ else _) = _ => destruct b; try discriminate end.
      rewrite Eph0 in Hs2; destruct (mb_completed_vcs mbf0 q); [|discriminate]; injection Hs2 as <-; split_and; try reflexivity; try exact Hm.
      intros q0 Hq0; unfold own_epoch, upd_role; cbn [es_roles]; rewrite (proj2 (Nat.eqb_neq _ _) Hq0); reflexivity. }
    destruct Hst2 as (B1 & B3 & B4 & B5 & Bown_o & Bown_r).
    assert (Hks2_all : S q <= count_of (kn_all ks2 r) (FPhase (cld_mfull cp k s)) /\
                       q <= count_of (kn_all ks2 r) (FPhase (cld_mempty cp k s)) /\
                       q <= count_of (kn_all ks2 r) (FPhase (cld_mempty cp (1 - k) s))).
    { unfold ks2, aw; cbn [cluster_teach_mc cluster_teach teach set_kn kn_all]; unfold upd; rewrite Nat.eqb_refl;
        repeat split; (eapply Nat.le_trans; [|apply count_of_join_ge_l]); assumption. }
    destruct Hks2_all as (Hk2_f & Hk2_el & Hk2_ep).
    (* 3. ActWgmmaFence r *)
    set (p2 := set_prog p1 r tail2).
    set (tail3 := cldp_cons_chunk_iss P k c t ck ++ ActWgmmaCommit r :: cldp_cons_chunk_mid P k c t ck ++ tail).
    assert (Hp2_r : p2 r = ActWgmmaFence r :: tail3) by (unfold p2, set_prog; rewrite Nat.eqb_refl; reflexivity).
    assert (Hrd3 : cluster_ready st2 p2 (ActWgmmaFence r) (set_prog p2 r tail3)) by (eapply CReadyRole; [exact Hp2_r | reflexivity]).
    destruct (cld_step_preserves cp P Hwf Hpok st2 p2 (ActWgmmaFence r) _ Hnext2 Hrd3) as [Hne3 Hnext3].
    destruct (non_trywait_step_some st2 (ActWgmmaFence r) I Hne3) as [st3 Hs3].
    specialize (Hnext3 st3 Hs3).
    assert (Csq : same_queues st2 st3) by (eapply step_same_queues; [| exact Hs3]; exact I).
    assert (Hst3 : es_n_roles st3 = es_n_roles st2 /\ es_role_threads st3 = es_role_threads st2 /\
                   es_slots st3 = es_slots st2 /\ es_mbars st3 = es_mbars st2 /\
                   (forall q0, own_epoch st3 q0 = own_epoch st2 q0)).
    { unfold epoch_step in Hs3; destruct (act_wf st2 _); [|discriminate]; cbn [epoch_step_core] in Hs3;
        injection Hs3 as <-; split_and; try reflexivity;
        intro q0; unfold own_epoch, upd_role; cbn [es_roles]; destruct (Nat.eqb_spec q0 r) as [-> |]; reflexivity. }
    destruct Hst3 as (C1 & C3 & C4 & C5 & Cown).
    assert (Hks3 : ks_ok st3 ks2) by (apply (ks_ok_lift_state st2 st3 ks2); [intro q0; rewrite Cown; lia | intro m; unfold phase_of; rewrite C5; lia | exact C1 | exact Hks2]).
    (* 4. cldp_cons_chunk_iss *)
    set (p3 := set_prog p2 r tail3).
    assert (Hp3_r : p3 r = cldp_cons_chunk_iss P k c t ck ++ (ActWgmmaCommit r :: cldp_cons_chunk_mid P k c t ck ++ tail))
      by (unfold p3, set_prog; rewrite Nat.eqb_refl; reflexivity).
    assert (Hwr3 : forall x, In x (cld_stage_slots cp k s) ->
      exists e, sl_writer (es_slots st3 (cld_slot cp k x)) = Some (env_r, e) /\
                find (fun z => fst z =? e) (kn_env ks2) = Some (e, (cld_mfull cp k s, S q)))
      by (intros x Hx; rewrite C4, B4, A4; unfold ks2, aw; exact (Hwr x Hx)).
    assert (Hpend3 : Forall (fun y => exists x, In x (cld_stage_slots cp k s) /\ y = cld_slot cp k x) (rs_wgmma_pending_smem (es_roles st3 r))).
    { destruct (Csq r) as (_ & Q1 & _); destruct (Bsq r) as (_ & Q2 & _); destruct (Asq r) as (_ & Q3 & _);
        rewrite <- Q1, <- Q2, <- Q3, Hpend0; constructor. }
    pose proof (cldp_Hcons_chunk_iss cp P Hpok k c t ck Hk Hc Ht Hck) as Hiss_ok; fold C R g s in Hiss_ok.
    destruct (cksched_cons_iss k c s q (cldp_cons_chunk_iss P k c t ck) st3 ks2 p3 _ Hk Hc Hs Hnext3
                (eq_trans C1 (eq_trans B1 (eq_trans A1 Hnr))) Hk2_f Hwr3 Hpend3 Hiss_ok Hp3_r)
      as (tr4 & st4 & p4 & Hck4 & Hinv4 & Hp4 & D1 & D3 & D5 & Down & Dsl & Dro & Dq1 & Dq2 & Dq3 & Dpend).
    assert (Hks4 : ks_ok st4 ks2) by (apply (ks_ok_lift_state st3 st4 ks2); [intro q0; rewrite Down; lia | intro m; unfold phase_of; rewrite D5; lia | exact D1 | exact Hks3]).
    (* 5. ActWgmmaCommit r *)
    set (tail5 := cldp_cons_chunk_mid P k c t ck ++ tail).
    assert (Hp4_r : p4 r = ActWgmmaCommit r :: tail5) by (rewrite Hp4; unfold set_prog; rewrite Nat.eqb_refl; reflexivity).
    assert (Hrd5 : cluster_ready st4 p4 (ActWgmmaCommit r) (set_prog p4 r tail5)) by (eapply CReadyRole; [exact Hp4_r | reflexivity]).
    destruct (cld_step_preserves cp P Hwf Hpok st4 p4 (ActWgmmaCommit r) _ Hinv4 Hrd5) as [Hne5 Hnext5].
    destruct (non_trywait_step_some st4 (ActWgmmaCommit r) I Hne5) as [st5 Hs5].
    specialize (Hnext5 st5 Hs5).
    assert (Hst5 : es_n_roles st5 = es_n_roles st4 /\ es_role_threads st5 = es_role_threads st4 /\
                   es_slots st5 = es_slots st4 /\ es_mbars st5 = es_mbars st4 /\
                   (forall q0, own_epoch st5 q0 = own_epoch st4 q0) /\
                   (forall q0, q0 <> r -> es_roles st5 q0 = es_roles st4 q0) /\
                   rs_wgmma_pending_smem (es_roles st5 r) = [] /\
                   rs_bulk_queue (es_roles st5 r) = rs_bulk_queue (es_roles st4 r) /\
                   rs_bulk_pending (es_roles st5 r) = rs_bulk_pending (es_roles st4 r) /\
                   rs_wgmma_queue (es_roles st5 r) = rs_wgmma_queue (es_roles st4 r) ++
                     [mk_wgmma_group (rs_wgmma_pending_smem (es_roles st4 r)) (rs_wgmma_pending_regs (es_roles st4 r))]).
    { unfold epoch_step in Hs5; destruct (act_wf st4 _); [|discriminate]; cbn [epoch_step_core] in Hs5;
        injection Hs5 as <-; split_and; try reflexivity;
        [intro q0; unfold own_epoch, upd_role; cbn [es_roles]; destruct (Nat.eqb_spec q0 r) as [-> |]; reflexivity
        |intros q0 Hq0; unfold upd_role; cbn [es_roles]; rewrite (proj2 (Nat.eqb_neq _ _) Hq0); reflexivity
        |unfold upd_role; cbn [es_roles]; rewrite Nat.eqb_refl; reflexivity
        |unfold upd_role; cbn [es_roles]; rewrite Nat.eqb_refl; reflexivity
        |unfold upd_role; cbn [es_roles]; rewrite Nat.eqb_refl; reflexivity
        |unfold upd_role; cbn [es_roles]; rewrite Nat.eqb_refl; reflexivity]. }
    destruct Hst5 as (E1 & E3 & E4 & E5 & Eown & Ero & Epend & Ebq & Ebp & Ewq).
    assert (Hks5 : ks_ok st5 ks2) by (apply (ks_ok_lift_state st4 st5 ks2); [intro q0; rewrite Eown; lia | intro m; unfold phase_of; rewrite E5; lia | exact E1 | exact Hks4]).
    (* 6. cldp_cons_chunk_mid *)
    set (p5 := set_prog p4 r tail5).
    assert (Hp5_r : p5 r = cldp_cons_chunk_mid P k c t ck ++ tail) by (unfold p5, set_prog; rewrite Nat.eqb_refl; reflexivity).
    destruct (cksched_scx_list r (cldp_cons_chunk_mid P k c t ck) st5 ks2 p5 tail Hnext5 (cldp_Hcons_chunk_mid cp P Hpok k c t ck Hk Hc Ht Hck) Hp5_r)
      as (tr6 & st6 & p6 & Hck6 & Hinv6 & Hp6 & F1 & F3 & F4 & F5 & Fsq & Fown).
    assert (Hks6 : ks_ok st6 ks2) by (apply (ks_ok_lift_state st5 st6 ks2); [intro q0; rewrite Fown; lia | intro m; unfold phase_of; rewrite F5; lia | exact F1 | exact Hks5]).
    exists (tr1 ++ [(aw, cluster_act_phase st1 aw)] ++ [(ActWgmmaFence r, cluster_act_phase st2 (ActWgmmaFence r))] ++
            tr4 ++ [(ActWgmmaCommit r, cluster_act_phase st4 (ActWgmmaCommit r))] ++ tr6), st6, ks2, p6.
    split_and; try assumption; try reflexivity; try congruence.
    - eapply cksched_trans; [exact Hck1|]; eapply cksched_trans; [apply cksched_one; [exact Hrd2 | exact Hs2 | exact Hnm2]|].
      eapply cksched_trans; [apply cksched_one; [exact Hrd3 | exact Hs3 | reflexivity]|].
      eapply cksched_trans; [exact Hck4|]; eapply cksched_trans; [apply cksched_one; [exact Hrd5 | exact Hs5 | reflexivity] | exact Hck6].
    - intro q0; unfold r in *; rewrite Hp6; unfold p5, set_prog; destruct (Nat.eqb_spec q0 (cld_role cp k c)) as [-> | Hne]; [reflexivity|];
        rewrite Hp4; unfold p3, p2, set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hne), Hp1; unfold set_prog;
        rewrite (proj2 (Nat.eqb_neq _ _) Hne); reflexivity.
    - intros q0 Hq0; rewrite Fown, Eown, Down, Cown, Bown_o, Aown; [reflexivity | exact Hq0].
    - intro y; rewrite F4, E4; destruct (Dsl y) as [X1 X2]; rewrite X1, X2, C4, B4, A4; split; reflexivity.
    - intros q0 Hq0; destruct (Fsq q0) as (X1 & X2 & X3 & X4); rewrite <- X1, <- X2, <- X3, <- X4, (Ero q0 Hq0), (Dro q0 Hq0);
        destruct (Csq q0) as (Y1 & Y2 & Y3 & Y4); destruct (Bsq q0) as (Z1 & Z2 & Z3 & Z4); destruct (Asq q0) as (W1 & W2 & W3 & W4);
        split_and; congruence.
    - destruct (Fsq r) as (_ & X2 & _); unfold r in *; congruence.
    - destruct (Fsq r) as (_ & _ & X3 & _); destruct (Csq r) as (_ & _ & Y3 & _); destruct (Bsq r) as (_ & _ & Z3 & _); destruct (Asq r) as (_ & _ & W3 & _); unfold r in *; congruence.
    - destruct (Fsq r) as (_ & _ & _ & X4); destruct (Csq r) as (_ & _ & _ & Y4); destruct (Bsq r) as (_ & _ & _ & Z4); destruct (Asq r) as (_ & _ & _ & W4); unfold r in *; congruence.
    - exists (mk_wgmma_group (rs_wgmma_pending_smem (es_roles st4 r)) (rs_wgmma_pending_regs (es_roles st4 r))).
      split; [destruct (Fsq r) as (X1 & _); destruct (Csq r) as (Y1 & _); destruct (Bsq r) as (Z1 & _); destruct (Asq r) as (W1 & _); unfold r in *; congruence
             |exact Dpend].
    - intros q0 Hq0; unfold ks2, aw; cbn [cluster_teach_mc cluster_teach teach set_kn kn_all kn_lead]; unfold upd;
        rewrite (proj2 (Nat.eqb_neq _ _) Hq0); split; reflexivity.
    - intro f; unfold ks2, aw; cbn [cluster_teach_mc cluster_teach teach set_kn kn_all kn_lead]; unfold upd;
        rewrite Nat.eqb_refl; split; apply count_of_join_ge_r.
  Qed.

  (** Run [ActWgmmaWait r keep] for one consumer [(k, c)], retiring its head group of stage [sd]. *)
  Lemma cksched_wgmma_wait_one : forall k c sd keep grp kept_q st ks p tail,
    k < 2 -> c < cld_n_cons cp -> sd < R ->
    let r := cld_role cp k c in
    cld_inv cp P st p ->
    ks_ok st ks ->
    rs_wgmma_queue (es_roles st r) = grp :: kept_q ->
    length kept_q = keep ->
    Forall (fun y => exists x, In x (cld_stage_slots cp k sd) /\ y = cld_slot cp k x) (wg_smem_slots grp) ->
    p r = ActWgmmaWait r keep :: tail ->
    exists tr st' p',
      cksched st ks p tr st' ks p' /\
      cld_inv cp P st' p' /\
      ks_ok st' ks /\
      (forall q0, p' q0 = set_prog p r tail q0) /\
      es_n_roles st' = es_n_roles st /\
      es_role_threads st' = es_role_threads st /\
      es_mbars st' = es_mbars st /\
      (forall q0, q0 <> r -> es_roles st' q0 = es_roles st q0) /\
      own_epoch st' r = S (own_epoch st r) /\
      rs_wgmma_queue (es_roles st' r) = kept_q /\
      rs_wgmma_pending_smem (es_roles st' r) = rs_wgmma_pending_smem (es_roles st r) /\
      rs_bulk_queue (es_roles st' r) = rs_bulk_queue (es_roles st r) /\
      rs_bulk_pending (es_roles st' r) = rs_bulk_pending (es_roles st r) /\
      (forall y, sl_writer (es_slots st' y) = sl_writer (es_slots st y)) /\
      (forall y, (forall x, In x (cld_stage_slots cp k sd) -> y <> cld_slot cp k x) -> es_slots st' y = es_slots st y) /\
      (forall y rr re, In (rr, re) (sl_readers (es_slots st' y)) ->
        In (rr, re) (sl_readers (es_slots st y)) \/ (rr = r /\ re = own_epoch st' r)).
  Proof.
    intros k c sd keep grp kept_q st ks p tail Hk Hc Hsd r Hinv Hks Hq Hlen Hgrp Hpr.
    set (a := ActWgmmaWait r keep).
    assert (Hrd : cluster_ready st p a (set_prog p r tail)) by (eapply CReadyRole; [exact Hpr | reflexivity]).
    destruct (cld_step_preserves cp P Hwf Hpok st p a _ Hinv Hrd) as [Hne Hnext].
    destruct (non_trywait_step_some st a I Hne) as [st1 Hs1].
    specialize (Hnext st1 Hs1).
    assert (Hks1 : ks_ok st1 ks) by (exact (ks_ok_step st a st1 ks Hs1 Hks)).
    assert (Hret : firstn (length (rs_wgmma_queue (es_roles st r)) - keep) (rs_wgmma_queue (es_roles st r)) = [grp] /\
                   skipn (length (rs_wgmma_queue (es_roles st r)) - keep) (rs_wgmma_queue (es_roles st r)) = kept_q).
    { rewrite Hq; cbn [length]; replace (S (length kept_q) - keep) with 1 by lia; split; reflexivity. }
    destruct Hret as [Hfn Hsk].
    assert (Hfl : forall (ls : list slot_id) stx e_new,
      Forall (fun y => exists x, In x (cld_stage_slots cp k sd) /\ y = cld_slot cp k x) ls ->
      let f acc s0 :=
        upd_slot acc s0 (mk_slot_record (sl_writer (es_slots acc s0)) (epoch_pair_add r e_new (sl_readers (es_slots acc s0))) (sl_proxy (es_slots acc s0)) (release_wgmma_owner r (sl_owner (es_slots acc s0)))) in
      es_n_roles (fold_left f ls stx) = es_n_roles stx /\
      es_role_threads (fold_left f ls stx) = es_role_threads stx /\
      es_roles (fold_left f ls stx) = es_roles stx /\
      es_mbars (fold_left f ls stx) = es_mbars stx /\
      (forall y, sl_writer (es_slots (fold_left f ls stx) y) = sl_writer (es_slots stx y)) /\
      (forall y, (forall x, In x (cld_stage_slots cp k sd) -> y <> cld_slot cp k x) -> es_slots (fold_left f ls stx) y = es_slots stx y) /\
      (forall y rr re, In (rr, re) (sl_readers (es_slots (fold_left f ls stx) y)) ->
        In (rr, re) (sl_readers (es_slots stx y)) \/ (rr = r /\ re = e_new))).
    { intros ls; induction ls as [|s0 ls IHl]; intros stx e_new Hfa; cbn [fold_left];
        [split_and; try reflexivity; intros; left; assumption|].
      inversion Hfa as [|? ? (x0 & Hx0 & ->) Hrest]; subst.
      set (stx1 := upd_slot stx (cld_slot cp k x0) (mk_slot_record (sl_writer (es_slots stx (cld_slot cp k x0)))
                     (epoch_pair_add r e_new (sl_readers (es_slots stx (cld_slot cp k x0))))
                     (sl_proxy (es_slots stx (cld_slot cp k x0))) (release_wgmma_owner r (sl_owner (es_slots stx (cld_slot cp k x0)))))).
      cbv zeta; fold stx1; destruct (IHl stx1 e_new Hrest) as (R1 & R2 & R3 & R4 & R5 & R6 & R7).
      split_and;
        [etransitivity; [exact R1 | reflexivity]
        |etransitivity; [exact R2 | reflexivity]
        |etransitivity; [exact R3 | reflexivity]
        |etransitivity; [exact R4 | reflexivity]
        |intro y; etransitivity; [exact (R5 y) | unfold stx1, upd_slot; cbn [es_slots]; destruct (Nat.eqb_spec y (cld_slot cp k x0)) as [-> |]; reflexivity]
        |intros y Hy; etransitivity; [exact (R6 y Hy) | unfold stx1, upd_slot; cbn [es_slots]; rewrite (proj2 (Nat.eqb_neq _ _) (Hy x0 Hx0)); reflexivity]
        |intros y rr re Hin; destruct (R7 y rr re Hin) as [Hin1 | Hnew]; [|right; exact Hnew];
         unfold stx1, upd_slot in Hin1; cbn [es_slots] in Hin1; destruct (Nat.eqb_spec y (cld_slot cp k x0)) as [-> |];
         [cbn [sl_readers] in Hin1; apply epoch_pair_add_in in Hin1 as [[-> ->] | Horig]; [right; auto | left; exact Horig]
         |left; exact Hin1]]. }
    assert (Hstep : st1 = fold_left (fun acc s0 =>
        upd_slot acc s0 (mk_slot_record (sl_writer (es_slots acc s0)) (epoch_pair_add r (S (own_epoch st r)) (sl_readers (es_slots acc s0))) (sl_proxy (es_slots acc s0)) (release_wgmma_owner r (sl_owner (es_slots acc s0)))))
        (wg_smem_slots grp)
        (upd_role st r (mk_role_state (vc_inc r (rs_vc (es_roles st r))) (rs_cp_queue (es_roles st r)) (rs_cp_pending (es_roles st r))
          kept_q (rs_wgmma_pending_smem (es_roles st r)) (rs_wgmma_pending_regs (es_roles st r)) (rs_wgmma_touched_regs (es_roles st r))
          (rs_bulk_queue (es_roles st r)) (rs_bulk_pending (es_roles st r))))).
    { unfold epoch_step in Hs1; destruct (act_wf st a); [|discriminate]; unfold a in Hs1; cbn [epoch_step_core] in Hs1.
      rewrite Hfn, Hsk in Hs1; cbn [map concat] in Hs1; rewrite app_nil_r in Hs1.
      replace (vc_inc r (rs_vc (es_roles st r)) r) with (S (own_epoch st r)) in Hs1 by (unfold vc_inc, own_epoch; rewrite Nat.eqb_refl; reflexivity).
      injection Hs1 as <-; reflexivity. }
    set (st1_0 := upd_role st r (mk_role_state (vc_inc r (rs_vc (es_roles st r))) (rs_cp_queue (es_roles st r)) (rs_cp_pending (es_roles st r))
                    kept_q (rs_wgmma_pending_smem (es_roles st r)) (rs_wgmma_pending_regs (es_roles st r)) (rs_wgmma_touched_regs (es_roles st r))
                    (rs_bulk_queue (es_roles st r)) (rs_bulk_pending (es_roles st r)))) in *.
    destruct (Hfl (wg_smem_slots grp) st1_0 (S (own_epoch st r)) Hgrp) as (F1 & F2 & F3 & F4 & F5 & F6 & F7).
    exists [(a, cluster_act_phase st a)], st1, (set_prog p r tail).
    split_and; try assumption; try reflexivity.
    - apply cksched_one; [exact Hrd | exact Hs1 | reflexivity].
    - rewrite Hstep, F1; reflexivity.
    - rewrite Hstep, F2; reflexivity.
    - rewrite Hstep, F4; reflexivity.
    - intros q0 Hq0; rewrite Hstep, F3; unfold st1_0, upd_role; cbn [es_roles]; rewrite (proj2 (Nat.eqb_neq _ _) Hq0); reflexivity.
    - unfold own_epoch; rewrite Hstep, F3; unfold st1_0, upd_role, vc_inc; cbn [es_roles]; rewrite Nat.eqb_refl; cbn [rs_vc]; rewrite Nat.eqb_refl; reflexivity.
    - rewrite Hstep, F3; unfold st1_0, upd_role; cbn [es_roles]; rewrite Nat.eqb_refl; reflexivity.
    - rewrite Hstep, F3; unfold st1_0, upd_role; cbn [es_roles]; rewrite Nat.eqb_refl; reflexivity.
    - rewrite Hstep, F3; unfold st1_0, upd_role; cbn [es_roles]; rewrite Nat.eqb_refl; reflexivity.
    - rewrite Hstep, F3; unfold st1_0, upd_role; cbn [es_roles]; rewrite Nat.eqb_refl; reflexivity.
    - intro y; rewrite Hstep, F5; reflexivity.
    - intros y Hy; rewrite Hstep, F6; [reflexivity | exact Hy].
    - intros y rr re Hin; rewrite Hstep in Hin; destruct (F7 y rr re Hin) as [Ho | [-> ->]];
        [left; exact Ho | right; split; [reflexivity|]; unfold own_epoch; rewrite Hstep, F3; unfold st1_0, upd_role, vc_inc; cbn [es_roles]; rewrite Nat.eqb_refl; cbn [rs_vc]; rewrite Nat.eqb_refl; reflexivity].
  Qed.

  (** Single arrival step ([ActMbarArrive r m 1 false] or [ActMbarArriveWarps r m]),
      handling both non-completing and phase-completing arrivals cleanly! *)
  Lemma cksched_arrive_one : forall r m (is_warps : bool) st ks p tail mb0,
    let a := if is_warps then ActMbarArriveWarps r m else ActMbarArrive r m 1 false in
    let delta := if is_warps then 4 else 128 in
    cld_inv cp P st p ->
    ks_ok st ks ->
    es_role_threads st = cld_threads ->
    knows_mbar ks (kn_all ks r) m = true ->
    es_mbars st m = Some mb0 ->
    mb_phase mb0 <= count_of (kn_all ks r) (FPhase m) ->
    mb_pending_tx mb0 = 0 -> mb_issued_tmas mb0 = 0 -> mb_completed_tmas mb0 = 0 -> mb_phase_slots mb0 = [] ->
    mb_arrived mb0 + delta <= mb_init_arrivals mb0 ->
    p r = a :: tail ->
    exists tr st' ks' p',
      cksched st ks p tr st' ks' p' /\
      cld_inv cp P st' p' /\
      ks_ok st' ks' /\
      (forall q0, p' q0 = set_prog p r tail q0) /\
      es_n_roles st' = es_n_roles st /\
      es_role_threads st' = es_role_threads st /\
      es_slots st' = es_slots st /\
      same_queues st st' /\
      (forall q0, q0 <> role_env st -> own_epoch st' q0 = own_epoch st q0) /\
      own_epoch st (role_env st) <= own_epoch st' (role_env st) /\
      (forall m', m' <> m -> es_mbars st' m' = es_mbars st m') /\
      kn_all ks' = kn_all ks /\ kn_lead ks' = kn_lead ks /\ kn_fence ks' = kn_fence ks /\
      kn_px ks' = kn_px ks /\ kn_init ks' = kn_init ks /\ kn_rf ks' = kn_rf ks /\
      (forall m', m' <> m -> kn_now ks' m' = kn_now ks m' /\ kn_done ks' m' = kn_done ks m') /\
      (if mb_arrived mb0 + delta =? mb_init_arrivals mb0 then
         own_epoch st' (role_env st) = S (own_epoch st (role_env st)) /\
         (exists mb', es_mbars st' m = Some mb' /\
           mb_init_arrivals mb' = mb_init_arrivals mb0 /\ mb_phase mb' = S (mb_phase mb0) /\
           mb_arrived mb' = 0 /\ mb_pending_tx mb' = 0 /\ mb_issued_tmas mb' = 0 /\
           mb_completed_tmas mb' = 0 /\ mb_phase_slots mb' = []) /\
         kn_done ks' m = learn (FPhase m) (S (mb_phase mb0)) (know_join (role_gives st ks r) (kn_now ks m)) /\
         kn_env ks' = (S (own_epoch st (role_env st)), (m, S (mb_phase mb0))) :: kn_env ks
       else
         own_epoch st' (role_env st) = own_epoch st (role_env st) /\
         (exists mb', es_mbars st' m = Some mb' /\
           mb_init_arrivals mb' = mb_init_arrivals mb0 /\ mb_phase mb' = mb_phase mb0 /\
           mb_arrived mb' = mb_arrived mb0 + delta /\ mb_pending_tx mb' = 0 /\ mb_issued_tmas mb' = 0 /\
           mb_completed_tmas mb' = 0 /\ mb_phase_slots mb' = []) /\
         kn_done ks' m = kn_done ks m /\
         kn_now ks' m = know_join (role_gives st ks r) (kn_now ks m) /\
         kn_env ks' = kn_env ks).
  Proof.
    intros r m is_warps st ks p tail mb0 a delta Hinv Hks Hrt Hkm Emb Hph Htx Hiss Hcmp Hps Hle Hpr.
    assert (Hact : act_role a = Some r) by (unfold a; destruct is_warps; reflexivity).
    assert (Hntw : match a with ActMbarTryWait _ _ _ _ => False | _ => True end) by (unfold a; destruct is_warps; exact I).
    assert (Hrd : cluster_ready st p a (set_prog p r tail)) by (eapply CReadyRole; [exact Hpr | exact Hact]).
    destruct (cld_step_preserves cp P Hwf Hpok st p a _ Hinv Hrd) as [Hne Hnext].
    destruct (non_trywait_step_some st a Hntw Hne) as [st1 Hs1].
    specialize (Hnext st1 Hs1).
    assert (Hph_eq : count_of (kn_all ks r) (FPhase m) = mb_phase mb0).
    { destruct Hks as (Hall & _); pose proof (know_le_count _ _ (FPhase m) (Hall r)) as Hub;
        cbn [cur_bound] in Hub; unfold phase_of in Hub; rewrite Emb in Hub; lia. }
    assert (Hnm : cluster_needs_met st ks a = true).
    { unfold a; destruct is_warps; unfold cluster_needs_met, needs_met, phase_of; rewrite Emb, Hkm, Hph_eq, Nat.eqb_refl; reflexivity. }
    set (ks1 := cluster_teach_mc st st1 ks a).
    assert (Hks1 : ks_ok st1 ks1) by (exact (ks_ok_step st a st1 ks Hs1 Hks)).
    assert (Hsq : same_queues st st1) by (eapply step_same_queues; [| exact Hs1]; unfold a; destruct is_warps; exact I).
    set (mb1 := mk_mbar_record (mb_init_arrivals mb0) (mb_init_role mb0) (mb_init_vc mb0) (mb_fenced_init mb0)
                  (mb_phase mb0) (mb_arrived mb0 + delta) 0 0 0 (vc_join (mb_phase_vc mb0) (rs_vc (es_roles st r))) [] (mb_completed_vcs mb0)).
    assert (Hstep : st1 = mbar_maybe_complete st m mb1).
    { unfold epoch_step in Hs1; destruct (act_wf st a); [|discriminate]; unfold a in Hs1;
        destruct is_warps; cbn [epoch_step_core] in Hs1; rewrite Emb, Hrt in Hs1; unfold cld_threads in Hs1;
        cbn [Nat.mul Nat.div] in Hs1; (destruct (_ && _ && _); [|discriminate]); injection Hs1 as <-;
        unfold mb1, delta; rewrite Htx, Hiss, Hcmp, Hps; reflexivity. }
    assert (Hks1_eq : ks1 = close_phase st st1 m (set_kn ks (kn_all ks) (kn_lead ks) (upd (kn_now ks) m (know_join (role_gives st ks r) (kn_now ks m))))).
    { unfold ks1, a; destruct is_warps; reflexivity. }
    exists [(a, cluster_act_phase st a)], st1, ks1, (set_prog p r tail).
    destruct (Nat.eqb_spec (mb_arrived mb0 + delta) (mb_init_arrivals mb0)) as [Hcomp | Hncomp].
    - (* Completing arrival! *)
      assert (Hst1_eq : st1 = upd_mbar (upd_role st (role_env st) (set_role_vc (es_roles st (role_env st))
                                (vc_set (role_env st) (S (rs_vc (es_roles st (role_env st)) (role_env st))) (rs_vc (es_roles st (role_env st)))))) m
                                (mk_mbar_record (mb_init_arrivals mb1) (mb_init_role mb1) (mb_init_vc mb1) (mb_fenced_init mb1)
                                  (S (mb_phase mb1)) 0 0 0 0 vc_empty []
                                  (fun p' => if p' =? mb_phase mb1 then Some (vc_set (role_env st) (S (rs_vc (es_roles st (role_env st)) (role_env st))) (mb_phase_vc mb1))
                                             else mb_completed_vcs mb1 p'))).
      { rewrite Hstep; unfold mbar_maybe_complete; unfold mb1; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas mb_phase_slots];
          rewrite Hcomp, !Nat.eqb_refl; reflexivity. }
      assert (Hph_s : phase_of st m = mb_phase mb0) by (unfold phase_of; rewrite Emb; reflexivity).
      assert (Hph_s1 : phase_of st1 m = S (mb_phase mb0)) by (unfold phase_of; rewrite Hst1_eq; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; reflexivity).
      assert (Hown_e : own_epoch st1 (role_env st) = S (own_epoch st (role_env st))).
      { unfold own_epoch; rewrite Hst1_eq; unfold upd_mbar, upd_role, set_role_vc, vc_set; cbn [es_roles]; rewrite Nat.eqb_refl; cbn [rs_vc]; rewrite Nat.eqb_refl; reflexivity. }
      assert (Hks1_c : ks1 = mk_kstate (kn_all ks) (kn_lead ks) (kn_fence ks)
                               (upd (upd (kn_now ks) m (know_join (role_gives st ks r) (kn_now ks m))) m [])
                               (upd (kn_done ks) m (learn (FPhase m) (S (mb_phase mb0)) (know_join (role_gives st ks r) (kn_now ks m))))
                               ((S (own_epoch st (role_env st)), (m, S (mb_phase mb0))) :: kn_env ks)
                               (kn_px ks) (kn_init ks) (kn_rf ks)).
      { rewrite Hks1_eq; unfold close_phase; rewrite Hph_s, Hph_s1, (proj2 (Nat.eqb_neq (mb_phase mb0) (S (mb_phase mb0))) ltac:(lia));
          cbn [set_kn kn_all kn_lead kn_fence kn_now kn_done kn_env kn_px kn_init kn_rf]; unfold upd; rewrite Nat.eqb_refl;
          replace (role_env st1) with (role_env st) by (unfold role_env; rewrite Hst1_eq; reflexivity); rewrite Hown_e; reflexivity. }
      split_and; try assumption; try reflexivity;
        try (rewrite Hst1_eq; reflexivity); try (rewrite Hks1_c; reflexivity); try lia.
      + apply cksched_one; [exact Hrd | exact Hs1 | exact Hnm].
      + intros q0 Hq0; unfold own_epoch; rewrite Hst1_eq; unfold upd_mbar, upd_role; cbn [es_roles]; rewrite (proj2 (Nat.eqb_neq _ _) Hq0); reflexivity.
      + intros m' Hm'; rewrite Hst1_eq; cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq _ _) Hm'); reflexivity.
      + intros m' Hm'; rewrite Hks1_c; cbn [kn_now kn_done]; unfold upd; rewrite (proj2 (Nat.eqb_neq _ _) Hm'); split; reflexivity.
      + eexists; rewrite Hst1_eq; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; split_and; reflexivity.
      + rewrite Hks1_c; cbn [kn_done]; unfold upd; rewrite Nat.eqb_refl; reflexivity.
    - (* Non-completing arrival! *)
      assert (Hst1_eq : st1 = upd_mbar st m mb1).
      { rewrite Hstep; unfold mbar_maybe_complete; unfold mb1; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas];
          rewrite (proj2 (Nat.eqb_neq _ _) Hncomp); reflexivity. }
      assert (Hks1_nc : ks1 = set_kn ks (kn_all ks) (kn_lead ks) (upd (kn_now ks) m (know_join (role_gives st ks r) (kn_now ks m)))).
      { rewrite Hks1_eq; unfold close_phase, phase_of; rewrite Hst1_eq, Emb; cbn [es_mbars upd_mbar mb_phase]; rewrite !Nat.eqb_refl; reflexivity. }
      split_and; try assumption; try reflexivity;
        try (rewrite Hst1_eq; reflexivity); try (rewrite Hks1_nc; reflexivity); try lia.
      + apply cksched_one; [exact Hrd | exact Hs1 | exact Hnm].
      + intros m' Hm'; rewrite Hst1_eq; cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq _ _) Hm'); reflexivity.
      + intros m' Hm'; rewrite Hks1_nc; cbn [set_kn kn_now kn_done]; unfold upd; rewrite (proj2 (Nat.eqb_neq _ _) Hm'); split; reflexivity.
      + eexists; rewrite Hst1_eq; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; split_and; reflexivity.
      + rewrite Hks1_nc; cbn [set_kn kn_now]; unfold upd; rewrite Nat.eqb_refl; reflexivity.
  Qed.

  (** Unified invariant parameterized by [(g_f, g_e, q_stages)] so both [keep = 1] and [keep = 0]
      consumer releases share one single lemma! *)
  Record gen_k_inv (g_f g_e : nat) (q_stages : list nat) (clean : nat -> nat -> slot_id -> bool)
      (st : epoch_state) (ks : kstate) : Prop := {
    gk_ks_ok : ks_ok st ks;
    gk_meta : es_n_roles st = 2 * n /\ es_role_threads st = cld_threads;
    gk_env_bound : forall e v, In (e, v) (kn_env ks) -> e <= own_epoch st env_r;
    gk_inits : cld_mbar_inits_ok cp ks;
    gk_all_mbar : forall r, r < 2 * n -> all_mbars_known cp ks (kn_all ks r) /\ all_mbars_known cp ks (kn_lead ks r);
    gk_full_ph : forall k0 s0, k0 < 2 -> s0 < R ->
      exists mb, es_mbars st (cld_mfull cp k0 s0) = Some mb /\
        mb_init_arrivals mb = 1 /\
        mb_phase mb = rev_of R g_f s0 /\
        mb_arrived mb = 0 /\ mb_pending_tx mb = 0 /\ mb_issued_tmas mb = 0 /\
        mb_completed_tmas mb = 0 /\ mb_phase_slots mb = [] /\
        (forall p', rev_of R g_f s0 = S p' ->
          S p' <= count_of (kn_done ks (cld_mfull cp k0 s0)) (FPhase (cld_mfull cp k0 s0)) /\
          p' <= count_of (kn_done ks (cld_mfull cp k0 s0)) (FPhase (cld_mempty cp k0 s0)) /\
          p' <= count_of (kn_done ks (cld_mfull cp k0 s0)) (FPhase (cld_mempty cp (1 - k0) s0)));
    gk_empty_ph : forall k0 s0, k0 < 2 -> s0 < R ->
      let pe := rev_of R g_e s0 in
      exists mb, es_mbars st (cld_mempty cp k0 s0) = Some mb /\
        mb_init_arrivals mb = cld_empty_arrivals cp /\
        mb_phase mb = pe /\
        mb_arrived mb = 0 /\ mb_pending_tx mb = 0 /\ mb_issued_tmas mb = 0 /\
        mb_completed_tmas mb = 0 /\ mb_phase_slots mb = [] /\
        (forall p', pe = S p' ->
          S p' <= count_of (kn_done ks (cld_mempty cp k0 s0)) (FPhase (cld_mempty cp k0 s0)) /\
          S p' <= count_of (kn_done ks (cld_mempty cp k0 s0)) (FPhase (cld_mfull cp k0 s0)) /\
          S p' <= count_of (kn_done ks (cld_mempty cp k0 s0)) (FPhase (cld_mfull cp (1 - k0) s0)) /\
          (forall x, In x (cld_stage_slots cp k0 s0) ->
            knows_readers st (kn_done ks (cld_mempty cp k0 s0)) (cld_slot cp k0 x) = true) /\
          (forall x, In x (cld_stage_slots cp (1 - k0) s0) ->
            knows_readers st (kn_done ks (cld_mempty cp k0 s0)) (cld_slot cp (1 - k0) x) = true));
    gk_prod_know : forall k0 s0, k0 < 2 -> s0 < R ->
      rev_of R g_f s0 <= S (count_of (kn_lead ks (cld_prod cp k0)) (FPhase (cld_mempty cp k0 s0)));
    gk_cons_know : forall k0 c0 s0, k0 < 2 -> c0 < cld_n_cons cp -> s0 < R ->
      let pf := rev_of R g_f s0 in
      pf <= count_of (kn_all ks (cld_role cp k0 c0)) (FPhase (cld_mfull cp k0 s0)) /\
      (forall p', pf = S p' ->
        p' <= count_of (kn_all ks (cld_role cp k0 c0)) (FPhase (cld_mempty cp k0 s0)) /\
        p' <= count_of (kn_all ks (cld_role cp k0 c0)) (FPhase (cld_mempty cp (1 - k0) s0)));
    gk_stage : stage_env_ok cp g_f st ks;
    gk_queues : forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp ->
      let rs := es_roles st (cld_role cp k0 c0) in
      rs_wgmma_pending_smem rs = [] /\
      rs_bulk_pending rs = [] /\
      rs_bulk_queue rs = [] /\
      Forall2 (fun grp stg =>
        Forall (fun y => exists x, In x (cld_stage_slots cp k0 stg) /\ y = cld_slot cp k0 x) (wg_smem_slots grp))
        (rs_wgmma_queue rs) q_stages;
    gk_priv_owner : forall k0 c0 x, k0 < 2 -> c0 < cld_n_cons cp ->
      (In x (cld_bulk_slots cp c0) \/ In x (cld_carry_slots cp c0)) ->
      let r := cld_role cp k0 c0 in
      let sl := es_slots st (cld_slot cp k0 x) in
      (match sl_writer sl with None => True | Some (q, e) => q = r /\ e <= own_epoch st r end) /\
      (forall q e, In (q, e) (sl_readers sl) -> q = r /\ e <= own_epoch st r);
    gk_bulk_clean : forall k0 c0 x, k0 < 2 -> c0 < cld_n_cons cp -> In x (cld_bulk_slots cp c0) ->
      knows_writer st ks (kn_all ks (cld_role cp k0 c0)) (cld_slot cp k0 x) = true /\
      knows_readers st (kn_all ks (cld_role cp k0 c0)) (cld_slot cp k0 x) = true;
    gk_carry_clean : forall k0 c0 x, k0 < 2 -> c0 < cld_n_cons cp -> In x (cld_carry_slots cp c0) ->
      clean k0 c0 x = true ->
      knows_writer st ks (kn_all ks (cld_role cp k0 c0)) (cld_slot cp k0 x) = true /\
      knows_readers st (kn_all ks (cld_role cp k0 c0)) (cld_slot cp k0 x) = true
  }.

  Lemma gen_k_inv_to_lock : forall g (dr : bool) clean st ks,
    gen_k_inv g (if dr then g else g - 1) (if dr then [] else [(g - 1) mod R]) clean st ks ->
    lock_k_inv cp g dr clean st ks.
  Proof.
    intros g dr clean st ks H; constructor;
      try exact (gk_ks_ok _ _ _ _ _ _ H); try exact (gk_meta _ _ _ _ _ _ H);
      try exact (gk_env_bound _ _ _ _ _ _ H); try exact (gk_inits _ _ _ _ _ _ H);
      try exact (gk_all_mbar _ _ _ _ _ _ H); try exact (gk_full_ph _ _ _ _ _ _ H);
      try exact (gk_empty_ph _ _ _ _ _ _ H); try exact (gk_prod_know _ _ _ _ _ _ H);
      try exact (gk_cons_know _ _ _ _ _ _ H); try exact (gk_stage _ _ _ _ _ _ H);
      try exact (gk_priv_owner _ _ _ _ _ _ H); try exact (gk_bulk_clean _ _ _ _ _ _ H);
      try exact (gk_carry_clean _ _ _ _ _ _ H).
    intros k0 c0 Hk0 Hc0; destruct (gk_queues _ _ _ _ _ _ H k0 c0 Hk0 Hc0) as (Q1 & Q2 & Q3 & Q4);
      split_and; try assumption; destruct dr;
      [inversion Q4; reflexivity
      |inversion Q4 as [|grp stg qrest srest Hg Hrest]; subst; inversion Hrest; subst; exists grp; split; [reflexivity | exact Hg]].
  Qed.

  (** Run all consumers' compute parts ([pre .. mid]) from [mid_k_inv g dr clean] to [gen_k_inv (S g) g_e q_stages' clean]. *)
  Lemma cksched_cons_compute_all : forall t ck clean st ks p tail_c,
    t < T -> ck < C ->
    let g := t * C + ck in
    let dr := (ck =? 0) in
    let s := g mod R in
    let q := g / R in
    cld_inv cp P st p ->
    mid_k_inv cp g dr clean st ks ->
    (forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp ->
      p (cld_role cp k0 c0) =
        cldp_cons_chunk_pre P k0 c0 t ck ++
        [ActMbarTryWait (cld_role cp k0 c0) (cld_mfull cp k0 s) (Nat.odd q) false; ActWgmmaFence (cld_role cp k0 c0)] ++
        cldp_cons_chunk_iss P k0 c0 t ck ++ [ActWgmmaCommit (cld_role cp k0 c0)] ++
        cldp_cons_chunk_mid P k0 c0 t ck ++ tail_c k0 c0) ->
    exists tr st' ks' p',
      cksched st ks p tr st' ks' p' /\
      cld_inv cp P st' p' /\
      gen_k_inv (S g) (if dr then g else g - 1) ((if dr then [] else [(g - 1) mod R]) ++ [s]) clean st' ks' /\
      (forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp -> p' (cld_role cp k0 c0) = tail_c k0 c0) /\
      (forall r0, (forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp -> r0 <> cld_role cp k0 c0) -> p' r0 = p r0).
  Proof.
    intros t ck clean st ks p tail_c Ht Hck g dr s q Hinv Hmk Hpc.
    pose proof (cld_pos cp P Hwf Hpok) as (Hn & HS & HM & HB & HR & HC & Hclo & Hchi).
    assert (Hs : s < R) by (unfold s; apply Nat.mod_upper_bound; lia).
    assert (Hrev_g : rev_of (cld_R cp) g s = q) by (unfold s, q, R; exact (rev_of_at_mod cp P g)).
    assert (Hrev_S : rev_of (cld_R cp) (S g) s = S q) by (unfold s, q, R; rewrite (rev_of_step_same cp P Hwf g), (rev_of_at_mod cp P g); reflexivity).
    (* Helper: run one consumer (k0, c0) preserving the state invariants, advancing cons_know and wgmma_queue for (k0, c0) *)
    assert (Hstep_c : forall k0 c0 stx ksx px,
      k0 < 2 -> c0 < cld_n_cons cp ->
      let r := cld_role cp k0 c0 in
      cld_inv cp P stx px ->
      ks_ok stx ksx ->
      es_n_roles stx = 2 * n ->
      es_role_threads stx = cld_threads ->
      all_mbars_known cp ksx (kn_all ksx r) ->
      es_mbars stx = es_mbars st ->
      (forall y, sl_writer (es_slots stx y) = sl_writer (es_slots st y) /\
                 sl_readers (es_slots stx y) = sl_readers (es_slots st y)) ->
      kn_done ksx = kn_done ks ->
      kn_env ksx = kn_env ks ->
      kn_init ksx = kn_init ks ->
      kn_rf ksx = kn_rf ks ->
      q <= count_of (kn_all ksx r) (FPhase (cld_mfull cp k0 s)) ->
      rs_wgmma_pending_smem (es_roles stx r) = [] ->
      px r = cldp_cons_chunk_pre P k0 c0 t ck ++
             [ActMbarTryWait r (cld_mfull cp k0 s) (Nat.odd q) false; ActWgmmaFence r] ++
             cldp_cons_chunk_iss P k0 c0 t ck ++ [ActWgmmaCommit r] ++
             cldp_cons_chunk_mid P k0 c0 t ck ++ tail_c k0 c0 ->
      exists trx stx' ksx' px',
        cksched stx ksx px trx stx' ksx' px' /\
        cld_inv cp P stx' px' /\
        ks_ok stx' ksx' /\
        (forall q0, px' q0 = set_prog px r (tail_c k0 c0) q0) /\
        es_n_roles stx' = es_n_roles stx /\
        es_role_threads stx' = es_role_threads stx /\
        es_mbars stx' = es_mbars stx /\
        (forall q0, q0 <> r -> own_epoch stx' q0 = own_epoch stx q0) /\
        own_epoch stx r <= own_epoch stx' r /\
        (forall y, sl_writer (es_slots stx' y) = sl_writer (es_slots stx y) /\
                   sl_readers (es_slots stx' y) = sl_readers (es_slots stx y)) /\
        (forall q0, q0 <> r ->
          rs_wgmma_queue (es_roles stx' q0) = rs_wgmma_queue (es_roles stx q0) /\
          rs_wgmma_pending_smem (es_roles stx' q0) = rs_wgmma_pending_smem (es_roles stx q0) /\
          rs_bulk_queue (es_roles stx' q0) = rs_bulk_queue (es_roles stx q0) /\
          rs_bulk_pending (es_roles stx' q0) = rs_bulk_pending (es_roles stx q0)) /\
        rs_wgmma_pending_smem (es_roles stx' r) = [] /\
        rs_bulk_queue (es_roles stx' r) = rs_bulk_queue (es_roles stx r) /\
        rs_bulk_pending (es_roles stx' r) = rs_bulk_pending (es_roles stx r) /\
        (exists grp, rs_wgmma_queue (es_roles stx' r) = rs_wgmma_queue (es_roles stx r) ++ [grp] /\
          Forall (fun y => exists x, In x (cld_stage_slots cp k0 s) /\ y = cld_slot cp k0 x) (wg_smem_slots grp)) /\
        kn_fence ksx' = kn_fence ksx /\ kn_now ksx' = kn_now ksx /\ kn_done ksx' = kn_done ksx /\
        kn_env ksx' = kn_env ksx /\ kn_px ksx' = kn_px ksx /\ kn_init ksx' = kn_init ksx /\ kn_rf ksx' = kn_rf ksx /\
        (forall q0, q0 <> r -> kn_all ksx' q0 = kn_all ksx q0 /\ kn_lead ksx' q0 = kn_lead ksx q0) /\
        (forall f, count_of (kn_all ksx r) f <= count_of (kn_all ksx' r) f /\
                   count_of (kn_lead ksx r) f <= count_of (kn_lead ksx' r) f) /\
        S q <= count_of (kn_all ksx' r) (FPhase (cld_mfull cp k0 s)) /\
        q <= count_of (kn_all ksx' r) (FPhase (cld_mempty cp k0 s)) /\
        q <= count_of (kn_all ksx' r) (FPhase (cld_mempty cp (1 - k0) s))).
    { intros k0 c0 stx ksx px Hk0 Hc0 r Hinvx Hksx Hnrx Hrtx Hmbx Hmb_eq Hsl_eq Hd_eq He_eq Hi_eq Hrf_eq Hkq Hpend Hprx.
      destruct (mk_full_ph _ _ _ _ _ _ Hmk k0 s Hk0 Hs) as (mbf & Embf & _ & Eph & _ & _ & _ & _ & _ & Hdf).
      rewrite Hrev_S in Eph, Hdf; destruct (Hdf q eq_refl) as (D1 & D2 & D3).
      eapply cksched_cons_compute_one; try exact Hk0; try exact Hc0; try exact Ht; try exact Hck; try assumption.
      - exists mbf; rewrite Hmb_eq, Hd_eq; split_and; assumption.
      - intros x Hx; pose proof (mk_stage _ _ _ _ _ _ Hmk k0 s x Hk0 Hs Hx) as [_ Hstgx];
          rewrite Hrev_S in Hstgx; destruct (proj1 Hstgx) as (e & Hw & Hf);
          exists e; rewrite (proj1 (Hsl_eq _)), He_eq; split; assumption. }
    (* Run all consumers in list order: [(0,0); ..; (1, n_cons-1)] using induction over a list of (k0, c0) *)
    assert (Hrun_list : forall (done todo : list (nat * nat)) stx ksx px,
      NoDup (done ++ todo) ->
      Forall (fun '(k0, c0) => k0 < 2 /\ c0 < cld_n_cons cp) (done ++ todo) ->
      cld_inv cp P stx px ->
      ks_ok stx ksx ->
      es_n_roles stx = 2 * n ->
      es_role_threads stx = cld_threads ->
      (forall r0, r0 < 2 * n -> all_mbars_known cp ksx (kn_all ksx r0) /\ all_mbars_known cp ksx (kn_lead ksx r0)) ->
      es_mbars stx = es_mbars st ->
      (forall y, sl_writer (es_slots stx y) = sl_writer (es_slots st y) /\
                 sl_readers (es_slots stx y) = sl_readers (es_slots st y)) ->
      (forall q0, own_epoch st q0 <= own_epoch stx q0) ->
      own_epoch stx env_r = own_epoch st env_r ->
      kn_done ksx = kn_done ks -> kn_env ksx = kn_env ks -> kn_init ksx = kn_init ks -> kn_rf ksx = kn_rf ks ->
      (forall k0, k0 < 2 -> kn_lead ksx (cld_prod cp k0) = kn_lead ks (cld_prod cp k0)) ->
      (forall q0 f, count_of (kn_all ks q0) f <= count_of (kn_all ksx q0) f) ->
      (forall k0 c0, In (k0, c0) todo ->
        px (cld_role cp k0 c0) =
          cldp_cons_chunk_pre P k0 c0 t ck ++
          [ActMbarTryWait (cld_role cp k0 c0) (cld_mfull cp k0 s) (Nat.odd q) false; ActWgmmaFence (cld_role cp k0 c0)] ++
          cldp_cons_chunk_iss P k0 c0 t ck ++ [ActWgmmaCommit (cld_role cp k0 c0)] ++
          cldp_cons_chunk_mid P k0 c0 t ck ++ tail_c k0 c0 /\
        rs_wgmma_pending_smem (es_roles stx (cld_role cp k0 c0)) = [] /\
        rs_bulk_pending (es_roles stx (cld_role cp k0 c0)) = [] /\
        rs_bulk_queue (es_roles stx (cld_role cp k0 c0)) = [] /\
        Forall2 (fun grp stg => Forall (fun y => exists x, In x (cld_stage_slots cp k0 stg) /\ y = cld_slot cp k0 x) (wg_smem_slots grp))
          (rs_wgmma_queue (es_roles stx (cld_role cp k0 c0))) (if dr then [] else [(g - 1) mod R])) ->
      (forall k0 c0, In (k0, c0) done ->
        px (cld_role cp k0 c0) = tail_c k0 c0 /\
        rs_wgmma_pending_smem (es_roles stx (cld_role cp k0 c0)) = [] /\
        rs_bulk_pending (es_roles stx (cld_role cp k0 c0)) = [] /\
        rs_bulk_queue (es_roles stx (cld_role cp k0 c0)) = [] /\
        Forall2 (fun grp stg => Forall (fun y => exists x, In x (cld_stage_slots cp k0 stg) /\ y = cld_slot cp k0 x) (wg_smem_slots grp))
          (rs_wgmma_queue (es_roles stx (cld_role cp k0 c0))) ((if dr then [] else [(g - 1) mod R]) ++ [s]) /\
        S q <= count_of (kn_all ksx (cld_role cp k0 c0)) (FPhase (cld_mfull cp k0 s)) /\
        q <= count_of (kn_all ksx (cld_role cp k0 c0)) (FPhase (cld_mempty cp k0 s)) /\
        q <= count_of (kn_all ksx (cld_role cp k0 c0)) (FPhase (cld_mempty cp (1 - k0) s))) ->
      (forall r0, (forall k0 c0, In (k0, c0) done -> r0 <> cld_role cp k0 c0) -> px r0 = p r0) ->
      exists trx stx' ksx' px',
        cksched stx ksx px trx stx' ksx' px' /\
        cld_inv cp P stx' px' /\
        ks_ok stx' ksx' /\
        es_n_roles stx' = 2 * n /\ es_role_threads stx' = cld_threads /\
        (forall r0, r0 < 2 * n -> all_mbars_known cp ksx' (kn_all ksx' r0) /\ all_mbars_known cp ksx' (kn_lead ksx' r0)) /\
        es_mbars stx' = es_mbars st /\
        (forall y, sl_writer (es_slots stx' y) = sl_writer (es_slots st y) /\
                   sl_readers (es_slots stx' y) = sl_readers (es_slots st y)) /\
        (forall q0, own_epoch st q0 <= own_epoch stx' q0) /\
        own_epoch stx' env_r = own_epoch st env_r /\
        kn_done ksx' = kn_done ks /\ kn_env ksx' = kn_env ks /\ kn_init ksx' = kn_init ks /\ kn_rf ksx' = kn_rf ks /\
        (forall k0, k0 < 2 -> kn_lead ksx' (cld_prod cp k0) = kn_lead ks (cld_prod cp k0)) /\
        (forall q0 f, count_of (kn_all ks q0) f <= count_of (kn_all ksx' q0) f) /\
        (forall k0 c0, In (k0, c0) (done ++ todo) ->
          px' (cld_role cp k0 c0) = tail_c k0 c0 /\
          rs_wgmma_pending_smem (es_roles stx' (cld_role cp k0 c0)) = [] /\
          rs_bulk_pending (es_roles stx' (cld_role cp k0 c0)) = [] /\
          rs_bulk_queue (es_roles stx' (cld_role cp k0 c0)) = [] /\
          Forall2 (fun grp stg => Forall (fun y => exists x, In x (cld_stage_slots cp k0 stg) /\ y = cld_slot cp k0 x) (wg_smem_slots grp))
            (rs_wgmma_queue (es_roles stx' (cld_role cp k0 c0))) ((if dr then [] else [(g - 1) mod R]) ++ [s]) /\
          S q <= count_of (kn_all ksx' (cld_role cp k0 c0)) (FPhase (cld_mfull cp k0 s)) /\
          q <= count_of (kn_all ksx' (cld_role cp k0 c0)) (FPhase (cld_mempty cp k0 s)) /\
          q <= count_of (kn_all ksx' (cld_role cp k0 c0)) (FPhase (cld_mempty cp (1 - k0) s))) /\
        (forall r0, (forall k0 c0, In (k0, c0) (done ++ todo) -> r0 <> cld_role cp k0 c0) -> px' r0 = p r0)).
    { intros done todo; revert done; induction todo as [|[k0 c0] rest IH]; intros done stx ksx px Hnd Hfa Hinvx Hksx Hnrx Hrtx Hmbx Hmb_eq Hsl_eq Hownx Henvx Hd_eq He_eq Hi_eq Hrf_eq Hpl_eq Hka_le Htodo Hdone Hoth.
      - rewrite app_nil_r in *; exists [], stx, ksx, px; split_and; try apply CksNil; assumption.
      - assert (Hbounds : k0 < 2 /\ c0 < cld_n_cons cp)
          by (eapply (proj1 (Forall_forall _ _) Hfa (k0, c0)); apply in_or_app; right; left; reflexivity).
        destruct Hbounds as [Hk0 Hc0].
        assert (Hr_lt : cld_role cp k0 c0 < 2 * n) by (unfold cld_role, n, cld_n_roles_cta; destruct k0 as [|[|?]]; lia).
        destruct (Htodo k0 c0 (or_introl eq_refl)) as (Hp_kc & Hpend_kc & Hbp_kc & Hbq_kc & Hwq_kc).
        assert (Hkq : q <= count_of (kn_all ksx (cld_role cp k0 c0)) (FPhase (cld_mfull cp k0 s))).
        { eapply Nat.le_trans; [|apply Hka_le]; pose proof (proj1 (mk_cons_know _ _ _ _ _ _ Hmk k0 c0 s Hk0 Hc0 Hs)); rewrite Hrev_g in H; exact H. }
        destruct (Hstep_c k0 c0 stx ksx px Hk0 Hc0 Hinvx Hksx Hnrx Hrtx (proj1 (Hmbx _ Hr_lt)) Hmb_eq Hsl_eq Hd_eq He_eq Hi_eq Hrf_eq Hkq Hpend_kc Hp_kc)
          as (tr1 & st1 & ks1 & p1 & Hck1 & Hinv1 & Hks1 & Hp1 & N1 & N2 & N3 & Nown_o & Nown_r & Nsl & Nqo & Npend1 & Nbq1 & Nbp1 & (grp & Nwq1 & Hgrp) & Kf1 & Kn1 & Kd1 & Ke1 & Kpx1 & Ki1 & Krf1 & Kalo & Kalm & K1f & K1el & K1ep).
        assert (Hrole_inj : forall k1 c1, k1 < 2 -> c1 < cld_n_cons cp -> cld_role cp k1 c1 = cld_role cp k0 c0 -> (k1, c1) = (k0, c0))
          by (intros k1 c1 Hk1 Hc1 Heq; unfold cld_role, cld_n_roles_cta in Heq; destruct k1 as [|[|?]]; destruct k0 as [|[|?]]; try lia; f_equal; lia).
        assert (Hnd' : NoDup ((done ++ [(k0, c0)]) ++ rest)) by (rewrite <- app_assoc; exact Hnd).
        assert (Hfa' : Forall (fun '(k1, c1) => k1 < 2 /\ c1 < cld_n_cons cp) ((done ++ [(k0, c0)]) ++ rest)) by (rewrite <- app_assoc; exact Hfa).
        assert (Hmb1 : forall r0, r0 < 2 * n -> all_mbars_known cp ks1 (kn_all ks1 r0) /\ all_mbars_known cp ks1 (kn_lead ks1 r0)).
        { intros r0 Hr0; destruct (Hmbx r0 Hr0) as [Ha Hl]; destruct (Nat.eqb_spec r0 (cld_role cp k0 c0)) as [-> | Hne];
            [split; [eapply (all_mbars_known_mono cp ksx ks1 (kn_all ksx (cld_role cp k0 c0))); [intros ? ? _ _; rewrite Ki1; split; reflexivity | intro f; apply Kalm | exact Ha]
                    |eapply (all_mbars_known_mono cp ksx ks1 (kn_lead ksx (cld_role cp k0 c0))); [intros ? ? _ _; rewrite Ki1; split; reflexivity | intro f; apply Kalm | exact Hl]]
            |destruct (Kalo r0 Hne) as [Ea El]; rewrite Ea, El;
             split; [eapply (all_mbars_known_mono cp ksx ks1 (kn_all ksx r0)); [intros ? ? _ _; rewrite Ki1; split; reflexivity | intro; lia | exact Ha]
                    |eapply (all_mbars_known_mono cp ksx ks1 (kn_lead ksx r0)); [intros ? ? _ _; rewrite Ki1; split; reflexivity | intro; lia | exact Hl]]]. }
        assert (Hsl1 : forall y, sl_writer (es_slots st1 y) = sl_writer (es_slots st y) /\ sl_readers (es_slots st1 y) = sl_readers (es_slots st y))
          by (intro y; destruct (Nsl y) as [X1 X2]; destruct (Hsl_eq y) as [Y1 Y2]; split; congruence).
        assert (Hown1 : forall q0, own_epoch st q0 <= own_epoch st1 q0)
          by (intro q0; destruct (Nat.eqb_spec q0 (cld_role cp k0 c0)) as [-> | Hne]; [pose proof (Hownx (cld_role cp k0 c0)); lia | rewrite Nown_o by exact Hne; apply Hownx]).
        assert (Henv1 : own_epoch st1 env_r = own_epoch st env_r)
          by (rewrite Nown_o; [exact Henvx | unfold env_r, cld_role, n, cld_n_roles_cta; destruct k0 as [|[|?]]; lia]).
        assert (Hpl1 : forall k1, k1 < 2 -> kn_lead ks1 (cld_prod cp k1) = kn_lead ks (cld_prod cp k1))
          by (intros k1 Hk1; rewrite (proj2 (Kalo (cld_prod cp k1) ltac:(unfold cld_prod, cld_role, cld_n_roles_cta; destruct k1 as [|[|?]]; destruct k0 as [|[|?]]; lia))); apply Hpl_eq; exact Hk1).
        assert (Hka1 : forall q0 f, count_of (kn_all ks q0) f <= count_of (kn_all ks1 q0) f).
        { intros q0 f; destruct (Nat.eqb_spec q0 (cld_role cp k0 c0)) as [-> | Hne];
            [eapply Nat.le_trans; [apply Hka_le | apply Kalm] | rewrite (proj1 (Kalo q0 Hne)); apply Hka_le]. }
        assert (Hne_rest : forall k1 c1, In (k1, c1) rest -> cld_role cp k1 c1 <> cld_role cp k0 c0).
        { intros k1 c1 Hin Heq; assert (Hb : k1 < 2 /\ c1 < cld_n_cons cp) by (eapply (proj1 (Forall_forall _ _) Hfa (k1, c1)); apply in_or_app; right; right; exact Hin).
          apply Hrole_inj in Heq as Heqp; try tauto; inversion Heqp; subst k1 c1.
          apply NoDup_remove_2 in Hnd; apply Hnd; apply in_or_app; right; exact Hin. }
        assert (Hne_done : forall k1 c1, In (k1, c1) done -> cld_role cp k1 c1 <> cld_role cp k0 c0).
        { intros k1 c1 Hin Heq; assert (Hb : k1 < 2 /\ c1 < cld_n_cons cp) by (eapply (proj1 (Forall_forall _ _) Hfa (k1, c1)); apply in_or_app; left; exact Hin).
          apply Hrole_inj in Heq as Heqp; try tauto; inversion Heqp; subst k1 c1.
          apply NoDup_remove_2 in Hnd; apply Hnd; apply in_or_app; left; exact Hin. }
        assert (Htodo1 : forall k1 c1, In (k1, c1) rest ->
          p1 (cld_role cp k1 c1) = cldp_cons_chunk_pre P k1 c1 t ck ++ [ActMbarTryWait (cld_role cp k1 c1) (cld_mfull cp k1 s) (Nat.odd q) false; ActWgmmaFence (cld_role cp k1 c1)] ++
            cldp_cons_chunk_iss P k1 c1 t ck ++ [ActWgmmaCommit (cld_role cp k1 c1)] ++ cldp_cons_chunk_mid P k1 c1 t ck ++ tail_c k1 c1 /\
          rs_wgmma_pending_smem (es_roles st1 (cld_role cp k1 c1)) = [] /\
          rs_bulk_pending (es_roles st1 (cld_role cp k1 c1)) = [] /\
          rs_bulk_queue (es_roles st1 (cld_role cp k1 c1)) = [] /\
          Forall2 (fun grp0 stg => Forall (fun y => exists x, In x (cld_stage_slots cp k1 stg) /\ y = cld_slot cp k1 x) (wg_smem_slots grp0))
            (rs_wgmma_queue (es_roles st1 (cld_role cp k1 c1))) (if dr then [] else [(g - 1) mod R])).
        { intros k1 c1 Hin; pose proof (Hne_rest k1 c1 Hin) as Hne;
            destruct (Htodo k1 c1 (or_intror Hin)) as (X1 & X2 & X3 & X4 & X5);
            destruct (Nqo _ Hne) as (Q1 & Q2 & Q3 & Q4);
            rewrite Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hne), Q1, Q2, Q3, Q4; split_and; assumption. }
        assert (Hdone1 : forall k1 c1, In (k1, c1) (done ++ [(k0, c0)]) ->
          p1 (cld_role cp k1 c1) = tail_c k1 c1 /\
          rs_wgmma_pending_smem (es_roles st1 (cld_role cp k1 c1)) = [] /\
          rs_bulk_pending (es_roles st1 (cld_role cp k1 c1)) = [] /\
          rs_bulk_queue (es_roles st1 (cld_role cp k1 c1)) = [] /\
          Forall2 (fun grp0 stg => Forall (fun y => exists x, In x (cld_stage_slots cp k1 stg) /\ y = cld_slot cp k1 x) (wg_smem_slots grp0))
            (rs_wgmma_queue (es_roles st1 (cld_role cp k1 c1))) ((if dr then [] else [(g - 1) mod R]) ++ [s]) /\
          S q <= count_of (kn_all ks1 (cld_role cp k1 c1)) (FPhase (cld_mfull cp k1 s)) /\
          q <= count_of (kn_all ks1 (cld_role cp k1 c1)) (FPhase (cld_mempty cp k1 s)) /\
          q <= count_of (kn_all ks1 (cld_role cp k1 c1)) (FPhase (cld_mempty cp (1 - k1) s))).
        { intros k1 c1 Hin; apply in_app_iff in Hin as [Hin | [Heq | []]].
          - pose proof (Hne_done k1 c1 Hin) as Hne; destruct (Hdone k1 c1 Hin) as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8);
              destruct (Nqo _ Hne) as (Q1 & Q2 & Q3 & Q4);
              rewrite Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hne), Q1, Q2, Q3, Q4, (proj1 (Kalo _ Hne)); split_and; assumption.
          - inversion Heq; subst k1 c1; rewrite Hp1; unfold set_prog; rewrite Nat.eqb_refl; split_and; try assumption; try congruence.
            rewrite Nwq1; apply Forall2_app; [exact Hwq_kc | constructor; [exact Hgrp | constructor]]. }
        assert (Hoth1 : forall r0, (forall k1 c1, In (k1, c1) (done ++ [(k0, c0)]) -> r0 <> cld_role cp k1 c1) -> p1 r0 = p r0).
        { intros r0 Hr0; rewrite Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hr0 k0 c0 (in_or_app done [(k0, c0)] (k0, c0) (or_intror (or_introl eq_refl)))));
            apply Hoth; intros k1 c1 Hin; apply Hr0; apply in_or_app; left; exact Hin. }
        destruct (IH (done ++ [(k0, c0)]) st1 ks1 p1 Hnd' Hfa' Hinv1 Hks1 (eq_trans N1 Hnrx) (eq_trans N2 Hrtx) Hmb1
                    (eq_trans N3 Hmb_eq) Hsl1 Hown1 Henv1 (eq_trans Kd1 Hd_eq) (eq_trans Ke1 He_eq) (eq_trans Ki1 Hi_eq) (eq_trans Krf1 Hrf_eq)
                    Hpl1 Hka1 Htodo1 Hdone1 Hoth1)
          as (tr2 & st2 & ks2 & p2 & Hck2 & Hinv2 & Hks2 & Rnr & Rrt & Rmb & Rmbe & Rsl & Rown & Renv & Rd & Re & Ri & Rrf & Rpl & Rka & Rall & Roth).
        exists (tr1 ++ tr2), st2, ks2, p2; split_and; try assumption.
        + eapply cksched_trans; [exact Hck1 | exact Hck2].
        + intros k1 c1 Hin; apply Rall; rewrite <- app_assoc; exact Hin.
        + intros r0 Hr0; apply Roth; intros k1 c1 Hin; apply Hr0; rewrite <- app_assoc in Hin; exact Hin. }
    (* Instantiate Hrun_list with done = [], todo = all (k0, c0) *)
    set (all_c := map (fun c0 => (0, c0)) (seq 0 (cld_n_cons cp)) ++ map (fun c0 => (1, c0)) (seq 0 (cld_n_cons cp))).
    assert (Hall_in : forall k0 c0, In (k0, c0) all_c <-> k0 < 2 /\ c0 < cld_n_cons cp).
    { intros k0 c0; unfold all_c; rewrite in_app_iff, !in_map_iff; split.
      - intros [(c1 & Heq & Hin) | (c1 & Heq & Hin)]; inversion Heq; subst; apply in_seq in Hin; lia.
      - intros [Hk0 Hc0]; destruct k0 as [|[|?]]; [left | right | lia]; exists c0; (split; [reflexivity | apply in_seq; lia]). }
    assert (Hnd_all : NoDup all_c).
    { pose proof (cld_Hcons_lo cp Hwf); pose proof (cld_Hcons_hi cp Hwf); unfold all_c; destruct (cld_n_cons cp) as [|[|[|?]]]; try lia; cbn [seq map app];
        repeat constructor; intro Hin; cbn [In] in Hin; intuition discriminate. }
    assert (Hfa_all : Forall (fun '(k0, c0) => k0 < 2 /\ c0 < cld_n_cons cp) all_c)
      by (apply Forall_forall; intros [k0 c0] Hin; apply Hall_in; exact Hin).
    assert (Htodo0 : forall k0 c0, In (k0, c0) all_c ->
      p (cld_role cp k0 c0) = cldp_cons_chunk_pre P k0 c0 t ck ++
        [ActMbarTryWait (cld_role cp k0 c0) (cld_mfull cp k0 s) (Nat.odd q) false; ActWgmmaFence (cld_role cp k0 c0)] ++
        cldp_cons_chunk_iss P k0 c0 t ck ++ [ActWgmmaCommit (cld_role cp k0 c0)] ++
        cldp_cons_chunk_mid P k0 c0 t ck ++ tail_c k0 c0 /\
      rs_wgmma_pending_smem (es_roles st (cld_role cp k0 c0)) = [] /\
      rs_bulk_pending (es_roles st (cld_role cp k0 c0)) = [] /\
      rs_bulk_queue (es_roles st (cld_role cp k0 c0)) = [] /\
      Forall2 (fun grp stg => Forall (fun y => exists x, In x (cld_stage_slots cp k0 stg) /\ y = cld_slot cp k0 x) (wg_smem_slots grp))
        (rs_wgmma_queue (es_roles st (cld_role cp k0 c0))) (if dr then [] else [(g - 1) mod R])).
    { intros k0 c0 Hin; destruct (proj1 (Hall_in k0 c0) Hin) as [Hk0 Hc0].
      destruct (mk_queues _ _ _ _ _ _ Hmk k0 c0 Hk0 Hc0) as (Q1 & Q2 & Q3 & Q4).
      split_and; try assumption; [apply Hpc; assumption|].
      destruct dr; [rewrite Q4; constructor | destruct Q4 as (grp & Hge & Hgf); rewrite Hge; constructor; [exact Hgf | constructor]]. }
    destruct (Hrun_list [] all_c st ks p Hnd_all Hfa_all Hinv (mk_ks_ok _ _ _ _ _ _ Hmk)
                (proj1 (mk_meta _ _ _ _ _ _ Hmk)) (proj2 (mk_meta _ _ _ _ _ _ Hmk))
                (mk_all_mbar _ _ _ _ _ _ Hmk) eq_refl (fun y => conj eq_refl eq_refl) (fun _ => Nat.le_refl _)
                eq_refl eq_refl eq_refl eq_refl eq_refl (fun _ _ => eq_refl) (fun _ _ => Nat.le_refl _)
                Htodo0 (fun _ _ Hin => match Hin with end) (fun _ _ => eq_refl))
      as (tr & st' & ks' & p' & Hck_all & Hinv' & Hks' & Rnr & Rrt & Rmb & Rmbe & Rsl & Rown & Renv & Rd & Re & Ri & Rrf & Rpl & Rka & Rall & Roth).
    exists tr, st', ks', p'; split_and; try assumption.
    - constructor; try exact Hks'; try (split; assumption).
      + intros e v Hin; rewrite Re in Hin; rewrite Renv; exact (mk_env_bound _ _ _ _ _ _ Hmk e v Hin).
      + unfold cld_mbar_inits_ok; rewrite Ri; exact (mk_inits _ _ _ _ _ _ Hmk).
      + exact Rmb.
      + intros k0 s0 Hk0 Hs0; rewrite Rmbe, Rd; exact (mk_full_ph _ _ _ _ _ _ Hmk k0 s0 Hk0 Hs0).
      + intros k0 s0 Hk0 Hs0; destruct (mk_empty_ph _ _ _ _ _ _ Hmk k0 s0 Hk0 Hs0) as (mb & Emb & M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8);
          exists mb; rewrite Rmbe, Rd; split_and; try assumption; intros p0 Ep0; destruct (M8 p0 Ep0) as (X1 & X2 & X3 & X4 & X5);
          split_and; try assumption; intros x Hx; unfold knows_readers; rewrite (proj2 (Rsl _)); [apply X4 | apply X5]; exact Hx.
      + intros k0 s0 Hk0 Hs0; rewrite (Rpl k0 Hk0); exact (mk_prod_know _ _ _ _ _ _ Hmk k0 s0 Hk0 Hs0).
      + intros k0 c0 s0 Hk0 Hc0 Hs0; destruct (Nat.eqb_spec s0 s) as [-> | Hnes].
        * unfold R; rewrite Hrev_S; destruct (Rall k0 c0 (proj2 (Hall_in k0 c0) (conj Hk0 Hc0))) as (_ & _ & _ & _ & _ & C1 & C2 & C3);
            split; [exact C1 | intros p0 Hp0; injection Hp0 as <-; split; assumption].
        * unfold R; rewrite (rev_of_step_other cp P Hwf g s0 Hs0 Hnes); fold R; destruct (mk_cons_know _ _ _ _ _ _ Hmk k0 c0 s0 Hk0 Hc0 Hs0) as [C1 C2];
            split; [eapply Nat.le_trans; [exact C1 | apply Rka]
                   |intros p0 Hp0; destruct (C2 p0 Hp0) as [D1 D2]; split; (eapply Nat.le_trans; [|apply Rka]); assumption].
      + intros k0 s0 x Hk0 Hs0 Hx; cbv zeta; destruct (mk_stage _ _ _ _ _ _ Hmk k0 s0 x Hk0 Hs0 Hx) as [Hrf_s Hrest];
          destruct (Rsl (cld_slot cp k0 x)) as [Sw Sr]; rewrite Rrf; split; [exact Hrf_s|];
          destruct (rev_of (cld_R cp) (S g) s0) as [|p0]; [rewrite Sw, Sr; exact Hrest|]; destruct Hrest as [(e & Hw & Hf) Hrd];
          split; [exists e; rewrite Sw, Re; split; assumption
                 |intros rr re Hin; rewrite Sr in Hin; destruct (Hrd rr re Hin) as (c0 & Hc0 & -> & Hle); exists c0; split_and; try assumption; try reflexivity; pose proof (Rown (cld_role cp k0 c0)); lia].
      + intros k0 c0 Hk0 Hc0; destruct (Rall k0 c0 (proj2 (Hall_in k0 c0) (conj Hk0 Hc0))) as (_ & Q1 & Q2 & Q3 & Q4 & _); split_and; assumption.
      + intros k0 c0 x Hk0 Hc0 Hx; cbv zeta; destruct (mk_priv_owner _ _ _ _ _ _ Hmk k0 c0 x Hk0 Hc0 Hx) as [Pw Pr];
          destruct (Rsl (cld_slot cp k0 x)) as [Sw Sr]; rewrite Sw, Sr; split;
          [destruct (sl_writer (es_slots st (cld_slot cp k0 x))) as [[q0 e0]|]; [destruct Pw as [-> Hle]; split; [reflexivity | pose proof (Rown (cld_role cp k0 c0)); lia] | exact I]
          |intros q0 e0 Hin; destruct (Pr q0 e0 Hin) as [-> Hle]; split; [reflexivity | pose proof (Rown (cld_role cp k0 c0)); lia]].
      + intros k0 c0 x Hk0 Hc0 Hx; destruct (mk_bulk_clean _ _ _ _ _ _ Hmk k0 c0 x Hk0 Hc0 Hx) as [Hw Hr];
          destruct (Rsl (cld_slot cp k0 x)) as [Sw Sr]; split;
          [unfold knows_writer, role_env in *; rewrite Rnr, Sw, Re; rewrite (proj1 (mk_meta _ _ _ _ _ _ Hmk)) in Hw;
           destruct (sl_writer (es_slots st (cld_slot cp k0 x))) as [[q0 e0]|]; [|reflexivity];
           fold n in Hw;
           destruct (q0 =? 2 * n); [destruct (find (fun z => fst z =? e0) (kn_env ks)) as [[? [m0 ph0]]|]; [eapply knows_mono; [apply Rka | exact Hw] | discriminate]
                                   |eapply knows_mono; [apply Rka | exact Hw]]
          |unfold knows_readers; rewrite Sr; eapply (knows_readers_mono st); [apply Rka | exact Hr]].
      + intros k0 c0 x Hk0 Hc0 Hx Hcl; destruct (mk_carry_clean _ _ _ _ _ _ Hmk k0 c0 x Hk0 Hc0 Hx Hcl) as [Hw Hr];
          destruct (Rsl (cld_slot cp k0 x)) as [Sw Sr]; split;
          [unfold knows_writer, role_env in *; rewrite Rnr, Sw, Re; rewrite (proj1 (mk_meta _ _ _ _ _ _ Hmk)) in Hw;
           destruct (sl_writer (es_slots st (cld_slot cp k0 x))) as [[q0 e0]|]; [|reflexivity];
           fold n in Hw;
           destruct (q0 =? 2 * n); [destruct (find (fun z => fst z =? e0) (kn_env ks)) as [[? [m0 ph0]]|]; [eapply knows_mono; [apply Rka | exact Hw] | discriminate]
                                   |eapply knows_mono; [apply Rka | exact Hw]]
          |unfold knows_readers; rewrite Sr; eapply (knows_readers_mono st); [apply Rka | exact Hr]].
    - intros k0 c0 Hk0 Hc0; exact (proj1 (Rall k0 c0 (proj2 (Hall_in k0 c0) (conj Hk0 Hc0)))).
    - intros r0 Hr0; apply Roth; intros k0 c0 Hin; destruct (proj1 (Hall_in k0 c0) Hin) as [Hk0 Hc0]; exact (Hr0 k0 c0 Hk0 Hc0).
  Qed.

  (** ** 6. Consumer Release (Unified for [keep = 1] and [keep = 0]) & Full Chunk *)

  Lemma cksched_arrive_pair_nc : forall k0 c0 s_rel arr0 arr1 E pe st ks p tail,
    k0 < 2 -> c0 < cld_n_cons cp -> s_rel < R ->
    cld_inv cp P st p ->
    ks_ok st ks ->
    es_n_roles st = 2 * n ->
    es_role_threads st = cld_threads ->
    knows_mbar ks (kn_all ks (cld_role cp k0 c0)) (cld_mempty cp k0 s_rel) = true ->
    knows_mbar ks (kn_all ks (cld_role cp k0 c0)) (cld_mempty cp (1 - k0) s_rel) = true ->
    pe <= count_of (kn_all ks (cld_role cp k0 c0)) (FPhase (cld_mempty cp k0 s_rel)) ->
    pe <= count_of (kn_all ks (cld_role cp k0 c0)) (FPhase (cld_mempty cp (1 - k0) s_rel)) ->
    (exists mb0, es_mbars st (cld_mempty cp 0 s_rel) = Some mb0 /\
      mb_init_arrivals mb0 = E /\ mb_phase mb0 = pe /\ mb_arrived mb0 = arr0 /\
      mb_pending_tx mb0 = 0 /\ mb_issued_tmas mb0 = 0 /\ mb_completed_tmas mb0 = 0 /\ mb_phase_slots mb0 = []) ->
    (exists mb1, es_mbars st (cld_mempty cp 1 s_rel) = Some mb1 /\
      mb_init_arrivals mb1 = E /\ mb_phase mb1 = pe /\ mb_arrived mb1 = arr1 /\
      mb_pending_tx mb1 = 0 /\ mb_issued_tmas mb1 = 0 /\ mb_completed_tmas mb1 = 0 /\ mb_phase_slots mb1 = []) ->
    (if k0 =? 0 then arr0 + 128 < E /\ arr1 + 4 < E else arr1 + 128 < E /\ arr0 + 4 < E) ->
    p (cld_role cp k0 c0) = cld_cons_release_acts cp k0 c0 s_rel ++ tail ->
    let arr0' := arr0 + (if k0 =? 0 then 128 else 4) in
    let arr1' := arr1 + (if k0 =? 0 then 4 else 128) in
    exists tr st' ks' p',
      cksched st ks p tr st' ks' p' /\
      cld_inv cp P st' p' /\
      ks_ok st' ks' /\
      (forall q0, p' q0 = set_prog p (cld_role cp k0 c0) tail q0) /\
      es_n_roles st' = 2 * n /\
      es_role_threads st' = cld_threads /\
      es_slots st' = es_slots st /\
      same_queues st st' /\
      (forall q0, own_epoch st' q0 = own_epoch st q0) /\
      (forall m', m' <> cld_mempty cp 0 s_rel -> m' <> cld_mempty cp 1 s_rel -> es_mbars st' m' = es_mbars st m') /\
      (exists mb0', es_mbars st' (cld_mempty cp 0 s_rel) = Some mb0' /\
        mb_init_arrivals mb0' = E /\ mb_phase mb0' = pe /\ mb_arrived mb0' = arr0' /\
        mb_pending_tx mb0' = 0 /\ mb_issued_tmas mb0' = 0 /\ mb_completed_tmas mb0' = 0 /\ mb_phase_slots mb0' = []) /\
      (exists mb1', es_mbars st' (cld_mempty cp 1 s_rel) = Some mb1' /\
        mb_init_arrivals mb1' = E /\ mb_phase mb1' = pe /\ mb_arrived mb1' = arr1' /\
        mb_pending_tx mb1' = 0 /\ mb_issued_tmas mb1' = 0 /\ mb_completed_tmas mb1' = 0 /\ mb_phase_slots mb1' = []) /\
      kn_all ks' = kn_all ks /\ kn_lead ks' = kn_lead ks /\ kn_fence ks' = kn_fence ks /\
      kn_env ks' = kn_env ks /\ kn_px ks' = kn_px ks /\ kn_init ks' = kn_init ks /\ kn_rf ks' = kn_rf ks /\
      (forall m', m' <> cld_mempty cp 0 s_rel -> m' <> cld_mempty cp 1 s_rel -> kn_now ks' m' = kn_now ks m' /\ kn_done ks' m' = kn_done ks m') /\
      kn_done ks' (cld_mempty cp 0 s_rel) = kn_done ks (cld_mempty cp 0 s_rel) /\
      kn_done ks' (cld_mempty cp 1 s_rel) = kn_done ks (cld_mempty cp 1 s_rel) /\
      (forall f, count_of (kn_now ks (cld_mempty cp 0 s_rel)) f <= count_of (kn_now ks' (cld_mempty cp 0 s_rel)) f) /\
      (forall f, count_of (kn_now ks (cld_mempty cp 1 s_rel)) f <= count_of (kn_now ks' (cld_mempty cp 1 s_rel)) f) /\
      (forall f, count_of (role_gives st ks (cld_role cp k0 c0)) f <= count_of (kn_now ks' (cld_mempty cp 0 s_rel)) f) /\
      (forall f, count_of (role_gives st ks (cld_role cp k0 c0)) f <= count_of (kn_now ks' (cld_mempty cp 1 s_rel)) f).
  Proof.
    intros k0 c0 s_rel arr0 arr1 E pe st ks p tail Hk0 Hc0 Hs Hinv Hks Hnr Hrt Hkm0 Hkm1 Hph0 Hph1
           (mb0 & Emb0 & E0 & P0 & A0 & Tx0 & I0 & C0 & Ps0)
           (mb1 & Emb1 & E1 & P1 & A1 & Tx1 & I1 & C1 & Ps1) Hlt Hpr.
    assert (Hne01 : cld_mempty cp 0 s_rel <> cld_mempty cp 1 s_rel).
    { unfold cld_mempty, cld_n_mbars_cta; pose proof (cld_HR cp Hwf); lia. }
    unfold cld_cons_release_acts in Hpr; cbn [app] in Hpr.
    destruct k0 as [|[|?]]; [| |lia]; cbn [Nat.sub Nat.eqb] in *.
    - (* k0 = 0 *)
      destruct Hlt as [Hlt0 Hlt1].
      destruct (cksched_arrive_one (cld_role cp 0 c0) (cld_mempty cp 0 s_rel) false st ks p
                  (ActMbarArriveWarps (cld_role cp 0 c0) (cld_mempty cp 1 s_rel) :: tail) mb0
                  Hinv Hks Hrt Hkm0 Emb0 ltac:(lia) Tx0 I0 C0 Ps0 ltac:(cbn; lia) Hpr)
        as (tr1 & st1 & ks1 & p1 & Hck1 & Hinv1 & Hks1 & Hp1 & Hnr1 & Hrt1 & Hsl1 & Hsq1 &
            Hown1 & _ & Hmb1 & Hka1 & Hkl1 & Hkf1 & Hpx1 & Hki1 & Hkr1 & Hkoth1 & Hres1).
      rewrite A0, E0 in Hres1; rewrite (proj2 (Nat.eqb_neq (arr0 + 128) E) ltac:(lia)) in Hres1.
      destruct Hres1 as (Henv1 & (mb0' & Emb0' & E0' & P0' & A0' & Tx0' & I0' & C0' & Ps0') & Hkd1 & Hkn1 & Hke1).
      assert (Hown_all1 : forall q0, own_epoch st1 q0 = own_epoch st q0).
      { intros q0; destruct (Nat.eqb_spec q0 (role_env st)) as [-> | Hne]; [exact Henv1 | apply Hown1; exact Hne]. }
      assert (Emb1_1 : es_mbars st1 (cld_mempty cp 1 s_rel) = Some mb1) by (rewrite Hmb1 by congruence; exact Emb1).
      assert (Hpr1 : p1 (cld_role cp 0 c0) = ActMbarArriveWarps (cld_role cp 0 c0) (cld_mempty cp 1 s_rel) :: tail).
      { rewrite Hp1; unfold set_prog; rewrite Nat.eqb_refl; reflexivity. }
      destruct (cksched_arrive_one (cld_role cp 0 c0) (cld_mempty cp 1 s_rel) true st1 ks1 p1 tail mb1
                  Hinv1 Hks1 ltac:(congruence) ltac:(unfold knows_mbar; rewrite Hka1, Hki1; exact Hkm1) Emb1_1
                  ltac:(rewrite Hka1; lia) Tx1 I1 C1 Ps1 ltac:(cbn; lia) Hpr1)
        as (tr2 & st2 & ks2 & p2 & Hck2 & Hinv2 & Hks2 & Hp2 & Hnr2 & Hrt2 & Hsl2 & Hsq2 &
            Hown2 & _ & Hmb2 & Hka2 & Hkl2 & Hkf2 & Hpx2 & Hki2 & Hkr2 & Hkoth2 & Hres2).
      rewrite A1, E1 in Hres2; rewrite (proj2 (Nat.eqb_neq (arr1 + 4) E) ltac:(lia)) in Hres2.
      destruct Hres2 as (Henv2 & (mb1' & Emb1' & E1' & P1' & A1' & Tx1' & I1' & C1' & Ps1') & Hkd2 & Hkn2 & Hke2).
      assert (Hown_all2 : forall q0, own_epoch st2 q0 = own_epoch st q0).
      { intros q0; destruct (Nat.eqb_spec q0 (role_env st1)) as [-> | Hne]; [rewrite Henv2; apply Hown_all1 | rewrite Hown2 by exact Hne; apply Hown_all1]. }
      assert (Hrg1 : role_gives st1 ks1 (cld_role cp 0 c0) = role_gives st ks (cld_role cp 0 c0)).
      { unfold role_gives; rewrite Hkl1, Hkf1, Hown_all1; reflexivity. }
      exists (tr1 ++ tr2), st2, ks2, p2; split_and; try assumption; try congruence.
      + eapply cksched_trans; [exact Hck1 | exact Hck2].
      + intros q0; rewrite Hp2; unfold set_prog; destruct (q0 =? cld_role cp 0 c0) eqn:Eq; [reflexivity | rewrite Hp1; unfold set_prog; rewrite Eq; reflexivity].
      + eapply same_queues_trans; [exact Hsq1 | exact Hsq2].
      + intros m' Hm0 Hm1; rewrite Hmb2 by exact Hm1; rewrite Hmb1 by exact Hm0; reflexivity.
      + exists mb0'; rewrite Hmb2 by exact Hne01; rewrite Emb0'; split_and; try assumption; try congruence.
      + exists mb1'; split_and; try assumption; try congruence.
      + intros m' Hm0 Hm1; destruct (Hkoth2 m' Hm1) as [N2 D2]; destruct (Hkoth1 m' Hm0) as [N1 D1]; split; congruence.
      + destruct (Hkoth2 _ Hne01) as [_ D2]; congruence.
      + destruct (Hkoth1 _ (not_eq_sym Hne01)) as [_ D1]; congruence.
      + intro f; destruct (Hkoth2 _ Hne01) as [N2 _]; rewrite N2, Hkn1; apply count_of_join_ge_r.
      + intro f; destruct (Hkoth1 _ (not_eq_sym Hne01)) as [N1 _]; rewrite Hkn2, N1; apply count_of_join_ge_r.
      + intro f; destruct (Hkoth2 _ Hne01) as [N2 _]; rewrite N2, Hkn1; apply count_of_join_ge_l.
      + intro f; rewrite Hkn2, Hrg1; apply count_of_join_ge_l.
    - (* k0 = 1 *)
      destruct Hlt as [Hlt1 Hlt0].
      destruct (cksched_arrive_one (cld_role cp 1 c0) (cld_mempty cp 1 s_rel) false st ks p
                  (ActMbarArriveWarps (cld_role cp 1 c0) (cld_mempty cp 0 s_rel) :: tail) mb1
                  Hinv Hks Hrt Hkm0 Emb1 ltac:(lia) Tx1 I1 C1 Ps1 ltac:(cbn; lia) Hpr)
        as (tr1 & st1 & ks1 & p1 & Hck1 & Hinv1 & Hks1 & Hp1 & Hnr1 & Hrt1 & Hsl1 & Hsq1 &
            Hown1 & _ & Hmb1 & Hka1 & Hkl1 & Hkf1 & Hpx1 & Hki1 & Hkr1 & Hkoth1 & Hres1).
      rewrite A1, E1 in Hres1; rewrite (proj2 (Nat.eqb_neq (arr1 + 128) E) ltac:(lia)) in Hres1.
      destruct Hres1 as (Henv1 & (mb1' & Emb1' & E1' & P1' & A1' & Tx1' & I1' & C1' & Ps1') & Hkd1 & Hkn1 & Hke1).
      assert (Hown_all1 : forall q0, own_epoch st1 q0 = own_epoch st q0).
      { intros q0; destruct (Nat.eqb_spec q0 (role_env st)) as [-> | Hne]; [exact Henv1 | apply Hown1; exact Hne]. }
      assert (Emb0_1 : es_mbars st1 (cld_mempty cp 0 s_rel) = Some mb0) by (rewrite Hmb1 by exact Hne01; exact Emb0).
      assert (Hpr1 : p1 (cld_role cp 1 c0) = ActMbarArriveWarps (cld_role cp 1 c0) (cld_mempty cp 0 s_rel) :: tail).
      { rewrite Hp1; unfold set_prog; rewrite Nat.eqb_refl; reflexivity. }
      destruct (cksched_arrive_one (cld_role cp 1 c0) (cld_mempty cp 0 s_rel) true st1 ks1 p1 tail mb0
                  Hinv1 Hks1 ltac:(congruence) ltac:(unfold knows_mbar; rewrite Hka1, Hki1; exact Hkm1) Emb0_1
                  ltac:(rewrite Hka1; lia) Tx0 I0 C0 Ps0 ltac:(cbn; lia) Hpr1)
        as (tr2 & st2 & ks2 & p2 & Hck2 & Hinv2 & Hks2 & Hp2 & Hnr2 & Hrt2 & Hsl2 & Hsq2 &
            Hown2 & _ & Hmb2 & Hka2 & Hkl2 & Hkf2 & Hpx2 & Hki2 & Hkr2 & Hkoth2 & Hres2).
      rewrite A0, E0 in Hres2; rewrite (proj2 (Nat.eqb_neq (arr0 + 4) E) ltac:(lia)) in Hres2.
      destruct Hres2 as (Henv2 & (mb0' & Emb0' & E0' & P0' & A0' & Tx0' & I0' & C0' & Ps0') & Hkd2 & Hkn2 & Hke2).
      assert (Hown_all2 : forall q0, own_epoch st2 q0 = own_epoch st q0).
      { intros q0; destruct (Nat.eqb_spec q0 (role_env st1)) as [-> | Hne]; [rewrite Henv2; apply Hown_all1 | rewrite Hown2 by exact Hne; apply Hown_all1]. }
      assert (Hrg1 : role_gives st1 ks1 (cld_role cp 1 c0) = role_gives st ks (cld_role cp 1 c0)).
      { unfold role_gives; rewrite Hkl1, Hkf1, Hown_all1; reflexivity. }
      exists (tr1 ++ tr2), st2, ks2, p2; split_and; try assumption; try congruence.
      + eapply cksched_trans; [exact Hck1 | exact Hck2].
      + intros q0; rewrite Hp2; unfold set_prog; destruct (q0 =? cld_role cp 1 c0) eqn:Eq; [reflexivity | rewrite Hp1; unfold set_prog; rewrite Eq; reflexivity].
      + eapply same_queues_trans; [exact Hsq1 | exact Hsq2].
      + intros m' Hm0 Hm1; rewrite Hmb2 by exact Hm0; rewrite Hmb1 by exact Hm1; reflexivity.
      + exists mb0'; split_and; try assumption; try congruence.
      + exists mb1'; rewrite Hmb2 by exact (not_eq_sym Hne01); rewrite Emb1'; split_and; try assumption; try congruence.
      + intros m' Hm0 Hm1; destruct (Hkoth2 m' Hm0) as [N2 D2]; destruct (Hkoth1 m' Hm1) as [N1 D1]; split; congruence.
      + destruct (Hkoth1 _ Hne01) as [_ D1]; congruence.
      + destruct (Hkoth2 _ (not_eq_sym Hne01)) as [_ D2]; congruence.
      + intro f; destruct (Hkoth1 _ Hne01) as [N1 _]; rewrite Hkn2, N1; apply count_of_join_ge_r.
      + intro f; destruct (Hkoth2 _ (not_eq_sym Hne01)) as [N2 _]; rewrite N2, Hkn1; apply count_of_join_ge_r.
      + intro f; rewrite Hkn2, Hrg1; apply count_of_join_ge_l.
      + intro f; destruct (Hkoth2 _ (not_eq_sym Hne01)) as [N2 _]; rewrite N2, Hkn1; apply count_of_join_ge_l.
  Qed.

  Lemma cksched_arrive_pair_comp : forall c0 s_rel arr0 arr1 E pe st ks p tail,
    c0 < cld_n_cons cp -> s_rel < R ->
    cld_inv cp P st p ->
    ks_ok st ks ->
    es_n_roles st = 2 * n ->
    es_role_threads st = cld_threads ->
    knows_mbar ks (kn_all ks (cld_role cp 1 c0)) (cld_mempty cp 1 s_rel) = true ->
    knows_mbar ks (kn_all ks (cld_role cp 1 c0)) (cld_mempty cp 0 s_rel) = true ->
    pe <= count_of (kn_all ks (cld_role cp 1 c0)) (FPhase (cld_mempty cp 1 s_rel)) ->
    pe <= count_of (kn_all ks (cld_role cp 1 c0)) (FPhase (cld_mempty cp 0 s_rel)) ->
    (exists mb0, es_mbars st (cld_mempty cp 0 s_rel) = Some mb0 /\
      mb_init_arrivals mb0 = E /\ mb_phase mb0 = pe /\ mb_arrived mb0 = arr0 /\
      mb_pending_tx mb0 = 0 /\ mb_issued_tmas mb0 = 0 /\ mb_completed_tmas mb0 = 0 /\ mb_phase_slots mb0 = []) ->
    (exists mb1, es_mbars st (cld_mempty cp 1 s_rel) = Some mb1 /\
      mb_init_arrivals mb1 = E /\ mb_phase mb1 = pe /\ mb_arrived mb1 = arr1 /\
      mb_pending_tx mb1 = 0 /\ mb_issued_tmas mb1 = 0 /\ mb_completed_tmas mb1 = 0 /\ mb_phase_slots mb1 = []) ->
    arr1 + 128 = E -> arr0 + 4 = E ->
    p (cld_role cp 1 c0) = cld_cons_release_acts cp 1 c0 s_rel ++ tail ->
    exists tr st' ks' p',
      cksched st ks p tr st' ks' p' /\
      cld_inv cp P st' p' /\
      ks_ok st' ks' /\
      (forall q0, p' q0 = set_prog p (cld_role cp 1 c0) tail q0) /\
      es_n_roles st' = 2 * n /\
      es_role_threads st' = cld_threads /\
      es_slots st' = es_slots st /\
      same_queues st st' /\
      (forall q0, q0 <> env_r -> own_epoch st' q0 = own_epoch st q0) /\
      own_epoch st' env_r = S (S (own_epoch st env_r)) /\
      (forall m', m' <> cld_mempty cp 0 s_rel -> m' <> cld_mempty cp 1 s_rel -> es_mbars st' m' = es_mbars st m') /\
      (exists mb0', es_mbars st' (cld_mempty cp 0 s_rel) = Some mb0' /\
        mb_init_arrivals mb0' = E /\ mb_phase mb0' = S pe /\ mb_arrived mb0' = 0 /\
        mb_pending_tx mb0' = 0 /\ mb_issued_tmas mb0' = 0 /\ mb_completed_tmas mb0' = 0 /\ mb_phase_slots mb0' = []) /\
      (exists mb1', es_mbars st' (cld_mempty cp 1 s_rel) = Some mb1' /\
        mb_init_arrivals mb1' = E /\ mb_phase mb1' = S pe /\ mb_arrived mb1' = 0 /\
        mb_pending_tx mb1' = 0 /\ mb_issued_tmas mb1' = 0 /\ mb_completed_tmas mb1' = 0 /\ mb_phase_slots mb1' = []) /\
      kn_all ks' = kn_all ks /\ kn_lead ks' = kn_lead ks /\ kn_fence ks' = kn_fence ks /\
      kn_px ks' = kn_px ks /\ kn_init ks' = kn_init ks /\ kn_rf ks' = kn_rf ks /\
      kn_env ks' = (S (S (own_epoch st env_r)), (cld_mempty cp 0 s_rel, S pe)) ::
                   (S (own_epoch st env_r), (cld_mempty cp 1 s_rel, S pe)) :: kn_env ks /\
      (forall m', m' <> cld_mempty cp 0 s_rel -> m' <> cld_mempty cp 1 s_rel -> kn_now ks' m' = kn_now ks m' /\ kn_done ks' m' = kn_done ks m') /\
      kn_done ks' (cld_mempty cp 0 s_rel) = learn (FPhase (cld_mempty cp 0 s_rel)) (S pe) (know_join (role_gives st ks (cld_role cp 1 c0)) (kn_now ks (cld_mempty cp 0 s_rel))) /\
      kn_done ks' (cld_mempty cp 1 s_rel) = learn (FPhase (cld_mempty cp 1 s_rel)) (S pe) (know_join (role_gives st ks (cld_role cp 1 c0)) (kn_now ks (cld_mempty cp 1 s_rel))).
  Proof.
    intros c0 s_rel arr0 arr1 E pe st ks p tail Hc0 Hs Hinv Hks Hnr Hrt Hkm1 Hkm0 Hph1 Hph0
           (mb0 & Emb0 & E0 & P0 & A0 & Tx0 & I0 & C0 & Ps0)
           (mb1 & Emb1 & E1 & P1 & A1 & Tx1 & I1 & C1 & Ps1) Hc1 Hc0' Hpr.
    assert (Hne01 : cld_mempty cp 0 s_rel <> cld_mempty cp 1 s_rel).
    { unfold cld_mempty, cld_n_mbars_cta; pose proof (cld_HR cp Hwf); lia. }
    assert (Henv_eq : role_env st = env_r) by (unfold role_env, env_r; exact Hnr).
    unfold cld_cons_release_acts in Hpr; cbn [Nat.sub app] in Hpr.
    destruct (cksched_arrive_one (cld_role cp 1 c0) (cld_mempty cp 1 s_rel) false st ks p
                (ActMbarArriveWarps (cld_role cp 1 c0) (cld_mempty cp 0 s_rel) :: tail) mb1
                Hinv Hks Hrt Hkm1 Emb1 ltac:(lia) Tx1 I1 C1 Ps1 ltac:(cbn; lia) Hpr)
      as (tr1 & st1 & ks1 & p1 & Hck1 & Hinv1 & Hks1 & Hp1 & Hnr1 & Hrt1 & Hsl1 & Hsq1 &
          Hown1 & _ & Hmb1 & Hka1 & Hkl1 & Hkf1 & Hpx1 & Hki1 & Hkr1 & Hkoth1 & Hres1).
    rewrite A1, E1 in Hres1; replace (arr1 + 128) with E in Hres1 by lia; rewrite Nat.eqb_refl in Hres1.
    destruct Hres1 as (Henv1 & (mb1' & Emb1' & E1' & P1' & A1' & Tx1' & I1' & C1' & Ps1') & Hkd1 & Hke1).
    assert (Henv_eq1 : role_env st1 = env_r) by (unfold role_env, env_r; congruence).
    assert (Emb0_1 : es_mbars st1 (cld_mempty cp 0 s_rel) = Some mb0) by (rewrite Hmb1 by exact Hne01; exact Emb0).
    assert (Hpr1 : p1 (cld_role cp 1 c0) = ActMbarArriveWarps (cld_role cp 1 c0) (cld_mempty cp 0 s_rel) :: tail).
    { rewrite Hp1; unfold set_prog; rewrite Nat.eqb_refl; reflexivity. }
    destruct (cksched_arrive_one (cld_role cp 1 c0) (cld_mempty cp 0 s_rel) true st1 ks1 p1 tail mb0
                Hinv1 Hks1 ltac:(congruence) ltac:(unfold knows_mbar; rewrite Hka1, Hki1; exact Hkm0) Emb0_1
                ltac:(rewrite Hka1; lia) Tx0 I0 C0 Ps0 ltac:(cbn; lia) Hpr1)
      as (tr2 & st2 & ks2 & p2 & Hck2 & Hinv2 & Hks2 & Hp2 & Hnr2 & Hrt2 & Hsl2 & Hsq2 &
          Hown2 & _ & Hmb2 & Hka2 & Hkl2 & Hkf2 & Hpx2 & Hki2 & Hkr2 & Hkoth2 & Hres2).
    rewrite A0, E0 in Hres2; replace (arr0 + 4) with E in Hres2 by lia; rewrite Nat.eqb_refl in Hres2.
    destruct Hres2 as (Henv2 & (mb0' & Emb0' & E0' & P0' & A0' & Tx0' & I0' & C0' & Ps0') & Hkd2 & Hke2).
    rewrite Henv_eq1 in Henv2, Hke2; rewrite Henv_eq in Henv1, Hke1.
    assert (Hne_r : cld_role cp 1 c0 <> env_r).
    { unfold cld_role, env_r, n, cld_n_roles_cta; nia. }
    assert (Hrg1 : role_gives st1 ks1 (cld_role cp 1 c0) = role_gives st ks (cld_role cp 1 c0)).
    { unfold role_gives; rewrite Hkl1, Hkf1, Hown1 by (rewrite Henv_eq; exact Hne_r); reflexivity. }
    exists (tr1 ++ tr2), st2, ks2, p2; split_and; try assumption; try congruence.
    - eapply cksched_trans; [exact Hck1 | exact Hck2].
    - intros q0; rewrite Hp2; unfold set_prog; destruct (q0 =? cld_role cp 1 c0) eqn:Eq; [reflexivity | rewrite Hp1; unfold set_prog; rewrite Eq; reflexivity].
    - eapply same_queues_trans; [exact Hsq1 | exact Hsq2].
    - intros q0 Hq0; rewrite Hown2 by (rewrite Henv_eq1; exact Hq0); apply Hown1; rewrite Henv_eq; exact Hq0.
    - intros m' Hm0 Hm1; rewrite Hmb2 by exact Hm0; rewrite Hmb1 by exact Hm1; reflexivity.
    - exists mb0'; split_and; try assumption; try congruence.
    - exists mb1'; rewrite Hmb2 by exact (not_eq_sym Hne01); rewrite Emb1'; split_and; try assumption; try congruence.
    - intros m' Hm0 Hm1; destruct (Hkoth2 m' Hm0) as [N2 D2]; destruct (Hkoth1 m' Hm1) as [N1 D1]; split; congruence.
    - rewrite Hkd2, P0, Hrg1, (proj1 (Hkoth1 _ Hne01)); reflexivity.
    - destruct (Hkoth2 _ (not_eq_sym Hne01)) as [_ D2]; rewrite D2, Hkd1, P1; reflexivity.
  Qed.

  Lemma cksched_cons_release_all : forall g_f g_e kept_stgs clean st ks p tail_c,
    let s_rel := g_e mod R in
    rev_of R g_f s_rel = S (rev_of R g_e s_rel) ->
    cld_inv cp P st p ->
    gen_k_inv g_f g_e (s_rel :: kept_stgs) clean st ks ->
    (forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp ->
      p (cld_role cp k0 c0) = ActWgmmaWait (cld_role cp k0 c0) (length kept_stgs) ::
                              cld_cons_release_acts cp k0 c0 s_rel ++ tail_c k0 c0) ->
    exists tr st' ks' p',
      cksched st ks p tr st' ks' p' /\
      cld_inv cp P st' p' /\
      gen_k_inv g_f (S g_e) kept_stgs clean st' ks' /\
      (forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp -> p' (cld_role cp k0 c0) = tail_c k0 c0) /\
      (forall r0, (forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp -> r0 <> cld_role cp k0 c0) -> p' r0 = p r0).
  Proof.
    intros g_f g_e kept_stgs clean st ks p tail_c s_rel Hgf_rel Hinv Hgk Hpc.
    assert (HR : 2 <= R) by (unfold R; exact (cld_HR cp Hwf)).
    assert (Hs : s_rel < R) by (unfold s_rel; apply Nat.mod_upper_bound; lia).
    set (pe := rev_of R g_e s_rel).
    (* Step 1: All consumers run ActWgmmaWait (length kept_stgs) *)
    assert (Hwait_list : forall done todo st0 ks0 p0,
      NoDup (done ++ todo) ->
      Forall (fun '(k0, c0) => k0 < 2 /\ c0 < cld_n_cons cp) todo ->
      cld_inv cp P st0 p0 -> ks_ok st0 ks0 ->
      es_n_roles st0 = 2 * n -> es_role_threads st0 = cld_threads ->
      (forall k0 c0, In (k0, c0) todo ->
        p0 (cld_role cp k0 c0) = ActWgmmaWait (cld_role cp k0 c0) (length kept_stgs) ::
                                 cld_cons_release_acts cp k0 c0 s_rel ++ tail_c k0 c0 /\
        rs_wgmma_pending_smem (es_roles st0 (cld_role cp k0 c0)) = [] /\
        rs_bulk_pending (es_roles st0 (cld_role cp k0 c0)) = [] /\
        rs_bulk_queue (es_roles st0 (cld_role cp k0 c0)) = [] /\
        Forall2 (fun grp stg => Forall (fun y => exists x, In x (cld_stage_slots cp k0 stg) /\ y = cld_slot cp k0 x) (wg_smem_slots grp))
          (rs_wgmma_queue (es_roles st0 (cld_role cp k0 c0))) (s_rel :: kept_stgs)) ->
      (forall k0 c0, In (k0, c0) done ->
        p0 (cld_role cp k0 c0) = cld_cons_release_acts cp k0 c0 s_rel ++ tail_c k0 c0 /\
        rs_wgmma_pending_smem (es_roles st0 (cld_role cp k0 c0)) = [] /\
        rs_bulk_pending (es_roles st0 (cld_role cp k0 c0)) = [] /\
        rs_bulk_queue (es_roles st0 (cld_role cp k0 c0)) = [] /\
        Forall2 (fun grp stg => Forall (fun y => exists x, In x (cld_stage_slots cp k0 stg) /\ y = cld_slot cp k0 x) (wg_smem_slots grp))
          (rs_wgmma_queue (es_roles st0 (cld_role cp k0 c0))) kept_stgs) ->
      exists tr st1 ks1 p1,
        cksched st0 ks0 p0 tr st1 ks1 p1 /\ cld_inv cp P st1 p1 /\ ks_ok st1 ks1 /\
        es_n_roles st1 = 2 * n /\ es_role_threads st1 = cld_threads /\
        es_mbars st1 = es_mbars st0 /\
        (forall y, sl_writer (es_slots st1 y) = sl_writer (es_slots st0 y)) /\
        (forall y, (forall k0 x, k0 < 2 -> In x (cld_stage_slots cp k0 s_rel) -> y <> cld_slot cp k0 x) -> es_slots st1 y = es_slots st0 y) /\
        (forall k0 x rr re, k0 < 2 -> In x (cld_stage_slots cp k0 s_rel) ->
          In (rr, re) (sl_readers (es_slots st1 (cld_slot cp k0 x))) ->
          In (rr, re) (sl_readers (es_slots st0 (cld_slot cp k0 x))) \/
          (exists c0, c0 < cld_n_cons cp /\ rr = cld_role cp k0 c0 /\ re <= own_epoch st1 rr)) /\
        (forall q0, own_epoch st0 q0 <= own_epoch st1 q0) /\ own_epoch st1 env_r = own_epoch st0 env_r /\
        ks1 = ks0 /\
        (forall k0 c0, In (k0, c0) (done ++ todo) ->
          p1 (cld_role cp k0 c0) = cld_cons_release_acts cp k0 c0 s_rel ++ tail_c k0 c0 /\
          rs_wgmma_pending_smem (es_roles st1 (cld_role cp k0 c0)) = [] /\
          rs_bulk_pending (es_roles st1 (cld_role cp k0 c0)) = [] /\
          rs_bulk_queue (es_roles st1 (cld_role cp k0 c0)) = [] /\
          Forall2 (fun grp stg => Forall (fun y => exists x, In x (cld_stage_slots cp k0 stg) /\ y = cld_slot cp k0 x) (wg_smem_slots grp))
            (rs_wgmma_queue (es_roles st1 (cld_role cp k0 c0))) kept_stgs) /\
        (forall r0, (forall k0 c0, In (k0, c0) (done ++ todo) -> r0 <> cld_role cp k0 c0) -> p1 r0 = p0 r0)).
    { intros done todo; revert done; induction todo as [|[k0 c0] rest IH]; intros done st0 ks0 p0 Hnd Hfa Hinv0 Hks0 Hnr0 Hrt0 Htodo Hdone.
      - exists [], st0, ks0, p0; split_and; try assumption; try reflexivity; try apply CksNil; try (intro; lia);
          try (intros; left; assumption);
          intros k0 c0 Hin; rewrite app_nil_r in Hin; exact (Hdone k0 c0 Hin).
      - inversion Hfa as [|? ? Hkc0 Hfa_rest]; subst; destruct Hkc0 as [Hk0 Hc0].
        destruct (Htodo k0 c0 (or_introl eq_refl)) as (Hp0 & Q1 & Q2 & Q3 & Q4).
        inversion Q4 as [|grp0 ? qrest0 ? Hg0 Hrest0 Hqe]; subst.
        destruct (cksched_wgmma_wait_one k0 c0 s_rel (length kept_stgs) grp0 qrest0 st0 ks0 p0
                    (cld_cons_release_acts cp k0 c0 s_rel ++ tail_c k0 c0)
                    Hk0 Hc0 Hs Hinv0 Hks0 (eq_sym Hqe) (Forall2_length Hrest0) Hg0 Hp0)
          as (tr1 & st1 & p1 & Hck1 & Hinv1 & Hks1 & Hp1 & Hnr1 & Hrt1 & Hmb1 &
              Hoth_r1 & Hown1 & Hq1 & Hqp1 & Hbq1 & Hbp1 & Hslw1 & Hslo1 & Hslr1).
        assert (Hne_pair : forall k1 c1, k1 < 2 -> c1 < cld_n_cons cp -> (k1, c1) <> (k0, c0) -> cld_role cp k1 c1 <> cld_role cp k0 c0).
        { intros k1 c1 Hk1 Hc1 Hne Heq; apply Hne; unfold cld_role, cld_n_roles_cta in Heq;
            assert (k1 = k0 /\ c1 = c0) by (destruct k1 as [|[|?]]; destruct k0 as [|[|?]]; lia); destruct H; subst; reflexivity. }
        assert (Hnd' : NoDup ((done ++ [(k0, c0)]) ++ rest)) by (rewrite <- app_assoc; exact Hnd).
        assert (Hne_in : forall k1 c1, In (k1, c1) done \/ In (k1, c1) rest -> (k1, c1) <> (k0, c0)).
        { intros k1 c1 [Hin | Hin] Heq; inversion Heq; subst; apply NoDup_remove_2 in Hnd; apply Hnd; rewrite in_app_iff; [left | right]; exact Hin. }
        assert (Htodo1 : forall k1 c1, In (k1, c1) rest ->
          p1 (cld_role cp k1 c1) = ActWgmmaWait (cld_role cp k1 c1) (length kept_stgs) ::
                                   cld_cons_release_acts cp k1 c1 s_rel ++ tail_c k1 c1 /\
          rs_wgmma_pending_smem (es_roles st1 (cld_role cp k1 c1)) = [] /\
          rs_bulk_pending (es_roles st1 (cld_role cp k1 c1)) = [] /\
          rs_bulk_queue (es_roles st1 (cld_role cp k1 c1)) = [] /\
          Forall2 (fun grp stg => Forall (fun y => exists x, In x (cld_stage_slots cp k1 stg) /\ y = cld_slot cp k1 x) (wg_smem_slots grp))
            (rs_wgmma_queue (es_roles st1 (cld_role cp k1 c1))) (s_rel :: kept_stgs)).
        { intros k1 c1 Hin; destruct (proj1 (Forall_forall _ _) Hfa_rest _ Hin) as [Hk1 Hc1].
          assert (Hner : cld_role cp k1 c1 <> cld_role cp k0 c0) by (apply Hne_pair; [exact Hk1 | exact Hc1 | apply Hne_in; right; exact Hin]).
          rewrite Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hner), Hoth_r1 by exact Hner; apply Htodo; right; exact Hin. }
        assert (Hdone1 : forall k1 c1, In (k1, c1) (done ++ [(k0, c0)]) ->
          p1 (cld_role cp k1 c1) = cld_cons_release_acts cp k1 c1 s_rel ++ tail_c k1 c1 /\
          rs_wgmma_pending_smem (es_roles st1 (cld_role cp k1 c1)) = [] /\
          rs_bulk_pending (es_roles st1 (cld_role cp k1 c1)) = [] /\
          rs_bulk_queue (es_roles st1 (cld_role cp k1 c1)) = [] /\
          Forall2 (fun grp stg => Forall (fun y => exists x, In x (cld_stage_slots cp k1 stg) /\ y = cld_slot cp k1 x) (wg_smem_slots grp))
            (rs_wgmma_queue (es_roles st1 (cld_role cp k1 c1))) kept_stgs).
        { intros k1 c1 Hin; apply in_app_iff in Hin; destruct Hin as [Hin | [Heq | []]].
          - destruct (Nat.eqb_spec (cld_role cp k1 c1) (cld_role cp k0 c0)) as [Heqr | Hner].
            + exfalso; pose proof (proj1 (Hdone k1 c1 Hin)) as Hd1; rewrite Heqr, Hp0 in Hd1; unfold cld_cons_release_acts in Hd1; discriminate.
            + rewrite Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hner), Hoth_r1 by exact Hner; apply Hdone; exact Hin.
          - inversion Heq; subst; rewrite Hp1; unfold set_prog; rewrite Nat.eqb_refl; split_and; try reflexivity; congruence. }
        destruct (IH (done ++ [(k0, c0)]) st1 ks0 p1 Hnd' Hfa_rest Hinv1 Hks1 ltac:(congruence) ltac:(congruence) Htodo1 Hdone1)
          as (tr2 & st2 & ks2 & p2 & Hck2 & Hinv2 & Hks2 & Hnr2 & Hrt2 & Hmb2 & Hslw2 & Hslo2 & Hslr2 & Hown2 & Henv2 & Hks2_eq & Rall & Roth).
        exists (tr1 ++ tr2), st2, ks2, p2; split_and; try assumption; try congruence.
        + eapply cksched_trans; [exact Hck1 | exact Hck2].
        + intros y Hy; rewrite Hslo2 by exact Hy; apply Hslo1; intros x Hx; apply Hy; assumption.
        + intros k1 x rr re Hk1 Hx Hin.
          destruct (Hslr2 k1 x rr re Hk1 Hx Hin) as [Hin1 | Hex]; [|right; exact Hex].
          destruct (Nat.eqb_spec k1 k0) as [-> | Hnek].
          * destruct (Hslr1 (cld_slot cp k0 x) rr re Hin1) as [Hin0 | [-> ->]]; [left; exact Hin0|].
            right; exists c0; split_and; [exact Hc0 | reflexivity | apply Hown2].
          * rewrite Hslo1 in Hin1; [left; exact Hin1 | intros x' Hx' Heq;
              assert (Hx_lt : x < cld_S cp) by (exact (cld_stage_slot_lt cp Hwf k1 s_rel x Hk1 Hs Hx));
              assert (Hx'_lt : x' < cld_S cp) by (exact (cld_stage_slot_lt cp Hwf k0 s_rel x' Hk0 Hs Hx'));
              unfold cld_slot in Heq; destruct k1 as [|[|?]]; destruct k0 as [|[|?]]; lia].
        + intro q0; specialize (Hown2 q0); destruct (Nat.eqb_spec q0 (cld_role cp k0 c0)) as [-> | Hneq];
            [lia | unfold own_epoch in *; rewrite Hoth_r1 in Hown2 by exact Hneq; exact Hown2].
        + rewrite Henv2; unfold own_epoch; rewrite Hoth_r1; [reflexivity | unfold cld_role, env_r, n, cld_n_roles_cta; nia].
        + intros k1 c1 Hin; apply Rall; rewrite <- app_assoc; exact Hin.
        + intros r0 Hr0; rewrite Roth; [rewrite Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hr0 k0 c0 (in_or_app done ((k0, c0) :: rest) (k0, c0) (or_intror (or_introl eq_refl))))); reflexivity
                                       |intros k1 c1 Hin; apply Hr0; rewrite <- app_assoc in Hin; exact Hin]. }
    set (all_c := map (fun c0 => (0, c0)) (seq 0 (cld_n_cons cp)) ++ map (fun c0 => (1, c0)) (seq 0 (cld_n_cons cp))).
    assert (Hall_in : forall k0 c0, In (k0, c0) all_c <-> k0 < 2 /\ c0 < cld_n_cons cp).
    { intros k0 c0; unfold all_c; rewrite in_app_iff, !in_map_iff; split.
      - intros [(c1 & Heq & Hin) | (c1 & Heq & Hin)]; inversion Heq; subst; apply in_seq in Hin; lia.
      - intros [Hk0 Hc0]; destruct k0 as [|[|?]]; [left | right | lia]; exists c0; (split; [reflexivity | apply in_seq; lia]). }
    assert (Hnd_all : NoDup all_c).
    { pose proof (cld_Hcons_lo cp Hwf); pose proof (cld_Hcons_hi cp Hwf); unfold all_c; destruct (cld_n_cons cp) as [|[|[|?]]]; try lia; cbn [seq map app];
        repeat constructor; intro Hin; cbn [In] in Hin; intuition discriminate. }
    assert (Hfa_all : Forall (fun '(k0, c0) => k0 < 2 /\ c0 < cld_n_cons cp) all_c)
      by (apply Forall_forall; intros [k0 c0] Hin; apply Hall_in; exact Hin).
    destruct (Hwait_list [] all_c st ks p Hnd_all Hfa_all Hinv (gk_ks_ok _ _ _ _ _ _ Hgk)
                (proj1 (gk_meta _ _ _ _ _ _ Hgk)) (proj2 (gk_meta _ _ _ _ _ _ Hgk))
                (fun k0 c0 Hin => let '(conj Hk0 Hc0) := proj1 (Hall_in k0 c0) Hin in
                   conj (Hpc k0 c0 Hk0 Hc0) (gk_queues _ _ _ _ _ _ Hgk k0 c0 Hk0 Hc0))
                (fun _ _ Hin => match Hin with end))
      as (trW & stW & ksW & pW & HckW & HinvW & HksW & HnrW & HrtW & HmbW & HslwW & HsloW & HslrW & HownW & HenvW & HksW_eq & RallW & RothW).
    subst ksW.
    (* Step 2: All consumers arrive at mempty 0 s_rel and mempty 1 s_rel *)
    assert (Hkm_c : forall k0 c0 k1, k0 < 2 -> c0 < cld_n_cons cp -> k1 < 2 ->
      knows_mbar ks (kn_all ks (cld_role cp k0 c0)) (cld_mempty cp k1 s_rel) = true).
    { intros k0 c0 k1 Hk0 Hc0 Hk1; exact (proj2 (proj1 (gk_all_mbar _ _ _ _ _ _ Hgk (cld_role cp k0 c0)
        ltac:(unfold cld_role, n, cld_n_roles_cta; nia)) k1 s_rel Hk1 Hs)). }
    assert (Hph_c : forall k0 c0 k1, k0 < 2 -> c0 < cld_n_cons cp -> k1 < 2 ->
      pe <= count_of (kn_all ks (cld_role cp k0 c0)) (FPhase (cld_mempty cp k1 s_rel))).
    { intros k0 c0 k1 Hk0 Hc0 Hk1.
      destruct (gk_cons_know _ _ _ _ _ _ Hgk k0 c0 s_rel Hk0 Hc0 Hs) as [_ Hc2].
      destruct (Hc2 pe Hgf_rel) as [Ha Hb].
      destruct k0 as [|[|?]]; destruct k1 as [|[|?]]; try lia; cbn [Nat.sub] in *; assumption. }
    assert (HembW : forall k1, k1 < 2 ->
      exists mb, es_mbars stW (cld_mempty cp k1 s_rel) = Some mb /\
        mb_init_arrivals mb = cld_empty_arrivals cp /\ mb_phase mb = pe /\ mb_arrived mb = 0 /\
        mb_pending_tx mb = 0 /\ mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\ mb_phase_slots mb = []).
    { intros k1 Hk1; destruct (gk_empty_ph _ _ _ _ _ _ Hgk k1 s_rel Hk1 Hs) as (mb & Emb & M1 & M2 & M3 & M4 & M5 & M6 & M7 & _);
        exists mb; rewrite HmbW; split_and; assumption. }
    assert (Harrive_all : exists trA stA ksA pA,
      cksched stW ks pW trA stA ksA pA /\
      cld_inv cp P stA pA /\
      ks_ok stA ksA /\
      es_n_roles stA = 2 * n /\ es_role_threads stA = cld_threads /\
      es_slots stA = es_slots stW /\
      same_queues stW stA /\
      (forall q0, q0 <> env_r -> own_epoch stA q0 = own_epoch stW q0) /\
      own_epoch stA env_r = S (S (own_epoch stW env_r)) /\
      (forall m', m' <> cld_mempty cp 0 s_rel -> m' <> cld_mempty cp 1 s_rel -> es_mbars stA m' = es_mbars stW m') /\
      (forall k1, k1 < 2 ->
        exists mb', es_mbars stA (cld_mempty cp k1 s_rel) = Some mb' /\
          mb_init_arrivals mb' = cld_empty_arrivals cp /\ mb_phase mb' = S pe /\ mb_arrived mb' = 0 /\
          mb_pending_tx mb' = 0 /\ mb_issued_tmas mb' = 0 /\ mb_completed_tmas mb' = 0 /\ mb_phase_slots mb' = []) /\
      kn_all ksA = kn_all ks /\ kn_lead ksA = kn_lead ks /\ kn_fence ksA = kn_fence ks /\
      kn_px ksA = kn_px ks /\ kn_init ksA = kn_init ks /\ kn_rf ksA = kn_rf ks /\
      kn_env ksA = (S (S (own_epoch stW env_r)), (cld_mempty cp 0 s_rel, S pe)) ::
                   (S (own_epoch stW env_r), (cld_mempty cp 1 s_rel, S pe)) :: kn_env ks /\
      (forall m', m' <> cld_mempty cp 0 s_rel -> m' <> cld_mempty cp 1 s_rel -> kn_now ksA m' = kn_now ks m' /\ kn_done ksA m' = kn_done ks m') /\
      (forall k1, k1 < 2 ->
        S pe <= count_of (kn_done ksA (cld_mempty cp k1 s_rel)) (FPhase (cld_mempty cp k1 s_rel)) /\
        (forall k2 c2 f, k2 < 2 -> c2 < cld_n_cons cp ->
          count_of (role_gives stW ks (cld_role cp k2 c2)) f <= count_of (kn_done ksA (cld_mempty cp k1 s_rel)) f)) /\
      (forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp -> pA (cld_role cp k0 c0) = tail_c k0 c0) /\
      (forall r0, (forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp -> r0 <> cld_role cp k0 c0) -> pA r0 = pW r0)).
    { pose proof (cld_Hcons_lo cp Hwf) as Hnc_lo; pose proof (cld_Hcons_hi cp Hwf) as Hnc_hi.
      destruct (cld_n_cons cp) as [|[|[|?]]] eqn:Enc; [lia | | | lia].
      - (* n_cons = 1: (0,0) nc then (1,0) comp *)
        assert (Hea : cld_empty_arrivals cp = 132) by (unfold cld_empty_arrivals; rewrite Enc; reflexivity).
        assert (Hp00 : pW (cld_role cp 0 0) = cld_cons_release_acts cp 0 0 s_rel ++ tail_c 0 0)
          by (apply RallW; apply Hall_in; lia).
        destruct (cksched_arrive_pair_nc 0 0 s_rel 0 0 (cld_empty_arrivals cp) pe stW ks pW (tail_c 0 0)
                    ltac:(lia) ltac:(lia) Hs HinvW HksW HnrW HrtW (Hkm_c 0 0 0 ltac:(lia) ltac:(lia) ltac:(lia))
                    (Hkm_c 0 0 1 ltac:(lia) ltac:(lia) ltac:(lia)) (Hph_c 0 0 0 ltac:(lia) ltac:(lia) ltac:(lia))
                    (Hph_c 0 0 1 ltac:(lia) ltac:(lia) ltac:(lia)) (HembW 0 ltac:(lia)) (HembW 1 ltac:(lia)) ltac:(cbn; lia) Hp00)
          as (tr1 & st1 & ks1 & p1 & Hck1 & Hinv1 & Hks1 & Hp1 & Hnr1 & Hrt1 & Hsl1 & Hsq1 & Hown1 & Hmb1 &
              Emb0_1 & Emb1_1 & Hka1 & Hkl1 & Hkf1 & Hke1 & Hpx1 & Hki1 & Hkr1 & Hkoth1 & Hkd0_1 & Hkd1_1 & Hkn0_1 & Hkn1_1 & Hrg0_1 & Hrg1_1).
        assert (Hne10 : cld_role cp 1 0 <> cld_role cp 0 0) by (unfold cld_role, cld_n_roles_cta; lia).
        assert (Hp10 : p1 (cld_role cp 1 0) = cld_cons_release_acts cp 1 0 s_rel ++ tail_c 1 0).
        { rewrite Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hne10);
            apply RallW; apply Hall_in; lia. }
        destruct (cksched_arrive_pair_comp 0 s_rel 128 4 (cld_empty_arrivals cp) pe st1 ks1 p1 (tail_c 1 0)
                    ltac:(lia) Hs Hinv1 Hks1 Hnr1 Hrt1 ltac:(unfold knows_mbar; rewrite Hka1, Hki1; apply Hkm_c; lia)
                    ltac:(unfold knows_mbar; rewrite Hka1, Hki1; apply Hkm_c; lia) ltac:(rewrite Hka1; apply Hph_c; lia)
                    ltac:(rewrite Hka1; apply Hph_c; lia) Emb0_1 Emb1_1 ltac:(lia) ltac:(lia) Hp10)
          as (tr2 & st2 & ks2 & p2 & Hck2 & Hinv2 & Hks2 & Hp2 & Hnr2 & Hrt2 & Hsl2 & Hsq2 & Hown2 & Henv2 & Hmb2 &
              Emb0_2 & Emb1_2 & Hka2 & Hkl2 & Hkf2 & Hpx2 & Hki2 & Hkr2 & Hke2 & Hkoth2 & Hkd0_2 & Hkd1_2).
        exists (tr1 ++ tr2), st2, ks2, p2; split_and; try assumption; try congruence.
        + eapply cksched_trans; [exact Hck1 | exact Hck2].
        + eapply same_queues_trans; [exact Hsq1 | exact Hsq2].
        + intros q0 Hq0; rewrite Hown2 by exact Hq0; apply Hown1.
        + intros m' Hm0 Hm1; rewrite Hmb2 by assumption; apply Hmb1; assumption.
        + intros k1 Hk1; destruct k1 as [|[|?]]; [exact Emb0_2 | exact Emb1_2 | lia].
        + intros m' Hm0 Hm1; destruct (Hkoth2 m' Hm0 Hm1) as [N2 D2]; destruct (Hkoth1 m' Hm0 Hm1) as [N1 D1]; split; congruence.
        + intros k1 Hk1; assert (Hrg_10 : role_gives st1 ks1 (cld_role cp 1 0) = role_gives stW ks (cld_role cp 1 0))
            by (unfold role_gives; rewrite Hkl1, Hkf1, Hown1; reflexivity).
          destruct k1 as [|[|?]]; [| |lia]; split;
          [rewrite Hkd0_2, count_of_learn_same; lia
          |intros k2 c2 f Hk2 Hc2; rewrite Hkd0_2; eapply Nat.le_trans; [|apply count_of_learn_ge];
            destruct k2 as [|[|?]]; destruct c2 as [|?]; try lia;
            [eapply Nat.le_trans; [apply Hrg0_1 | apply count_of_join_ge_r] | rewrite <- Hrg_10; apply count_of_join_ge_l]
          |rewrite Hkd1_2, count_of_learn_same; lia
          |intros k2 c2 f Hk2 Hc2; rewrite Hkd1_2; eapply Nat.le_trans; [|apply count_of_learn_ge];
            destruct k2 as [|[|?]]; destruct c2 as [|?]; try lia;
            [eapply Nat.le_trans; [apply Hrg1_1 | apply count_of_join_ge_r] | rewrite <- Hrg_10; apply count_of_join_ge_l]].
        + intros k0 c0 Hk0 Hc0; destruct k0 as [|[|?]]; destruct c0 as [|?]; try lia;
            [rewrite Hp2; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (not_eq_sym Hne10)), Hp1; unfold set_prog; rewrite Nat.eqb_refl; reflexivity
            |rewrite Hp2; unfold set_prog; rewrite Nat.eqb_refl; reflexivity].
        + intros r0 Hr0; rewrite Hp2; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hr0 1 0 ltac:(lia) ltac:(lia))), Hp1;
            unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hr0 0 0 ltac:(lia) ltac:(lia))); reflexivity.
      - (* n_cons = 2: (0,0) nc, (0,1) nc, (1,0) nc, then (1,1) comp *)
        assert (Hea : cld_empty_arrivals cp = 264) by (unfold cld_empty_arrivals; rewrite Enc; reflexivity).
        assert (Hne_r : forall k1 c1 k2 c2, k1 < 2 -> c1 < 2 -> k2 < 2 -> c2 < 2 -> (k1, c1) <> (k2, c2) -> cld_role cp k1 c1 <> cld_role cp k2 c2).
        { intros k1 c1 k2 c2 Hk1 Hc1 Hk2 Hc2 Hne Heq; unfold cld_role, cld_n_roles_cta in Heq; rewrite Enc in Heq;
            apply Hne; assert (k1 = k2 /\ c1 = c2) by lia; destruct H; subst; reflexivity. }
        assert (HpW_c : forall k0 c0, k0 < 2 -> c0 < 2 -> pW (cld_role cp k0 c0) = cld_cons_release_acts cp k0 c0 s_rel ++ tail_c k0 c0)
          by (intros k0 c0 Hk0 Hc0; apply RallW; apply Hall_in; lia).
        (* (0, 0) nc *)
        destruct (cksched_arrive_pair_nc 0 0 s_rel 0 0 (cld_empty_arrivals cp) pe stW ks pW (tail_c 0 0)
                    ltac:(lia) ltac:(lia) Hs HinvW HksW HnrW HrtW (Hkm_c 0 0 0 ltac:(lia) ltac:(lia) ltac:(lia))
                    (Hkm_c 0 0 1 ltac:(lia) ltac:(lia) ltac:(lia)) (Hph_c 0 0 0 ltac:(lia) ltac:(lia) ltac:(lia))
                    (Hph_c 0 0 1 ltac:(lia) ltac:(lia) ltac:(lia)) (HembW 0 ltac:(lia)) (HembW 1 ltac:(lia)) ltac:(cbn; lia) (HpW_c 0 0 ltac:(lia) ltac:(lia)))
          as (tr1 & st1 & ks1 & p1 & Hck1 & Hinv1 & Hks1 & Hp1 & Hnr1 & Hrt1 & Hsl1 & Hsq1 & Hown1 & Hmb1 &
              Emb0_1 & Emb1_1 & Hka1 & Hkl1 & Hkf1 & Hke1 & Hpx1 & Hki1 & Hkr1 & Hkoth1 & Hkd0_1 & Hkd1_1 & Hkn0_1 & Hkn1_1 & Hrg0_1 & Hrg1_1).
        (* (0, 1) nc *)
        assert (Hp01 : p1 (cld_role cp 0 1) = cld_cons_release_acts cp 0 1 s_rel ++ tail_c 0 1).
        { rewrite Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hne_r 0 1 0 0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(congruence))); apply HpW_c; lia. }
        destruct (cksched_arrive_pair_nc 0 1 s_rel 128 4 (cld_empty_arrivals cp) pe st1 ks1 p1 (tail_c 0 1)
                    ltac:(lia) ltac:(lia) Hs Hinv1 Hks1 Hnr1 Hrt1 ltac:(unfold knows_mbar; rewrite Hka1, Hki1; apply Hkm_c; lia)
                    ltac:(unfold knows_mbar; rewrite Hka1, Hki1; apply Hkm_c; lia) ltac:(rewrite Hka1; apply Hph_c; lia)
                    ltac:(rewrite Hka1; apply Hph_c; lia) Emb0_1 Emb1_1 ltac:(cbn; lia) Hp01)
          as (tr2 & st2 & ks2 & p2 & Hck2 & Hinv2 & Hks2 & Hp2 & Hnr2 & Hrt2 & Hsl2 & Hsq2 & Hown2 & Hmb2 &
              Emb0_2 & Emb1_2 & Hka2 & Hkl2 & Hkf2 & Hke2 & Hpx2 & Hki2 & Hkr2 & Hkoth2 & Hkd0_2 & Hkd1_2 & Hkn0_2 & Hkn1_2 & Hrg0_2 & Hrg1_2).
        (* (1, 0) nc *)
        assert (Hp10 : p2 (cld_role cp 1 0) = cld_cons_release_acts cp 1 0 s_rel ++ tail_c 1 0).
        { rewrite Hp2; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hne_r 1 0 0 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(congruence))),
            Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hne_r 1 0 0 0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(congruence))); apply HpW_c; lia. }
        destruct (cksched_arrive_pair_nc 1 0 s_rel 256 8 (cld_empty_arrivals cp) pe st2 ks2 p2 (tail_c 1 0)
                    ltac:(lia) ltac:(lia) Hs Hinv2 Hks2 Hnr2 Hrt2 ltac:(unfold knows_mbar; rewrite Hka2, Hki2, Hka1, Hki1; apply Hkm_c; lia)
                    ltac:(unfold knows_mbar; rewrite Hka2, Hki2, Hka1, Hki1; apply Hkm_c; lia) ltac:(rewrite Hka2, Hka1; apply Hph_c; lia)
                    ltac:(rewrite Hka2, Hka1; apply Hph_c; lia) Emb0_2 Emb1_2 ltac:(cbn; lia) Hp10)
          as (tr3 & st3 & ks3 & p3 & Hck3 & Hinv3 & Hks3 & Hp3 & Hnr3 & Hrt3 & Hsl3 & Hsq3 & Hown3 & Hmb3 &
              Emb0_3 & Emb1_3 & Hka3 & Hkl3 & Hkf3 & Hke3 & Hpx3 & Hki3 & Hkr3 & Hkoth3 & Hkd0_3 & Hkd1_3 & Hkn0_3 & Hkn1_3 & Hrg0_3 & Hrg1_3).
        (* (1, 1) comp *)
        assert (Hp11 : p3 (cld_role cp 1 1) = cld_cons_release_acts cp 1 1 s_rel ++ tail_c 1 1).
        { rewrite Hp3; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hne_r 1 1 1 0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(congruence))),
            Hp2; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hne_r 1 1 0 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(congruence))),
            Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hne_r 1 1 0 0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(congruence))); apply HpW_c; lia. }
        destruct (cksched_arrive_pair_comp 1 s_rel 260 136 (cld_empty_arrivals cp) pe st3 ks3 p3 (tail_c 1 1)
                    ltac:(lia) Hs Hinv3 Hks3 Hnr3 Hrt3 ltac:(unfold knows_mbar; rewrite Hka3, Hki3, Hka2, Hki2, Hka1, Hki1; apply Hkm_c; lia)
                    ltac:(unfold knows_mbar; rewrite Hka3, Hki3, Hka2, Hki2, Hka1, Hki1; apply Hkm_c; lia) ltac:(rewrite Hka3, Hka2, Hka1; apply Hph_c; lia)
                    ltac:(rewrite Hka3, Hka2, Hka1; apply Hph_c; lia) Emb0_3 Emb1_3 ltac:(lia) ltac:(lia) Hp11)
          as (tr4 & st4 & ks4 & p4 & Hck4 & Hinv4 & Hks4 & Hp4 & Hnr4 & Hrt4 & Hsl4 & Hsq4 & Hown4 & Henv4 & Hmb4 &
              Emb0_4 & Emb1_4 & Hka4 & Hkl4 & Hkf4 & Hpx4 & Hki4 & Hkr4 & Hke4 & Hkoth4 & Hkd0_4 & Hkd1_4).
        exists (tr1 ++ tr2 ++ tr3 ++ tr4), st4, ks4, p4; split_and; try assumption; try congruence.
        + eapply cksched_trans; [exact Hck1 | eapply cksched_trans; [exact Hck2 | eapply cksched_trans; [exact Hck3 | exact Hck4]]].
        + eapply same_queues_trans; [exact Hsq1 | eapply same_queues_trans; [exact Hsq2 | eapply same_queues_trans; [exact Hsq3 | exact Hsq4]]].
        + intros q0 Hq0; rewrite Hown4 by exact Hq0; rewrite Hown3, Hown2, Hown1; reflexivity.
        + intros m' Hm0 Hm1; rewrite Hmb4, Hmb3, Hmb2, Hmb1 by assumption; reflexivity.
        + intros k1 Hk1; destruct k1 as [|[|?]]; [exact Emb0_4 | exact Emb1_4 | lia].
        + intros m' Hm0 Hm1; destruct (Hkoth4 m' Hm0 Hm1) as [N4 D4]; destruct (Hkoth3 m' Hm0 Hm1) as [N3 D3];
            destruct (Hkoth2 m' Hm0 Hm1) as [N2 D2]; destruct (Hkoth1 m' Hm0 Hm1) as [N1 D1]; split; congruence.
        + intros k1 Hk1.
          assert (Hrg_01 : role_gives st1 ks1 (cld_role cp 0 1) = role_gives stW ks (cld_role cp 0 1)) by (unfold role_gives; rewrite Hkl1, Hkf1, Hown1; reflexivity).
          assert (Hrg_10 : role_gives st2 ks2 (cld_role cp 1 0) = role_gives stW ks (cld_role cp 1 0)) by (unfold role_gives; rewrite Hkl2, Hkf2, Hkl1, Hkf1, Hown2, Hown1; reflexivity).
          assert (Hrg_11 : role_gives st3 ks3 (cld_role cp 1 1) = role_gives stW ks (cld_role cp 1 1)) by (unfold role_gives; rewrite Hkl3, Hkf3, Hkl2, Hkf2, Hkl1, Hkf1, Hown3, Hown2, Hown1; reflexivity).
          destruct k1 as [|[|?]]; [| |lia]; split.
          * rewrite Hkd0_4, count_of_learn_same; lia.
          * intros k2 c2 f Hk2 Hc2; rewrite Hkd0_4; eapply Nat.le_trans; [|apply count_of_learn_ge];
              destruct k2 as [|[|?]]; destruct c2 as [|[|?]]; try lia;
              [eapply Nat.le_trans; [apply Hrg0_1 | eapply Nat.le_trans; [apply Hkn0_2 | eapply Nat.le_trans; [apply Hkn0_3 | apply count_of_join_ge_r]]]
              |rewrite <- Hrg_01; eapply Nat.le_trans; [apply Hrg0_2 | eapply Nat.le_trans; [apply Hkn0_3 | apply count_of_join_ge_r]]
              |rewrite <- Hrg_10; eapply Nat.le_trans; [apply Hrg0_3 | apply count_of_join_ge_r]
              |rewrite <- Hrg_11; apply count_of_join_ge_l].
          * rewrite Hkd1_4, count_of_learn_same; lia.
          * intros k2 c2 f Hk2 Hc2; rewrite Hkd1_4; eapply Nat.le_trans; [|apply count_of_learn_ge];
              destruct k2 as [|[|?]]; destruct c2 as [|[|?]]; try lia;
              [eapply Nat.le_trans; [apply Hrg1_1 | eapply Nat.le_trans; [apply Hkn1_2 | eapply Nat.le_trans; [apply Hkn1_3 | apply count_of_join_ge_r]]]
              |rewrite <- Hrg_01; eapply Nat.le_trans; [apply Hrg1_2 | eapply Nat.le_trans; [apply Hkn1_3 | apply count_of_join_ge_r]]
              |rewrite <- Hrg_10; eapply Nat.le_trans; [apply Hrg1_3 | apply count_of_join_ge_r]
              |rewrite <- Hrg_11; apply count_of_join_ge_l].
        + intros k0 c0 Hk0 Hc0; destruct k0 as [|[|?]]; destruct c0 as [|[|?]]; try lia.
          * rewrite Hp4; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hne_r 0 0 1 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate))),
              Hp3; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hne_r 0 0 1 0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate))),
              Hp2; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hne_r 0 0 0 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate))),
              Hp1; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
          * rewrite Hp4; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hne_r 0 1 1 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate))),
              Hp3; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hne_r 0 1 1 0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate))),
              Hp2; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
          * rewrite Hp4; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hne_r 1 0 1 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate))),
              Hp3; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
          * rewrite Hp4; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
        + intros r0 Hr0; rewrite Hp4; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hr0 1 1 ltac:(lia) ltac:(lia))),
            Hp3; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hr0 1 0 ltac:(lia) ltac:(lia))),
            Hp2; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hr0 0 1 ltac:(lia) ltac:(lia))),
            Hp1; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) (Hr0 0 0 ltac:(lia) ltac:(lia))); reflexivity. }
    destruct Harrive_all as (trA & stA & ksA & pA & HckA & HinvA & HksA & HnrA & HrtA & HslA & HsqA &
                             HownA & HenvA & HmbA & HembA & HkaA & HklA & HkfA & HpxA & HkiA & HkrA & HkeA & HkothA & HdoneA & HpA & HpA_oth).
    (* Step 3: Reconstruct gen_k_inv g_f (S g_e) kept_stgs clean stA ksA *)
    assert (Hsl_other_stage : forall k0 s0 x, k0 < 2 -> s0 < R -> s0 <> s_rel -> In x (cld_stage_slots cp k0 s0) ->
      es_slots stW (cld_slot cp k0 x) = es_slots st (cld_slot cp k0 x)).
    { intros k0 s0 x Hk0 Hs0 Hnes Hx; apply HsloW; intros k1 x1 Hk1 Hx1 Heq.
      assert (Hx_lt : x < cld_S cp) by (exact (cld_stage_slot_lt cp Hwf k0 s0 x Hk0 Hs0 Hx)).
      assert (Hx1_lt : x1 < cld_S cp) by (exact (cld_stage_slot_lt cp Hwf k1 s_rel x1 Hk1 Hs Hx1)).
      assert (Hk_eq : k0 = k1 /\ x = x1) by (unfold cld_slot in Heq; destruct k0 as [|[|?]]; destruct k1 as [|[|?]]; lia).
      destruct Hk_eq as [<- <-]; exact (cld_Hstage_disj cp Hwf k0 s0 s_rel x Hk0 Hs0 Hs Hnes Hx Hx1). }
    assert (Hsl_priv : forall k0 c0 x, k0 < 2 -> c0 < cld_n_cons cp ->
      (In x (cld_bulk_slots cp c0) \/ In x (cld_carry_slots cp c0)) ->
      es_slots stW (cld_slot cp k0 x) = es_slots st (cld_slot cp k0 x)).
    { intros k0 c0 x Hk0 Hc0 Hx; apply HsloW; intros k1 x1 Hk1 Hx1 Heq.
      assert (Hx_lt : x < cld_S cp).
      { destruct Hx as [Hb | Hc]; [destruct (cld_Hbulk_ok cp Hwf c0 Hc0) as (_ & Hf & _); exact (proj1 (Forall_forall _ _) Hf x Hb)
                                  |destruct (cld_Hcarry_ok cp Hwf c0 Hc0) as (_ & Hf & _); exact (proj1 (Forall_forall _ _) Hf x Hc)]. }
      assert (Hx1_lt : x1 < cld_S cp) by (exact (cld_stage_slot_lt cp Hwf k1 s_rel x1 Hk1 Hs Hx1)).
      assert (Hk_eq : k0 = k1 /\ x = x1) by (unfold cld_slot in Heq; destruct k0 as [|[|?]]; destruct k1 as [|[|?]]; lia).
      destruct Hk_eq as [<- <-]; destruct Hx as [Hb | Hc];
        [destruct (cld_Hbulk_ok cp Hwf c0 Hc0) as (_ & _ & Hd); exact (proj1 (Hd x Hb) k0 s_rel Hk0 Hs Hx1)
        |destruct (cld_Hcarry_ok cp Hwf c0 Hc0) as (_ & _ & Hd); exact (proj1 (Hd x Hc) k0 s_rel Hk0 Hs Hx1)]. }
    assert (Hfind_env : forall e0, e0 <= own_epoch st env_r ->
      find (fun z => fst z =? e0) (kn_env ksA) = find (fun z => fst z =? e0) (kn_env ks)).
    { intros e0 He0; rewrite HkeA; cbn [find fst];
        rewrite (proj2 (Nat.eqb_neq (S (S (own_epoch stW env_r))) e0) ltac:(lia)),
                (proj2 (Nat.eqb_neq (S (own_epoch stW env_r)) e0) ltac:(lia)); reflexivity. }
    exists (trW ++ trA), stA, ksA, pA; split_and; try assumption.
    - eapply cksched_trans; [exact HckW | exact HckA].
    - constructor; try exact HksA; try (split; assumption).
      + intros e v Hin; rewrite HkeA in Hin; destruct Hin as [Heq | [Heq | Hin]];
          [inversion Heq; lia | inversion Heq; lia | pose proof (gk_env_bound _ _ _ _ _ _ Hgk e v Hin); lia].
      + unfold cld_mbar_inits_ok; rewrite HkiA; exact (gk_inits _ _ _ _ _ _ Hgk).
      + intros r Hr; rewrite HkaA, HklA; unfold all_mbars_known, knows_mbar; rewrite HkiA; exact (gk_all_mbar _ _ _ _ _ _ Hgk r Hr).
      + intros k0 s0 Hk0 Hs0.
        assert (Hnef0 : cld_mfull cp k0 s0 <> cld_mempty cp 0 s_rel) by (unfold cld_mfull, cld_mempty, cld_n_mbars_cta; destruct k0 as [|[|?]]; lia).
        assert (Hnef1 : cld_mfull cp k0 s0 <> cld_mempty cp 1 s_rel) by (unfold cld_mfull, cld_mempty, cld_n_mbars_cta; destruct k0 as [|[|?]]; lia).
        rewrite HmbA by assumption; rewrite HmbW, (proj2 (HkothA _ Hnef0 Hnef1)); exact (gk_full_ph _ _ _ _ _ _ Hgk k0 s0 Hk0 Hs0).
      + intros k0 s0 Hk0 Hs0; cbv zeta.
        destruct (Nat.eqb_spec s0 s_rel) as [-> | Hnes].
        * unfold s_rel, R; rewrite (rev_of_step_same cp P Hwf g_e); fold R; fold s_rel; fold pe.
          destruct (HembA k0 Hk0) as (mb' & Emb' & M1 & M2 & M3 & M4 & M5 & M6 & M7).
          destruct (HdoneA k0 Hk0) as [Dph Drg].
          destruct HksW as (_ & _ & _ & _ & Hal_le & _).
          exists mb'; split_and; try assumption.
          intros p' Hp'; injection Hp' as <-; split_and; try exact Dph.
          -- pose proof (proj1 (gk_cons_know _ _ _ _ _ _ Hgk k0 0 s_rel Hk0 ltac:(pose proof (cld_Hcons_lo cp Hwf); lia) Hs)) as Hckf.
             pose proof (Hal_le (cld_role cp k0 0) (FPhase (cld_mfull cp k0 s_rel))) as Hal0.
             pose proof (Drg k0 0 (FPhase (cld_mfull cp k0 s_rel)) Hk0 ltac:(pose proof (cld_Hcons_lo cp Hwf); lia)) as Hle.
             unfold role_gives in Hle; pose proof (count_of_learn_ge (FAcc (cld_role cp k0 0)) (own_epoch stW (cld_role cp k0 0)) (learn (FFence (cld_role cp k0 0)) (kn_fence ks (cld_role cp k0 0)) (kn_lead ks (cld_role cp k0 0))) (FPhase (cld_mfull cp k0 s_rel))) as Hg1;
             pose proof (count_of_learn_ge (FFence (cld_role cp k0 0)) (kn_fence ks (cld_role cp k0 0)) (kn_lead ks (cld_role cp k0 0)) (FPhase (cld_mfull cp k0 s_rel))) as Hg2; lia.
          -- pose proof (proj1 (gk_cons_know _ _ _ _ _ _ Hgk (1 - k0) 0 s_rel ltac:(lia) ltac:(pose proof (cld_Hcons_lo cp Hwf); lia) Hs)) as Hckf.
             pose proof (Hal_le (cld_role cp (1 - k0) 0) (FPhase (cld_mfull cp (1 - k0) s_rel))) as Hal0.
             pose proof (Drg (1 - k0) 0 (FPhase (cld_mfull cp (1 - k0) s_rel)) ltac:(lia) ltac:(pose proof (cld_Hcons_lo cp Hwf); lia)) as Hle.
             unfold role_gives in Hle; pose proof (count_of_learn_ge (FAcc (cld_role cp (1 - k0) 0)) (own_epoch stW (cld_role cp (1 - k0) 0)) (learn (FFence (cld_role cp (1 - k0) 0)) (kn_fence ks (cld_role cp (1 - k0) 0)) (kn_lead ks (cld_role cp (1 - k0) 0))) (FPhase (cld_mfull cp (1 - k0) s_rel))) as Hg1;
             pose proof (count_of_learn_ge (FFence (cld_role cp (1 - k0) 0)) (kn_fence ks (cld_role cp (1 - k0) 0)) (kn_lead ks (cld_role cp (1 - k0) 0)) (FPhase (cld_mfull cp (1 - k0) s_rel))) as Hg2; lia.
          -- intros x Hx; unfold knows_readers; rewrite HslA; apply forallb_forall; intros [rr re] Hin.
             destruct (HslrW k0 x rr re Hk0 Hx Hin) as [Hin0 | (c2 & Hc2 & -> & Hre)];
               [destruct (gk_stage _ _ _ _ _ _ Hgk k0 s_rel x Hk0 Hs Hx) as [_ Hst];
                fold R in Hst; rewrite Hgf_rel in Hst; destruct Hst as [_ Hrd];
                destruct (Hrd rr re Hin0) as (c2 & Hc2 & -> & Hre);
                unfold knows; cbn [fst snd]; apply Nat.leb_le;
                pose proof (Drg k0 c2 (FAcc (cld_role cp k0 c2)) Hk0 Hc2) as Hlc;
                unfold role_gives in Hlc; rewrite count_of_learn_same in Hlc;
                pose proof (HownW (cld_role cp k0 c2)); lia
               |unfold knows; cbn [fst snd]; apply Nat.leb_le;
                pose proof (Drg k0 c2 (FAcc (cld_role cp k0 c2)) Hk0 Hc2) as Hlc;
                unfold role_gives in Hlc; rewrite count_of_learn_same in Hlc; lia].
          -- intros x Hx; unfold knows_readers; rewrite HslA; apply forallb_forall; intros [rr re] Hin.
             destruct (HslrW (1 - k0) x rr re ltac:(lia) Hx Hin) as [Hin0 | (c2 & Hc2 & -> & Hre)];
               [destruct (gk_stage _ _ _ _ _ _ Hgk (1 - k0) s_rel x ltac:(lia) Hs Hx) as [_ Hst];
                fold R in Hst; rewrite Hgf_rel in Hst; destruct Hst as [_ Hrd];
                destruct (Hrd rr re Hin0) as (c2 & Hc2 & -> & Hre);
                unfold knows; cbn [fst snd]; apply Nat.leb_le;
                pose proof (Drg (1 - k0) c2 (FAcc (cld_role cp (1 - k0) c2)) ltac:(lia) Hc2) as Hlc;
                unfold role_gives in Hlc; rewrite count_of_learn_same in Hlc;
                pose proof (HownW (cld_role cp (1 - k0) c2)); lia
               |unfold knows; cbn [fst snd]; apply Nat.leb_le;
                pose proof (Drg (1 - k0) c2 (FAcc (cld_role cp (1 - k0) c2)) ltac:(lia) Hc2) as Hlc;
                unfold role_gives in Hlc; rewrite count_of_learn_same in Hlc; lia].
        * unfold R; rewrite (rev_of_step_other cp P Hwf g_e s0 Hs0 Hnes); fold R.
          assert (Hne0 : cld_mempty cp k0 s0 <> cld_mempty cp 0 s_rel) by (unfold cld_mempty, cld_n_mbars_cta; destruct k0 as [|[|?]]; lia).
          assert (Hne1 : cld_mempty cp k0 s0 <> cld_mempty cp 1 s_rel) by (unfold cld_mempty, cld_n_mbars_cta; destruct k0 as [|[|?]]; lia).
          rewrite HmbA by assumption; rewrite HmbW, (proj2 (HkothA _ Hne0 Hne1));
            destruct (gk_empty_ph _ _ _ _ _ _ Hgk k0 s0 Hk0 Hs0) as (mb & Emb & M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8);
            exists mb; split_and; try assumption; intros p' Ep'; destruct (M8 p' Ep') as (X1 & X2 & X3 & X4 & X5);
            split_and; try assumption; intros x Hx; unfold knows_readers; rewrite HslA, (Hsl_other_stage _ s0) by (try assumption; lia); [apply X4 | apply X5]; exact Hx.
      + intros k0 s0 Hk0 Hs0; rewrite HklA; exact (gk_prod_know _ _ _ _ _ _ Hgk k0 s0 Hk0 Hs0).
      + intros k0 c0 s0 Hk0 Hc0 Hs0; rewrite HkaA; exact (gk_cons_know _ _ _ _ _ _ Hgk k0 c0 s0 Hk0 Hc0 Hs0).
      + intros k0 s0 x Hk0 Hs0 Hx; cbv zeta; destruct (gk_stage _ _ _ _ _ _ Hgk k0 s0 x Hk0 Hs0 Hx) as [Hrf_s Hrest];
          rewrite HkrA, HslA; split; [exact Hrf_s|].
        destruct (Nat.eqb_spec s0 s_rel) as [-> | Hnes].
        * fold R in Hrest |- *; rewrite Hgf_rel in *; destruct Hrest as [(e & Hw & Hf) Hrd]; split.
          -- exists e; rewrite HslwW; split; [exact Hw|]; rewrite Hfind_env; [exact Hf|].
             destruct (find_some _ _ Hf) as [Hin _]; exact (gk_env_bound _ _ _ _ _ _ Hgk e _ Hin).
          -- intros rr re Hin; destruct (HslrW k0 x rr re Hk0 Hx Hin) as [Hin0 | (c0 & Hc0 & -> & Hle)].
             ++ destruct (Hrd rr re Hin0) as (c0 & Hc0 & -> & Hle); exists c0; split_and; try assumption; try reflexivity.
                rewrite HownA by (unfold cld_role, env_r, n, cld_n_roles_cta; nia); pose proof (HownW (cld_role cp k0 c0)); lia.
             ++ exists c0; split_and; try assumption; try reflexivity; rewrite HownA by (unfold cld_role, env_r, n, cld_n_roles_cta; nia); lia.
        * rewrite (Hsl_other_stage k0 s0 x Hk0 Hs0 Hnes Hx); destruct (rev_of (cld_R cp) g_f s0) as [|p0]; [exact Hrest|];
          destruct Hrest as [(e & Hw & Hf) Hrd]; split.
          -- exists e; split; [exact Hw|]; rewrite Hfind_env; [exact Hf|].
             destruct (find_some _ _ Hf) as [Hin _]; exact (gk_env_bound _ _ _ _ _ _ Hgk e _ Hin).
          -- intros rr re Hin; destruct (Hrd rr re Hin) as (c0 & Hc0 & -> & Hle); exists c0; split_and; try assumption; try reflexivity.
             rewrite HownA by (unfold cld_role, env_r, n, cld_n_roles_cta; nia); pose proof (HownW (cld_role cp k0 c0)); lia.
      + intros k0 c0 Hk0 Hc0; cbv zeta; destruct (RallW k0 c0 (proj2 (Hall_in k0 c0) (conj Hk0 Hc0))) as (_ & Q1 & Q2 & Q3 & Q4);
          destruct (HsqA (cld_role cp k0 c0)) as (S1 & S2 & S3 & S4); rewrite <- S1, <- S2, <- S3, <- S4; split_and; assumption.
      + intros k0 c0 x Hk0 Hc0 Hx; cbv zeta; destruct (gk_priv_owner _ _ _ _ _ _ Hgk k0 c0 x Hk0 Hc0 Hx) as [Pw Pr];
          rewrite HslA, (Hsl_priv k0 c0 x Hk0 Hc0 Hx), HownA by (unfold cld_role, env_r, n, cld_n_roles_cta; nia);
          pose proof (HownW (cld_role cp k0 c0)); split;
          [destruct (sl_writer (es_slots st (cld_slot cp k0 x))) as [[q0 e0]|]; [destruct Pw as [-> Hle]; split; [reflexivity | lia] | exact I]
          |intros q0 e0 Hin; destruct (Pr q0 e0 Hin) as [-> Hle]; split; [reflexivity | lia]].
      + intros k0 c0 x Hk0 Hc0 Hx; destruct (gk_bulk_clean _ _ _ _ _ _ Hgk k0 c0 x Hk0 Hc0 Hx) as [Hw Hr];
          destruct (gk_priv_owner _ _ _ _ _ _ Hgk k0 c0 x Hk0 Hc0 (or_introl Hx)) as [Pw _]; split;
          [unfold knows_writer, role_env in *; rewrite HnrA, HslA, (Hsl_priv k0 c0 x Hk0 Hc0 (or_introl Hx)), HkaA; rewrite (proj1 (gk_meta _ _ _ _ _ _ Hgk)) in Hw;
           destruct (sl_writer (es_slots st (cld_slot cp k0 x))) as [[q0 e0]|]; [|reflexivity];
           destruct Pw as [-> _]; fold n in Hw; rewrite (proj2 (Nat.eqb_neq (cld_role cp k0 c0) (2 * n)) ltac:(unfold cld_role, n, cld_n_roles_cta; nia)) in *; exact Hw
          |unfold knows_readers; rewrite HslA, (Hsl_priv k0 c0 x Hk0 Hc0 (or_introl Hx)), HkaA; exact Hr].
      + intros k0 c0 x Hk0 Hc0 Hx Hcl; destruct (gk_carry_clean _ _ _ _ _ _ Hgk k0 c0 x Hk0 Hc0 Hx Hcl) as [Hw Hr];
          destruct (gk_priv_owner _ _ _ _ _ _ Hgk k0 c0 x Hk0 Hc0 (or_intror Hx)) as [Pw _]; split;
          [unfold knows_writer, role_env in *; rewrite HnrA, HslA, (Hsl_priv k0 c0 x Hk0 Hc0 (or_intror Hx)), HkaA; rewrite (proj1 (gk_meta _ _ _ _ _ _ Hgk)) in Hw;
           destruct (sl_writer (es_slots st (cld_slot cp k0 x))) as [[q0 e0]|]; [|reflexivity];
           destruct Pw as [-> _]; fold n in Hw; rewrite (proj2 (Nat.eqb_neq (cld_role cp k0 c0) (2 * n)) ltac:(unfold cld_role, n, cld_n_roles_cta; nia)) in *; exact Hw
          |unfold knows_readers; rewrite HslA, (Hsl_priv k0 c0 x Hk0 Hc0 (or_intror Hx)), HkaA; exact Hr].
    - intros r0 Hr0; rewrite HpA_oth by exact Hr0; apply RothW; intros k0 c0 Hin; destruct (proj1 (Hall_in k0 c0) Hin) as [Hk0 Hc0]; exact (Hr0 k0 c0 Hk0 Hc0).
  Qed.

  (** Full chunk step: producer + TMA completions + consumer compute + optional [keep = 1]
      release + optional [keep = 0] release! *)
  Lemma cksched_chunk : forall t ck clean st ks p tail_p tail_c,
    t < cldp_T P -> ck < cldp_C P ->
    let g := t * cldp_C P + ck in
    cld_inv cp P st p ->
    lock_k_inv cp g (ck =? 0) clean st ks ->
    (forall k0, k0 < 2 -> p (cld_prod cp k0) = cld_prod_chunk_acts cp P k0 t ck ++ tail_p k0) ->
    (forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp -> p (cld_role cp k0 c0) = cld_cons_chunk_acts cp P k0 c0 t ck ++ tail_c k0 c0) ->
    exists tr st' ks' p',
      cksched st ks p tr st' ks' p' /\
      cld_inv cp P st' p' /\
      lock_k_inv cp (S g) (ck =? cldp_C P - 1) clean st' ks' /\
      (forall k0, k0 < 2 -> p' (cld_prod cp k0) = tail_p k0) /\
      (forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp -> p' (cld_role cp k0 c0) = tail_c k0 c0).
  Proof.
    intros t ck clean st ks p tail_p tail_c Ht Hck g Hinv Hlk Hpp Hpc.
    assert (HR : 2 <= R) by (unfold R; exact (cld_HR cp Hwf)).
    (* 1. Both producers + TMA completions *)
    destruct (cksched_both_prods_and_tmas cp P Hwf Hpok t ck clean st ks p (tail_p 0) (tail_p 1)
                Ht Hck Hinv Hlk (Hpp 0 ltac:(lia)) (Hpp 1 ltac:(lia)))
      as (tr1 & st1 & ks1 & p1 & Hck1 & Hinv1 & Hmk1 & Hpp1_0 & Hpp1_1 & Hoth1).
    (* 2. All consumers compute *)
    set (s := g mod R).
    set (tail_c1 := fun k0 c0 =>
      (if negb (ck =? 0) then [ActWgmmaWait (cld_role cp k0 c0) 1] ++ cld_cons_release_acts cp k0 c0 ((g - 1) mod R) else []) ++
      (if ck =? cldp_C P - 1 then [ActWgmmaWait (cld_role cp k0 c0) 0] ++ cld_cons_release_acts cp k0 c0 s else []) ++
      tail_c k0 c0).
    assert (Hpc1 : forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp ->
      p1 (cld_role cp k0 c0) = cldp_cons_chunk_pre P k0 c0 t ck ++
        [ActMbarTryWait (cld_role cp k0 c0) (cld_mfull cp k0 s) (Nat.odd (g / R)) false;
         ActWgmmaFence (cld_role cp k0 c0)] ++
        cldp_cons_chunk_iss P k0 c0 t ck ++ [ActWgmmaCommit (cld_role cp k0 c0)] ++
        cldp_cons_chunk_mid P k0 c0 t ck ++ tail_c1 k0 c0).
    { intros k0 c0 Hk0 Hc0; rewrite Hoth1 by (unfold cld_prod, cld_role, cld_n_roles_cta; destruct k0 as [|[|?]]; lia);
        rewrite Hpc by assumption; unfold cld_cons_chunk_acts, tail_c1, s, g, R; rewrite <- !app_assoc; reflexivity. }
    destruct (cksched_cons_compute_all t ck clean st1 ks1 p1 tail_c1 Ht Hck Hinv1 Hmk1 Hpc1)
      as (tr2 & st2 & ks2 & p2 & Hck2 & Hinv2 & Hgk2 & Hpc2 & Hoth2).
    assert (Hpp2 : forall k0, k0 < 2 -> p2 (cld_prod cp k0) = tail_p k0).
    { intros k0 Hk0; rewrite Hoth2 by (intros k1 c1 Hk1 Hc1; unfold cld_prod, cld_role, cld_n_roles_cta; destruct k0 as [|[|?]]; destruct k1 as [|[|?]]; lia);
        destruct k0 as [|[|?]]; [exact Hpp1_0 | exact Hpp1_1 | lia]. }
    (* 3. Optional keep = 1 release when ck > 0 *)
    assert (Hrel1 : exists tr3 st3 ks3 p3,
      cksched st2 ks2 p2 tr3 st3 ks3 p3 /\ cld_inv cp P st3 p3 /\
      gen_k_inv (S g) g [s] clean st3 ks3 /\
      (forall k0, k0 < 2 -> p3 (cld_prod cp k0) = tail_p k0) /\
      (forall k0 c0, k0 < 2 -> c0 < cld_n_cons cp ->
        p3 (cld_role cp k0 c0) =
          (if ck =? cldp_C P - 1 then [ActWgmmaWait (cld_role cp k0 c0) 0] ++ cld_cons_release_acts cp k0 c0 s else []) ++ tail_c k0 c0)).
    { destruct (Nat.eqb_spec ck 0) as [Hck0 | Hck_pos].
      - exists [], st2, ks2, p2; split_and; try assumption; [apply CksNil].
      - assert (Hg_pos : 1 <= g) by (unfold g; lia).
        assert (Hrev_r1 : rev_of R (S g) ((g - 1) mod R) = S (rev_of R (g - 1) ((g - 1) mod R))).
        { replace (S g) with (S (S (g - 1))) by lia.
          assert (Hnes : (g - 1) mod R <> (S (g - 1)) mod R).
          { intro Heq.
            assert (Hs1 : (g - 1) mod R < R) by (apply Nat.mod_upper_bound; lia).
            destruct (Nat.eqb_spec ((g - 1) mod R) (R - 1)) as [Htop | Hntop].
            - replace (S (g - 1)) with ((g - 1) / R * R + R) in Heq by (pose proof (Nat.div_mod (g - 1) R ltac:(lia)); lia).
              replace ((g - 1) / R * R + R) with (S ((g - 1) / R) * R) in Heq by lia.
              rewrite Nat.Div0.mod_mul in Heq; lia.
            - assert (Hm : (S (g - 1)) mod R = S ((g - 1) mod R)).
              { replace (S (g - 1)) with ((g - 1) / R * R + S ((g - 1) mod R)) by (pose proof (Nat.div_mod (g - 1) R ltac:(lia)); lia).
                rewrite Nat.add_comm, Nat.Div0.mod_add, Nat.mod_small by lia; reflexivity. }
              lia. }
          unfold R in *; rewrite (rev_of_step_other cp P Hwf (S (g - 1)) ((g - 1) mod cld_R cp) ltac:(apply Nat.mod_upper_bound; lia) Hnes).
          apply (rev_of_step_same cp P Hwf (g - 1)). }
        destruct (cksched_cons_release_all (S g) (g - 1) [s] clean st2 ks2 p2
                    (fun k0 c0 => (if ck =? cldp_C P - 1 then [ActWgmmaWait (cld_role cp k0 c0) 0] ++ cld_cons_release_acts cp k0 c0 s else []) ++ tail_c k0 c0)
                    Hrev_r1 Hinv2 Hgk2)
          as (tr3 & st3 & ks3 & p3 & Hck3 & Hinv3 & Hgk3 & Hpc3 & Hoth3).
        + intros k0 c0 Hk0 Hc0; rewrite Hpc2 by assumption; unfold tail_c1; rewrite ?(proj2 (Nat.eqb_neq _ _) Hck_pos); cbn [negb app]; rewrite <- ?app_assoc; reflexivity.
        + replace (S (g - 1)) with g in Hgk3 by lia.
          exists tr3, st3, ks3, p3; split_and; try assumption.
          intros k0 Hk0; rewrite Hoth3 by (intros k1 c1 Hk1 Hc1; unfold cld_prod, cld_role, cld_n_roles_cta; destruct k0 as [|[|?]]; destruct k1 as [|[|?]]; lia); apply Hpp2; exact Hk0. }
    destruct Hrel1 as (tr3 & st3 & ks3 & p3 & Hck3 & Hinv3 & Hgk3 & Hpp3 & Hpc3).
    (* 4. Optional keep = 0 release when ck = C - 1 *)
    destruct (Nat.eqb_spec ck (cldp_C P - 1)) as [Hlast | Hnlast].
    - assert (Hrev_r0 : rev_of R (S g) (g mod R) = S (rev_of R g (g mod R))) by (unfold R; apply (rev_of_step_same cp P Hwf g)).
      destruct (cksched_cons_release_all (S g) g [] clean st3 ks3 p3 tail_c Hrev_r0 Hinv3 Hgk3
                  ltac:(intros k0 c0 Hk0 Hc0; rewrite (Hpc3 k0 c0 Hk0 Hc0), ?(proj2 (Nat.eqb_eq _ _) Hlast); cbn [app]; rewrite <- ?app_assoc; reflexivity))
        as (tr4 & st4 & ks4 & p4 & Hck4 & Hinv4 & Hgk4 & Hpc4 & Hoth4).
      exists (tr1 ++ tr2 ++ tr3 ++ tr4), st4, ks4, p4; split_and; try assumption.
      + eapply cksched_trans; [exact Hck1 | eapply cksched_trans; [exact Hck2 | eapply cksched_trans; [exact Hck3 | exact Hck4]]].
      + exact (gen_k_inv_to_lock (S g) true clean st4 ks4 Hgk4).
      + intros k0 Hk0; rewrite Hoth4 by (intros k1 c1 Hk1 Hc1; unfold cld_prod, cld_role, cld_n_roles_cta; destruct k0 as [|[|?]]; destruct k1 as [|[|?]]; lia); apply Hpp3; exact Hk0.
    - exists (tr1 ++ tr2 ++ tr3), st3, ks3, p3; split_and; try assumption.
      + eapply cksched_trans; [exact Hck1 | eapply cksched_trans; [exact Hck2 | exact Hck3]].
      + apply (gen_k_inv_to_lock (S g) false clean st3 ks3); cbn; rewrite Nat.sub_0_r; exact Hgk3.
  Qed.

End CldKnowEnd.

