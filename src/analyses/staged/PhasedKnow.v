(** * Parameterized S3 multi-role producer/consumer [thread_phased] and [pc_program_sound] (KCert #1706 Wave 3)

    Reusable proof engine for Hopper warp-specialized S3 kernels (1C+1P, 2C+1P, ..., nC+1P,
    arbitrary positive warp-aligned producer thread count, ring depth R >= 2, SS or Option A
    RS generic-read + [fence.proxy.async] mode, pipelined [wait_group 1] + tile-end [wait_group 0]
    drain, optional trailing producer-drain barrier).

    Combines [PhasedSafeCons.pc_program_safe] ([bridge_safe]) with the lockstep witness schedule
    [pc_program_phased] ([thread_phased]) to produce [pc_program_sound], directly discharging the
    hypotheses of [PtxEpochBridge.ptx_epoch_bridge]. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge.
From Kcert.Analyses.staged Require Export PhasedRingDef.
From Kcert.Analyses.staged Require Import PhasedSafe PhasedSafeSteps PhasedSafeCons.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Arguments Nat.mul _ _ : simpl never.

Section PhasedProof.
  Variable rp : pc_ring_params.
  Variable P : pc_program.
  Hypothesis Hwf : pc_ring_wf rp.
  Hypothesis Hpok : pc_program_ok rp P.

  Let HR := pcr_HR rp Hwf.
  Let Hcons := pcr_Hcons rp Hwf.
  Let Hir := pcr_Hinit_role rp Hwf.

  (** ** Schedule composition and monotonicity helpers *)

  Inductive ksched : epoch_state -> kstate -> role_progs -> list (epoch_action * nat) -> epoch_state -> kstate -> role_progs -> Prop :=
  | KSNil : forall st ks p, ksched st ks p [] st ks p
  | KSCons : forall st ks p a st1 p1 tr st2 ks2 p2,
      bridge_ready st p a p1 -> epoch_step st a = Some st1 -> needs_met st ks a = true ->
      ksched st1 (teach st st1 ks a) p1 tr st2 ks2 p2 ->
      ksched st ks p ((a, act_phase st a) :: tr) st2 ks2 p2.

  Lemma ksched_to_know : forall st0 ks0 p0 tr st1 ks1 p1,
    ksched st0 ks0 p0 tr st1 ks1 p1 -> know_sched st0 ks0 p0 tr st1 p1.
  Proof.
    intros st0 ks0 p0 tr st1 ks1 p1 H; induction H; [constructor|econstructor; eassumption].
  Qed.

  Lemma nat_in_list_false_iff : forall x l, nat_in_list x l = false <-> ~ In x l.
  Proof.
    intros x l; destruct (nat_in_list x l) eqn:E;
      [apply nat_in_list_true_iff in E; split; [discriminate|tauto]
      |split; [intros _ Hin; apply nat_in_list_true_iff in Hin; congruence|intros _; reflexivity]].
  Qed.

  Lemma count_of_join_le_r : forall a b1 b2 g,
    count_of b1 g <= count_of b2 g ->
    count_of (know_join a b1) g <= count_of (know_join a b2) g.
  Proof.
    induction a as [|[f n] a IH]; intros b1 b2 g Hle; [exact Hle|].
    cbn [know_join fold_left fst snd]; apply IH.
    destruct (fact_eqb f g) eqn:Ef.
    - apply fact_eqb_eq in Ef; subst; rewrite !count_of_learn_same; lia.
    - assert (Hne : g <> f) by (intro; subst; rewrite fact_eqb_refl in Ef; discriminate);
      rewrite !count_of_learn_other by exact Hne; exact Hle.
  Qed.

  Definition fence_proxy_fold (r : role_id) (st : epoch_state) : epoch_state :=
    fold_left (fun acc s0 =>
      let sl := es_slots acc s0 in
      match sl_proxy sl, sl_writer sl with
      | VisGeneric, Some (wr, we) =>
          if (wr =? r) && vc_happens_after (rs_vc (es_roles st r)) wr we
          then upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl))
          else acc
      | _, _ => acc
      end) (seq 0 (es_n_slots st)) st.

  Lemma fence_proxy_fold_meta : forall r st,
    let st' := fence_proxy_fold r st in
    es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
    es_role_threads st' = es_role_threads st /\ es_roles st' = es_roles st /\
    es_mbars st' = es_mbars st /\ es_mbar_ids st' = es_mbar_ids st /\
    es_bars st' = es_bars st /\ es_syncs st' = es_syncs st /\ es_unfenced st' = es_unfenced st.
  Proof. intros r st; apply fold_fence_proxy_meta_gen. Qed.

  Lemma fence_proxy_fold_slot : forall r st x,
    es_slots (fence_proxy_fold r st) x =
    if x <? es_n_slots st then
      let sl := es_slots st x in
      match sl_proxy sl, sl_writer sl with
      | VisGeneric, Some (wr, we) =>
          if (wr =? r) && vc_happens_after (rs_vc (es_roles st r)) wr we
          then mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl)
          else sl
      | _, _ => sl
      end
    else es_slots st x.
  Proof.
    intros r st x; unfold fence_proxy_fold; rewrite fold_fence_proxy_slot_gen by apply seq_NoDup.
    destruct (Nat.ltb_spec x (es_n_slots st)) as [Hlt|Hge];
      [rewrite (proj2 (nat_in_list_true_iff _ _) (proj2 (in_seq (es_n_slots st) 0 x) ltac:(lia))); reflexivity
      |destruct (nat_in_list x (seq 0 (es_n_slots st))) eqn:Ein; [apply nat_in_list_true_iff, in_seq in Ein; lia|reflexivity]].
  Qed.

  Lemma ksched_trans : forall st0 ks0 p0 tr1 st1 ks1 p1 tr2 st2 ks2 p2,
    ksched st0 ks0 p0 tr1 st1 ks1 p1 ->
    ksched st1 ks1 p1 tr2 st2 ks2 p2 ->
    ksched st0 ks0 p0 (tr1 ++ tr2) st2 ks2 p2.
  Proof.
    intros st0 ks0 p0 tr1 st1 ks1 p1 tr2 st2 ks2 p2 H1 H2.
    induction H1; [exact H2|cbn [app]; econstructor; eauto].
  Qed.

  Lemma ksched_one : forall st ks p a st1 p1,
    bridge_ready st p a p1 -> epoch_step st a = Some st1 -> needs_met st ks a = true ->
    ksched st ks p [(a, act_phase st a)] st1 (teach st st1 ks a) p1.
  Proof. intros; econstructor; [eassumption|eassumption|eassumption|constructor]. Qed.

  (** Helper: executing a list of scalar actions for role [r] leaves [ks] and all other state unchanged *)
  Lemma ksched_sc_list : forall r l st ks p tail,
    es_n_roles st = n_roles rp -> es_role_threads st = pc_threads rp ->
    r < n_roles rp ->
    forallb (is_sc_r r) l = true ->
    p r = l ++ tail ->
    (forall rg, In (ActScalarRegRead r rg) l \/ In (ActScalarRegWrite r rg) l -> reg_in_flight (es_roles st r) rg = false) ->
    exists tr st1 p1,
      ksched st ks p tr st1 ks p1 /\
      p1 r = tail /\ (forall q, q <> r -> p1 q = p q) /\
      es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
      es_role_threads st1 = es_role_threads st /\ es_slots st1 = es_slots st /\
      es_mbars st1 = es_mbars st /\ es_bars st1 = es_bars st /\ es_unfenced st1 = es_unfenced st /\
      (forall q, rs_vc (es_roles st1 q) = rs_vc (es_roles st q) /\
                 rs_wgmma_queue (es_roles st1 q) = rs_wgmma_queue (es_roles st q) /\
                 rs_wgmma_pending_smem (es_roles st1 q) = rs_wgmma_pending_smem (es_roles st q) /\
                 rs_wgmma_pending_regs (es_roles st1 q) = rs_wgmma_pending_regs (es_roles st q)) /\
      (forall q, q <> r -> es_roles st1 q = es_roles st q) /\
      (forall rg, In rg (rs_wgmma_touched_regs (es_roles st1 r)) ->
        In rg (rs_wgmma_touched_regs (es_roles st r)) \/ In (ActScalarRegWrite r rg) l) /\
      es_syncs st1 = es_syncs st /\
      (forall q, rs_bulk_queue (es_roles st1 q) = rs_bulk_queue (es_roles st q) /\
                 rs_bulk_pending (es_roles st1 q) = rs_bulk_pending (es_roles st q)).
  Proof.
    intros r l. induction l as [|a l IH]; intros st ks p tail Hnr Hth Hr Hsc Hpr Hnif.
    - exists [], st, p; split; [constructor|split; [exact Hpr|split; [auto|repeat split; auto]]].
    - cbn [forallb app] in Hsc, Hpr; apply andb_prop in Hsc as [Ha Hl].
      destruct (sc_step_ok rp Hwf st r a Hnr Hth Hr Ha) as (Hawf & st1 & Hst1 & E1 & E2 & E3 & E4 & E5 & E6 & E6s & E7 & E8 & E9 & E10).
      { intros rg [->| ->]; apply Hnif; [left; left; reflexivity|right; left; reflexivity]. }
      assert (Hnm : needs_met st ks a = true) by (destruct a; try discriminate; reflexivity).
      assert (Htc : teach st st1 ks a = ks) by (destruct a; try discriminate; reflexivity).
      assert (Hrd : bridge_ready st p a (set_prog p r (l ++ tail)))
        by (eapply ReadyRole; [exact Hpr|apply act_role_sc; exact Ha]).
      destruct (IH st1 ks (set_prog p r (l ++ tail)) tail ltac:(congruence) ltac:(congruence) Hr Hl
                   ltac:(unfold set_prog; rewrite Nat.eqb_refl; reflexivity)) as (tr2 & st2 & p2 & Hk2 & Hp2r & Hp2o & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F6s & Fbq).
      { intros rg Hrg; destruct (E8 r) as (_ & Q1 & _ & Q3 & _); unfold reg_in_flight; rewrite Q1, Q3;
        apply Hnif; destruct Hrg as [H|H]; [left; right; exact H|right; right; exact H]. }
      exists ((a, act_phase st a) :: tr2), st2, p2.
      split; [econstructor; [exact Hrd|exact Hst1|exact Hnm|rewrite Htc; exact Hk2]|].
      split; [exact Hp2r|split; [intros q Hq; rewrite Hp2o by exact Hq; unfold set_prog; rewrite (proj2 (Nat.eqb_neq q r) Hq); reflexivity|]].
      split; [congruence|split; [congruence|split; [congruence|split; [congruence|]]]].
      split; [congruence|split; [congruence|split; [congruence|]]].
      split. { intros q; destruct (F8 q) as (A1 & A2 & A3 & A4); destruct (E8 q) as (B1 & B2 & B3 & B4 & _); repeat split; congruence. }
      split; [intros q Hq; rewrite F9, E9 by exact Hq; reflexivity|].
      split.
      + intros rg Hrg; destruct (F10 rg Hrg) as [Hin1|Hin2]; [|right; right; exact Hin2].
        destruct (E10 rg Hin1) as [Hin0| ->]; [left; exact Hin0|right; left; reflexivity].
      + split; [congruence|intros q; destruct (Fbq q) as [A5 A6]; destruct (E8 q) as (_ & _ & _ & _ & B5 & B6); split; congruence].
  Qed.

  (** ** Current-fact upper bound for [kbound] *)

  Definition cur_bound (st : epoch_state) (ks : kstate) (f : fact) : nat :=
    match f with
    | FAcc r => own_epoch st r
    | FFence r => kn_fence ks r
    | FPhase m => phase_of st m
    end.

  Definition ks_bounded (st : epoch_state) (ks : kstate) : Prop :=
    (forall r, kbound (cur_bound st ks) (kn_all ks r) /\ kbound (cur_bound st ks) (kn_lead ks r)) /\
    (forall m, kbound (cur_bound st ks) (kn_now ks m) /\ kbound (cur_bound st ks) (kn_done ks m)) /\
    (forall s, kbound (cur_bound st ks) (kn_rf ks s)).

  Lemma cur_bound_mono : forall st1 ks1 st2 ks2,
    (forall r, own_epoch st1 r <= own_epoch st2 r) ->
    (forall r, kn_fence ks1 r <= kn_fence ks2 r) ->
    (forall m, phase_of st1 m <= phase_of st2 m) ->
    forall f, cur_bound st1 ks1 f <= cur_bound st2 ks2 f.
  Proof. intros st1 ks1 st2 ks2 H1 H2 H3 [r|r|m]; cbn; auto. Qed.

  Lemma kbound_role_gives : forall st ks r,
    kbound (cur_bound st ks) (kn_lead ks r) ->
    kbound (cur_bound st ks) (role_gives st ks r).
  Proof.
    intros st ks r H. unfold role_gives.
    apply kbound_learn; [apply kbound_learn; [exact H|cbn; lia]|cbn; lia].
  Qed.

  (** ** Lockstep chunk-boundary invariant [lock_inv g st ks p] *)

  Definition full_ph_at (g s : nat) : nat := rev_of (pcr_R rp) g s.
  Definition empty_ph_at (g s : nat) : nat :=
    if has_prev_of (pcp_drain P) g then rev_of (pcr_R rp) (g - 1) s else rev_of (pcr_R rp) g s.

  Definition mbar_init_known (ks : kstate) (k : know) : Prop :=
    forall s, s < pcr_R rp ->
      knows_mbar ks k (m_full s) = true /\ knows_mbar ks k (m_empty rp s) = true /\
      (pcr_conv_mode rp = true -> knows_mbar ks k (m_raw rp s) = true).

  Definition cons_priv_know (g : nat) (st : epoch_state) (ks : kstate) (c : role_id) : Prop :=
    (forall vs, pcr_vote_slot rp c = Some vs -> cons_vote_idle P st c vs g) /\
    rs_bulk_queue (es_roles st c) = [] /\
    rs_bulk_pending (es_roles st c) = [] /\
    (forall x, In x (pcr_bulk_slots rp c) ->
      bulk_slot_idle st c x /\
      (match sl_writer (es_slots st x) with
       | None => True
       | Some (wr, we) => wr = c /\ we <= count_of (kn_all ks c) (FAcc c)
       end) /\
      (forall rr re, In (rr, re) (sl_readers (es_slots st x)) ->
        rr = c /\ re <= count_of (kn_all ks c) (FAcc c))) /\
    ((pcr_vote_slot rp c <> None \/ pcr_bulk_slots rp c <> []) ->
      es_bars st (cons_bar c) = None \/ es_bars st (cons_bar c) = Some ([c], 128)).

  Definition stage_written_know (st : epoch_state) (ks : kstate) (s ph0 : nat) (mbf : mbar_record) (x : slot_id) : Prop :=
    sl_proxy (es_slots st x) = VisBoth /\
    if pcr_conv_mode rp then
      exists we pf cvc,
        sl_writer (es_slots st x) = Some (prod_role rp, we) /\
        kn_px ks x = Some (prod_role rp, pf) /\
        mb_completed_vcs mbf ph0 = Some cvc /\
        we <= cvc (prod_role rp) /\
        we <= count_of (kn_done ks (m_full s)) (FAcc (prod_role rp)) /\
        pf <= count_of (kn_done ks (m_full s)) (FFence (prod_role rp)) /\
        (forall n0, In (FFence (prod_role rp), n0) (kn_rf ks x) ->
          n0 <= count_of (kn_done ks (m_full s)) (FFence (prod_role rp))) /\
        (forall c, c < pcr_n_cons rp ->
          ph0 < count_of (kn_all ks c) (FPhase (m_full s)) ->
          we <= count_of (kn_all ks c) (FAcc (prod_role rp)) /\
          pf <= count_of (kn_all ks c) (FFence (prod_role rp)) /\
          (forall n0, In (FFence (prod_role rp), n0) (kn_rf ks x) ->
            n0 <= count_of (kn_all ks c) (FFence (prod_role rp))))
    else
      exists we cvc,
        sl_writer (es_slots st x) = Some (env_role rp, we) /\
        mb_completed_vcs mbf ph0 = Some cvc /\
        we <= cvc (env_role rp) /\
        find (fun e => fst e =? we) (kn_env ks) = Some (we, (m_full s, S ph0)).

  Definition stage_mraw_know (st : epoch_state) (ks : kstate) (s fp : nat) : Prop :=
    pcr_conv_mode rp = true ->
    exists mbr,
      es_mbars st (m_raw rp s) = Some mbr /\
      mb_init_arrivals mbr = 1 /\ mb_init_role mbr = pcr_init_role rp /\ mb_fenced_init mbr = true /\
      (forall r, r < n_roles rp -> mb_init_vc mbr (pcr_init_role rp) <= rs_vc (es_roles st r) (pcr_init_role rp)) /\
      mb_phase mbr = fp /\ mb_arrived mbr = 0 /\ mb_pending_tx mbr = 0 /\ mb_issued_tmas mbr = 0 /\ mb_completed_tmas mbr = 0 /\ mb_phase_slots mbr = [] /\
      (forall ph, ph < fp -> exists cvc, mb_completed_vcs mbr ph = Some cvc) /\
      (forall ph cvc, mb_completed_vcs mbr ph = Some cvc -> cvc (env_role rp) <= rs_vc (es_roles st (env_role rp)) (env_role rp)) /\
      count_of (kn_all ks (prod_role rp)) (FPhase (m_raw rp s)) = fp /\
      count_of (kn_lead ks (prod_role rp)) (FPhase (m_raw rp s)) = fp.

  Definition lock_inv (g : nat) (st : epoch_state) (ks : kstate) (p : role_progs) : Prop :=
    g <= pcp_total P /\
    es_n_roles st = n_roles rp /\
    es_n_slots st = pcr_n_slots rp /\
    es_role_threads st = pc_threads rp /\
    (es_bars st 0 = Some (all_roles rp, total_threads rp) /\
     prod_bar_ok rp st /\
     rs_bulk_queue (es_roles st (prod_role rp)) = [] /\
     rs_bulk_pending (es_roles st (prod_role rp)) = [] /\
     (forall c, c < pcr_n_cons rp -> cons_priv_know g st ks c)) /\
    es_unfenced st = [] /\
    (forall x, sl_proxy (es_slots st x) <> VisGeneric) /\
    ks_bounded st ks /\
    (forall r f, count_of (kn_all ks r) f <= count_of (kn_lead ks r) f) /\
    (forall x f0 n0, In (f0, n0) (kn_rf ks x) ->
      exists r0, f0 = FFence r0 /\
        (r0 < pcr_n_cons rp \/ (pcr_conv_mode rp = true /\ r0 = prod_role rp)) /\
        n0 <= kn_fence ks r0) /\
    (* Programs: every role is at the start of chunk [g] *)
    (forall r, n_roles rp <= r -> p r = []) /\
    p (prod_role rp) = prod_chunks_from rp P g ++ role_tail_full rp P (prod_role rp) /\
    (forall c, c < pcr_n_cons rp -> p c = cons_chunks_from rp P c g ++ role_tail_full rp P c) /\
    (* WGMMA queues *)
    (rs_wgmma_queue (es_roles st (prod_role rp)) = [] /\
     rs_wgmma_pending_smem (es_roles st (prod_role rp)) = [] /\
     rs_wgmma_pending_regs (es_roles st (prod_role rp)) = []) /\
    (forall c, c < pcr_n_cons rp ->
      rs_wgmma_pending_smem (es_roles st c) = [] /\
      rs_wgmma_pending_regs (es_roles st c) = [] /\
      (if (g <? pcp_total P) && has_prev_of (pcp_drain P) g then
         exists grp, rs_wgmma_queue (es_roles st c) = [grp] /\
           Forall (fun x => In x (pcr_stage_slots rp ((g - 1) mod pcr_R rp))) (wg_smem_slots grp) /\
           Forall (fun rg => In rg (pcr_AR rp)) (wg_regs grp)
       else rs_wgmma_queue (es_roles st c) = [])) /\
    (* Mbar init knowledge *)
    (forall s, s < pcr_R rp ->
      exists e_ir, kn_init ks (m_full s) = Some (pcr_init_role rp, e_ir, 1) /\
                   kn_init ks (m_empty rp s) = Some (pcr_init_role rp, e_ir, 1) /\
                   (pcr_conv_mode rp = true -> kn_init ks (m_raw rp s) = Some (pcr_init_role rp, e_ir, 1))) /\
    (forall r, r < n_roles rp -> mbar_init_known ks (kn_all ks r) /\ mbar_init_known ks (kn_lead ks r)) /\
    (forall m, mbar_not_in_prefix rp (pcr_R rp) m -> es_mbars st m = None) /\
    (* Per-stage state and knowledge *)
    forall s, s < pcr_R rp ->
      let fp := full_ph_at g s in
      let ep := empty_ph_at g s in
      exists mbf mbe,
        es_mbars st (m_full s) = Some mbf /\
        es_mbars st (m_empty rp s) = Some mbe /\
        mb_init_arrivals mbf = m_full_arrivals rp /\ mb_init_role mbf = pcr_init_role rp /\ mb_fenced_init mbf = true /\
        mb_init_arrivals mbe = 128 * pcr_n_cons rp /\ mb_init_role mbe = pcr_init_role rp /\ mb_fenced_init mbe = true /\
        (forall r, r < n_roles rp ->
          mb_init_vc mbf (pcr_init_role rp) <= rs_vc (es_roles st r) (pcr_init_role rp) /\
          mb_init_vc mbe (pcr_init_role rp) <= rs_vc (es_roles st r) (pcr_init_role rp)) /\
        mb_phase mbf = fp /\ mb_arrived mbf = 0 /\ mb_pending_tx mbf = 0 /\ mb_issued_tmas mbf = 0 /\ mb_completed_tmas mbf = 0 /\ mb_phase_slots mbf = [] /\
        mb_phase mbe = ep /\ mb_arrived mbe = 0 /\ mb_pending_tx mbe = 0 /\ mb_issued_tmas mbe = 0 /\ mb_completed_tmas mbe = 0 /\ mb_phase_slots mbe = [] /\
        (forall ph, ph < fp -> exists cvc, mb_completed_vcs mbf ph = Some cvc) /\
        (forall ph cvc, mb_completed_vcs mbf ph = Some cvc -> cvc (env_role rp) <= rs_vc (es_roles st (env_role rp)) (env_role rp)) /\
        (forall ph, ph < ep -> exists cvc, mb_completed_vcs mbe ph = Some cvc) /\
        (* Producer and consumer knowledge of stage s *)
        (count_of (kn_lead ks (prod_role rp)) (FPhase (m_empty rp s)) >= fp - 1 /\ stage_mraw_know st ks s fp) /\
        (ep > 0 -> count_of (kn_done ks (m_empty rp s)) (FPhase (m_empty rp s)) = ep /\
                   count_of (kn_done ks (m_empty rp s)) (FPhase (m_full s)) >= ep) /\
        (forall c, c < pcr_n_cons rp -> count_of (kn_all ks c) (FPhase (m_full s)) = fp /\
                                        count_of (kn_all ks c) (FPhase (m_empty rp s)) >= fp - 1) /\
        (* VC ordering *)
        (forall c ph cvc, c < pcr_n_cons rp -> ph < fp -> mb_completed_vcs mbf ph = Some cvc ->
          forall q, cvc q <= rs_vc (es_roles st c) q) /\
        (forall ph cvc, ph < ep -> mb_completed_vcs mbf ph = Some cvc ->
          exists cvce, mb_completed_vcs mbe ph = Some cvce /\ forall q, cvc q <= cvce q) /\
        (* Slots of stage s *)
        (forall x, In x (pcr_stage_slots rp s) ->
          owner_eq_wgmma rp st x (sl_owner (es_slots st x)) /\
          (forall rr re, In (rr, re) (sl_readers (es_slots st x)) -> rr < pcr_n_cons rp /\ re <= own_epoch st rr) /\
          (fp = 0 -> sl_writer (es_slots st x) = None /\ sl_proxy (es_slots st x) = VisNone /\
                     sl_readers (es_slots st x) = [] /\ kn_rf ks x = []) /\
          (forall ph0, fp = S ph0 -> stage_written_know st ks s ph0 mbf x) /\
          (ep = fp ->
            (forall rr re, In (rr, re) (sl_readers (es_slots st x)) ->
              rr < pcr_n_cons rp /\ ep > 0 /\
              knows (kn_done ks (m_empty rp s)) (FAcc rr) re = true /\
              exists cvce, mb_completed_vcs mbe (ep - 1) = Some cvce /\ re <= cvce rr) /\
            (forall f0 n0, In (f0, n0) (kn_rf ks x) ->
              ep > 0 /\ knows (kn_done ks (m_empty rp s)) f0 n0 = true) /\
            (pcr_conv_mode rp = true -> forall ph0, fp = S ph0 ->
              match sl_writer (es_slots st x), kn_px ks x with
              | Some (wr, we), Some (pr, pf) =>
                  wr = prod_role rp /\ pr = prod_role rp /\
                  knows (kn_done ks (m_empty rp s)) (FAcc (prod_role rp)) we = true /\
                  knows (kn_done ks (m_empty rp s)) (FFence (prod_role rp)) pf = true
              | _, _ => False
              end))).

  (** ** Helper lemmas on [kn_done] / [knows_mbar] / [mbar_init_known] *)

  Lemma knows_mbar_mono : forall ks1 ks2 k1 k2 m,
    kn_init ks2 m = kn_init ks1 m ->
    (forall f, count_of k1 f <= count_of k2 f) ->
    knows_mbar ks1 k1 m = true -> knows_mbar ks2 k2 m = true.
  Proof.
    intros ks1 ks2 k1 k2 m Hi Hle H. unfold knows_mbar in *. rewrite Hi.
    destruct (kn_init ks1 m) as [[[r e] n]|]; [|discriminate].
    apply andb_prop in H as [H1 H2]; apply knows_iff in H1; apply knows_iff in H2.
    apply andb_true_intro; split; apply knows_iff; [eapply Nat.le_trans; [exact H1|apply Hle]|eapply Nat.le_trans; [exact H2|apply Hle]].
  Qed.

  Lemma mbar_init_known_mono : forall ks1 ks2 k1 k2,
    (forall s, s < pcr_R rp ->
      kn_init ks2 (m_full s) = kn_init ks1 (m_full s) /\
      kn_init ks2 (m_empty rp s) = kn_init ks1 (m_empty rp s) /\
      (pcr_conv_mode rp = true -> kn_init ks2 (m_raw rp s) = kn_init ks1 (m_raw rp s))) ->
    (forall f, count_of k1 f <= count_of k2 f) ->
    mbar_init_known ks1 k1 -> mbar_init_known ks2 k2.
  Proof.
    intros ks1 ks2 k1 k2 Hi Hle H s Hs. destruct (Hi s Hs) as (Hf & He & Hr); destruct (H s Hs) as (Kf & Ke & Kr).
    split; [eapply knows_mbar_mono; eassumption|split; [eapply knows_mbar_mono; eassumption|intro Ec; eapply knows_mbar_mono; [exact (Hr Ec)|exact Hle|exact (Kr Ec)]]].
  Qed.

  Lemma synced_since_app : forall pref log k r1 r2,
    k <= length log -> synced_since log k r1 r2 = true ->
    synced_since (pref ++ log) k r1 r2 = true.
  Proof.
    induction pref as [|h t IH]; intros log k r1 r2 Hk Hs; [exact Hs|].
    cbn [app]; apply synced_since_cons_mono; [rewrite length_app; lia|apply IH; assumption].
  Qed.

  Lemma cons_priv_know_frame : forall g1 g2 st1 st2 ks1 ks2 c,
    g1 <= g2 ->
    cons_priv_know g1 st1 ks1 c ->
    (forall vs, pcr_vote_slot rp c = Some vs -> es_slots st2 vs = es_slots st1 vs) ->
    (forall x, In x (pcr_bulk_slots rp c) -> es_slots st2 x = es_slots st1 x) ->
    es_bars st2 (cons_bar c) = es_bars st1 (cons_bar c) ->
    rs_bulk_queue (es_roles st2 c) = rs_bulk_queue (es_roles st1 c) ->
    rs_bulk_pending (es_roles st2 c) = rs_bulk_pending (es_roles st1 c) ->
    rs_vc (es_roles st1 c) c <= rs_vc (es_roles st2 c) c ->
    count_of (kn_all ks1 c) (FAcc c) <= count_of (kn_all ks2 c) (FAcc c) ->
    (exists pref, es_syncs st2 = pref ++ es_syncs st1) ->
    cons_priv_know g2 st2 ks2 c.
  Proof.
    intros g1 g2 st1 st2 ks1 ks2 c Hgle (Hv & Qb1 & Qb2 & Hbi & Hbr) Hvs Hbs Ebar Ebq Ebp Evc Eka [pref Esy].
    split.
    - intros vs Ev; pose proof (cons_vote_idle_mono rp P Hwf st1 c vs g1 g2 Hgle (Hv vs Ev)) as Hv2.
      destruct Hv2 as (W & R & Px & Ow); unfold cons_vote_idle; rewrite (Hvs vs Ev).
      split; [exact W|split; [exact R|split; [exact Px|]]].
      destruct (sl_owner (es_slots st1 vs)) as [|?|? ?|?|?|fb]; try exact Ow.
      destruct Ow as (Fr & Fg & Frd); split; [exact Fr|split; [exact Fg|]].
      rewrite Esy; rewrite forallb_forall in Frd |- *; intros [rr k] Hin; specialize (Frd (rr, k) Hin); cbv beta iota in Frd |- *.
      repeat rewrite andb_true_iff in Frd |- *; destruct Frd as ((H1 & H2) & H3).
      apply Nat.leb_le in H2.
      split; [split; [exact H1|rewrite length_app; apply Nat.leb_le; lia]|apply synced_since_app; assumption].
    - split; [congruence|split; [congruence|split; [|intro Hne; rewrite Ebar; exact (Hbr Hne)]]].
      intros x Hx; destruct (Hbi x Hx) as ((O & Px & W1 & R1) & W2 & R2); rewrite (Hbs x Hx).
      split.
      + unfold bulk_slot_idle; rewrite (Hbs x Hx); split; [exact O|split; [exact Px|split]].
        * destruct (sl_writer (es_slots st1 x)) as [[wr we]|]; [destruct W1; split; [assumption|lia]|exact I].
        * intros rr re Hin; destruct (R1 rr re Hin); split; [assumption|lia].
      + split.
        * destruct (sl_writer (es_slots st1 x)) as [[wr we]|]; [destruct W2; split; [assumption|lia]|exact I].
        * intros rr re Hin; destruct (R2 rr re Hin); split; [assumption|lia].
  Qed.

  Lemma ksched_all_roles_sc : forall (f : role_id -> list epoch_action) (tails : role_id -> list epoch_action) k st ks p,
    k <= n_roles rp ->
    es_n_roles st = n_roles rp -> es_role_threads st = pc_threads rp ->
    (forall r, r < k -> forallb (is_sc_r r) (f r) = true /\ p r = f r ++ tails r /\
      rs_wgmma_queue (es_roles st r) = [] /\ rs_wgmma_pending_regs (es_roles st r) = []) ->
    exists tr st1 p1,
      ksched st ks p tr st1 ks p1 /\
      (forall r, r < k -> p1 r = tails r) /\
      (forall r, k <= r -> p1 r = p r) /\
      es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
      es_role_threads st1 = es_role_threads st /\ es_slots st1 = es_slots st /\
      es_mbars st1 = es_mbars st /\ es_bars st1 = es_bars st /\ es_unfenced st1 = es_unfenced st /\
      (forall q, rs_vc (es_roles st1 q) = rs_vc (es_roles st q) /\
                 rs_wgmma_queue (es_roles st1 q) = rs_wgmma_queue (es_roles st q) /\
                 rs_wgmma_pending_smem (es_roles st1 q) = rs_wgmma_pending_smem (es_roles st q) /\
                 rs_wgmma_pending_regs (es_roles st1 q) = rs_wgmma_pending_regs (es_roles st q)) /\
      es_syncs st1 = es_syncs st /\
      (forall q, rs_bulk_queue (es_roles st1 q) = rs_bulk_queue (es_roles st q) /\
                 rs_bulk_pending (es_roles st1 q) = rs_bulk_pending (es_roles st q)).
  Proof.
    intros f tails. induction k as [|k IH]; intros st ks p Hk Hnr Hth Hall.
    - exists [], st, p; split; [constructor|split; [intros; lia|split; [intros; reflexivity|repeat split; auto]]].
    - destruct (IH st ks p ltac:(lia) Hnr Hth ltac:(intros r Hr; apply Hall; lia))
        as (tr1 & st1 & p1 & Hk1 & Hp1l & Hp1h & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E6s & Ebq).
      destruct (Hall k ltac:(lia)) as (Hsc & Hpk & Hqk & Hrk).
      destruct (ksched_sc_list k (f k) st1 ks p1 (tails k) ltac:(congruence) ltac:(congruence) ltac:(lia) Hsc
                  ltac:(rewrite Hp1h by lia; exact Hpk))
        as (tr2 & st2 & p2 & Hk2 & Hp2k & Hp2o & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & _ & _ & F6s & Fbq).
      { intros rg _; destruct (E8 k) as (_ & Q1 & _ & Q3); apply reg_in_flight_nil; congruence. }
      exists (tr1 ++ tr2), st2, p2.
      split; [eapply ksched_trans; [exact Hk1|exact Hk2]|].
      split; [intros r Hr; destruct (Nat.eq_dec r k) as [->|Hne]; [exact Hp2k|rewrite Hp2o by exact Hne; apply Hp1l; lia]|].
      split; [intros r Hr; rewrite Hp2o by lia; apply Hp1h; lia|].
      split; [congruence|split; [congruence|split; [congruence|split; [congruence|]]]].
      split; [congruence|split; [congruence|split; [congruence|]]].
      split; [intros q; destruct (F8 q) as (A1 & A2 & A3 & A4); destruct (E8 q) as (B1 & B2 & B3 & B4); repeat split; congruence|].
      split; [congruence|intros q; destruct (Fbq q) as [A5 A6]; destruct (Ebq q) as [B5 B6]; split; congruence].
  Qed.

  (** ** Phase 1: Init schedule -> [lock_inv 0] *)

  Lemma ksched_mbar_inits : forall k st p,
    k <= pcr_R rp ->
    es_n_roles st = n_roles rp -> es_n_slots st = pcr_n_slots rp -> es_role_threads st = pc_threads rp ->
    es_unfenced st = [] -> (forall b, es_bars st b = None) -> (forall s, es_slots st s = empty_slot_record) ->
    (forall r, rs_wgmma_queue (es_roles st r) = [] /\ rs_wgmma_pending_smem (es_roles st r) = [] /\ rs_wgmma_pending_regs (es_roles st r) = [] /\
               rs_bulk_queue (es_roles st r) = [] /\ rs_bulk_pending (es_roles st r) = []) ->
    p (pcr_init_role rp) = mbar_init_from rp k ++ [pc_bar0 rp] ++ role_main_acts rp P (pcr_init_role rp) ->
    (forall s, s < k ->
      init_mbar_ok rp st (m_full s) (m_full_arrivals rp) false /\
      init_mbar_ok rp st (m_empty rp s) (128 * pcr_n_cons rp) false /\
      (pcr_conv_mode rp = true -> init_mbar_ok rp st (m_raw rp s) 1 false)) ->
    (forall m, mbar_not_in_prefix rp k m -> es_mbars st m = None) ->
    exists tr st1 p1,
      ksched st kstate0 p tr st1 kstate0 p1 /\
      p1 (pcr_init_role rp) = ActFenceMbarInit (pcr_init_role rp) :: pc_bar0 rp :: role_main_acts rp P (pcr_init_role rp) /\
      (forall r, r <> pcr_init_role rp -> p1 r = p r) /\
      es_n_roles st1 = n_roles rp /\ es_n_slots st1 = pcr_n_slots rp /\ es_role_threads st1 = pc_threads rp /\
      es_unfenced st1 = [] /\ (forall b, es_bars st1 b = None) /\ (forall s, es_slots st1 s = empty_slot_record) /\
      (forall r, rs_wgmma_queue (es_roles st1 r) = [] /\ rs_wgmma_pending_smem (es_roles st1 r) = [] /\ rs_wgmma_pending_regs (es_roles st1 r) = [] /\
                 rs_bulk_queue (es_roles st1 r) = [] /\ rs_bulk_pending (es_roles st1 r) = []) /\
      (forall s, s < pcr_R rp ->
        init_mbar_ok rp st1 (m_full s) (m_full_arrivals rp) false /\
        init_mbar_ok rp st1 (m_empty rp s) (128 * pcr_n_cons rp) false /\
        (pcr_conv_mode rp = true -> init_mbar_ok rp st1 (m_raw rp s) 1 false)) /\
      (forall m, mbar_not_in_prefix rp (pcr_R rp) m -> es_mbars st1 m = None).
  Proof.
    intros k.
    assert (Gen : forall n k0 st p, n = pcr_R rp - k0 -> k0 <= pcr_R rp ->
      es_n_roles st = n_roles rp -> es_n_slots st = pcr_n_slots rp -> es_role_threads st = pc_threads rp ->
      es_unfenced st = [] -> (forall b, es_bars st b = None) -> (forall s, es_slots st s = empty_slot_record) ->
      (forall r, rs_wgmma_queue (es_roles st r) = [] /\ rs_wgmma_pending_smem (es_roles st r) = [] /\ rs_wgmma_pending_regs (es_roles st r) = [] /\
                 rs_bulk_queue (es_roles st r) = [] /\ rs_bulk_pending (es_roles st r) = []) ->
      p (pcr_init_role rp) = mbar_init_from rp k0 ++ [pc_bar0 rp] ++ role_main_acts rp P (pcr_init_role rp) ->
      (forall s, s < k0 ->
        init_mbar_ok rp st (m_full s) (m_full_arrivals rp) false /\
        init_mbar_ok rp st (m_empty rp s) (128 * pcr_n_cons rp) false /\
        (pcr_conv_mode rp = true -> init_mbar_ok rp st (m_raw rp s) 1 false)) ->
      (forall m, mbar_not_in_prefix rp k0 m -> es_mbars st m = None) ->
      exists tr st1 p1,
        ksched st kstate0 p tr st1 kstate0 p1 /\
        p1 (pcr_init_role rp) = ActFenceMbarInit (pcr_init_role rp) :: pc_bar0 rp :: role_main_acts rp P (pcr_init_role rp) /\
        (forall r, r <> pcr_init_role rp -> p1 r = p r) /\
        es_n_roles st1 = n_roles rp /\ es_n_slots st1 = pcr_n_slots rp /\ es_role_threads st1 = pc_threads rp /\
        es_unfenced st1 = [] /\ (forall b, es_bars st1 b = None) /\ (forall s, es_slots st1 s = empty_slot_record) /\
        (forall r, rs_wgmma_queue (es_roles st1 r) = [] /\ rs_wgmma_pending_smem (es_roles st1 r) = [] /\ rs_wgmma_pending_regs (es_roles st1 r) = [] /\
                   rs_bulk_queue (es_roles st1 r) = [] /\ rs_bulk_pending (es_roles st1 r) = []) /\
        (forall s, s < pcr_R rp ->
          init_mbar_ok rp st1 (m_full s) (m_full_arrivals rp) false /\
          init_mbar_ok rp st1 (m_empty rp s) (128 * pcr_n_cons rp) false /\
          (pcr_conv_mode rp = true -> init_mbar_ok rp st1 (m_raw rp s) 1 false)) /\
        (forall m, mbar_not_in_prefix rp (pcr_R rp) m -> es_mbars st1 m = None)).
    { induction n as [|n IH]; intros k0 st p Hn Hk Hnr Hns Hth Huf Hbr Hsl Hq Hpr Hdone Hnone.
      - replace k0 with (pcr_R rp) in * by lia. rewrite mbar_init_from_done in Hpr; cbn [app] in Hpr.
        exists [], st, p; split; [apply KSNil|split; [exact Hpr|split; [intros; reflexivity|
          split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Huf|split; [exact Hbr|split; [exact Hsl|split; [exact Hq|split; [exact Hdone|exact Hnone]]]]]]]]]]].
      - assert (Hklt : k0 < pcr_R rp) by lia.
        rewrite mbar_init_from_unfold in Hpr by exact Hklt; cbn [app] in Hpr; rewrite <- !app_assoc in Hpr.
        set (a1 := ActMbarInit (pcr_init_role rp) (m_full k0) (m_full_arrivals rp)).
        set (a2 := ActMbarInit (pcr_init_role rp) (m_empty rp k0) (128 * pcr_n_cons rp)).
        assert (Hfa_nz : m_full_arrivals rp <> 0)
          by (unfold m_full_arrivals; destruct (pcr_conv_mode rp); [pose proof (pcr_Hprod_pos rp Hwf); lia|lia]).
        assert (Hw1 : act_wf st a1 = true) by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, a1; rewrite Hnr, Hth, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; unfold n_roles; lia).
        assert (Hm1 : es_mbars st (m_full k0) = None) by (apply Hnone; intros s Hs; unfold m_full, m_empty, m_raw; repeat split; lia).
        set (vc1 := vc_inc (pcr_init_role rp) (rs_vc (es_roles st (pcr_init_role rp)))).
        set (mb1 := mk_mbar_record (m_full_arrivals rp) (pcr_init_role rp) vc1 false 0 0 0 0 0 vc_empty [] (fun _ => None)).
        set (st1 := upd_mbar (upd_role st (pcr_init_role rp) (set_role_vc (es_roles st (pcr_init_role rp)) vc1)) (m_full k0) mb1).
        assert (Hs1 : epoch_step st a1 = Some st1).
        { rewrite epoch_step_unfold_wf by exact Hw1; unfold a1; cbn [epoch_step_core];
          rewrite (proj2 (Nat.eqb_neq _ 0) Hfa_nz), Hm1; reflexivity. }
        set (p1 := set_prog p (pcr_init_role rp) (a2 :: ((if pcr_conv_mode rp then [ActMbarInit (pcr_init_role rp) (m_raw rp k0) 1] else []) ++ mbar_init_from rp (S k0) ++ [pc_bar0 rp] ++ role_main_acts rp P (pcr_init_role rp)))).
        assert (Hw2 : act_wf st1 a2 = true) by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, a2, st1; cbn [es_n_roles es_role_threads upd_mbar upd_role]; rewrite Hnr, Hth, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; unfold n_roles; lia).
        assert (Hm2 : es_mbars st1 (m_empty rp k0) = None)
          by (unfold st1; cbn [es_mbars upd_mbar upd_role]; destruct (Nat.eqb_spec (m_empty rp k0) (m_full k0)); [unfold m_full, m_empty in *; lia|apply Hnone; intros s Hs; unfold m_full, m_empty, m_raw; repeat split; lia]).
        set (vc2 := vc_inc (pcr_init_role rp) (rs_vc (es_roles st1 (pcr_init_role rp)))).
        set (mb2 := mk_mbar_record (128 * pcr_n_cons rp) (pcr_init_role rp) vc2 false 0 0 0 0 0 vc_empty [] (fun _ => None)).
        set (st2 := upd_mbar (upd_role st1 (pcr_init_role rp) (set_role_vc (es_roles st1 (pcr_init_role rp)) vc2)) (m_empty rp k0) mb2).
        assert (Hs2 : epoch_step st1 a2 = Some st2).
        { rewrite epoch_step_unfold_wf by exact Hw2; unfold a2; cbn [epoch_step_core].
          rewrite (proj2 (Nat.eqb_neq (128 * pcr_n_cons rp) 0) ltac:(pose proof Hcons; lia)), Hm2; reflexivity. }
        set (p2 := set_prog p1 (pcr_init_role rp) ((if pcr_conv_mode rp then [ActMbarInit (pcr_init_role rp) (m_raw rp k0) 1] else []) ++ mbar_init_from rp (S k0) ++ [pc_bar0 rp] ++ role_main_acts rp P (pcr_init_role rp))).
        assert (Hraw : exists tr_r st_r p_r,
          ksched st2 kstate0 p2 tr_r st_r kstate0 p_r /\
          p_r (pcr_init_role rp) = mbar_init_from rp (S k0) ++ [pc_bar0 rp] ++ role_main_acts rp P (pcr_init_role rp) /\
          (forall r, r <> pcr_init_role rp -> p_r r = p2 r) /\
          es_n_roles st_r = n_roles rp /\ es_n_slots st_r = pcr_n_slots rp /\ es_role_threads st_r = pc_threads rp /\
          es_unfenced st_r = [] /\ (forall b, es_bars st_r b = None) /\ (forall s, es_slots st_r s = empty_slot_record) /\
          (forall r, rs_wgmma_queue (es_roles st_r r) = [] /\ rs_wgmma_pending_smem (es_roles st_r r) = [] /\ rs_wgmma_pending_regs (es_roles st_r r) = [] /\
                     rs_bulk_queue (es_roles st_r r) = [] /\ rs_bulk_pending (es_roles st_r r) = []) /\
          rs_vc (es_roles st (pcr_init_role rp)) (pcr_init_role rp) <= rs_vc (es_roles st_r (pcr_init_role rp)) (pcr_init_role rp) /\
          (forall s, s < S k0 ->
            init_mbar_ok rp st_r (m_full s) (m_full_arrivals rp) false /\
            init_mbar_ok rp st_r (m_empty rp s) (128 * pcr_n_cons rp) false /\
            (pcr_conv_mode rp = true -> init_mbar_ok rp st_r (m_raw rp s) 1 false)) /\
          (forall m, mbar_not_in_prefix rp (S k0) m -> es_mbars st_r m = None)).
        { assert (Hvc_inc2 : rs_vc (es_roles st (pcr_init_role rp)) (pcr_init_role rp) <= rs_vc (es_roles st2 (pcr_init_role rp)) (pcr_init_role rp)).
          { unfold st2; cbn [es_roles upd_mbar upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc];
            unfold vc2; rewrite vc_inc_same; unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc];
            unfold vc1; rewrite vc_inc_same; lia. }
          assert (Hst2_q : forall r, rs_wgmma_queue (es_roles st2 r) = [] /\ rs_wgmma_pending_smem (es_roles st2 r) = [] /\ rs_wgmma_pending_regs (es_roles st2 r) = [] /\
                                     rs_bulk_queue (es_roles st2 r) = [] /\ rs_bulk_pending (es_roles st2 r) = []).
          { intros r; unfold st2, st1; cbn [es_roles upd_mbar upd_role]; destruct (Nat.eqb_spec r (pcr_init_role rp)) as [->|]; [rewrite Nat.eqb_refl; cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_bulk_queue rs_bulk_pending set_role_vc]|]; apply Hq. }
          destruct (pcr_conv_mode rp) eqn:Ecm.
          - set (a3 := ActMbarInit (pcr_init_role rp) (m_raw rp k0) 1).
            assert (Hw3 : act_wf st2 a3 = true) by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, a3, st2, st1; cbn [es_n_roles es_role_threads upd_mbar upd_role]; rewrite Hnr, Hth, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; unfold n_roles; lia).
            assert (Hm3 : es_mbars st2 (m_raw rp k0) = None).
            { unfold st2, st1; cbn [es_mbars upd_mbar upd_role];
              rewrite (proj2 (Nat.eqb_neq (m_raw rp k0) (m_empty rp k0)) ltac:(unfold m_raw, m_empty; lia)),
                      (proj2 (Nat.eqb_neq (m_raw rp k0) (m_full k0)) ltac:(unfold m_raw, m_full; lia));
              apply Hnone; intros s Hs; unfold m_full, m_empty, m_raw; repeat split; lia. }
            set (vc3 := vc_inc (pcr_init_role rp) (rs_vc (es_roles st2 (pcr_init_role rp)))).
            set (mb3 := mk_mbar_record 1 (pcr_init_role rp) vc3 false 0 0 0 0 0 vc_empty [] (fun _ => None)).
            set (st3 := upd_mbar (upd_role st2 (pcr_init_role rp) (set_role_vc (es_roles st2 (pcr_init_role rp)) vc3)) (m_raw rp k0) mb3).
            assert (Hs3 : epoch_step st2 a3 = Some st3)
              by (rewrite epoch_step_unfold_wf by exact Hw3; unfold a3; cbn [epoch_step_core]; rewrite Hm3; reflexivity).
            set (p3 := set_prog p2 (pcr_init_role rp) (mbar_init_from rp (S k0) ++ [pc_bar0 rp] ++ role_main_acts rp P (pcr_init_role rp))).
            assert (Hvc_inc3 : rs_vc (es_roles st (pcr_init_role rp)) (pcr_init_role rp) <= rs_vc (es_roles st3 (pcr_init_role rp)) (pcr_init_role rp)).
            { unfold st3; cbn [es_roles upd_mbar upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; unfold vc3; rewrite vc_inc_same; lia. }
            exists [(a3, act_phase st2 a3)], st3, p3.
            split; [eapply ksched_one; [eapply ReadyRole; [unfold p2, set_prog; rewrite Nat.eqb_refl; reflexivity|reflexivity]|exact Hs3|reflexivity]|].
            split; [unfold p3, set_prog; rewrite Nat.eqb_refl; reflexivity|].
            split; [intros r Hr; unfold p3, set_prog; rewrite (proj2 (Nat.eqb_neq r (pcr_init_role rp)) Hr); reflexivity|].
            split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Huf|split; [exact Hbr|split; [exact Hsl|]]]]]].
            split; [intros r; unfold st3; cbn [es_roles upd_mbar upd_role]; destruct (Nat.eqb_spec r (pcr_init_role rp)) as [->|]; [cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_bulk_queue rs_bulk_pending set_role_vc]|]; apply Hst2_q|].
            split; [exact Hvc_inc3|split].
            + intros s Hs; destruct (Nat.eq_dec s k0) as [->|Hne].
              * split.
                -- exists mb1; unfold st3, st2, st1; cbn [es_mbars es_roles upd_mbar upd_role];
                   rewrite (proj2 (Nat.eqb_neq (m_full k0) (m_raw rp k0)) ltac:(unfold m_full, m_raw; lia)),
                           (proj2 (Nat.eqb_neq (m_full k0) (m_empty rp k0)) ltac:(unfold m_full, m_empty; lia)), !Nat.eqb_refl;
                   unfold mb1; cbn [mb_init_arrivals mb_init_role mb_fenced_init mb_init_vc mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_slots mb_completed_vcs rs_vc set_role_vc];
                   repeat split; try reflexivity; try (intros; reflexivity);
                   unfold vc3, st2; cbn [es_roles upd_mbar upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; rewrite vc_inc_same;
                   unfold vc2, st1; cbn [es_roles upd_mbar upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; rewrite vc_inc_same;
                   unfold vc1; rewrite vc_inc_same; lia.
                -- split.
                   ++ exists mb2; unfold st3, st2; cbn [es_mbars es_roles upd_mbar upd_role];
                      rewrite (proj2 (Nat.eqb_neq (m_empty rp k0) (m_raw rp k0)) ltac:(unfold m_empty, m_raw; lia)), !Nat.eqb_refl;
                      unfold mb2; cbn [mb_init_arrivals mb_init_role mb_fenced_init mb_init_vc mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_slots mb_completed_vcs rs_vc set_role_vc];
                      repeat split; try reflexivity; try (intros; reflexivity);
                      unfold vc3, st2; cbn [es_roles upd_mbar upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; rewrite vc_inc_same; lia.
                   ++ intros _; exists mb3; unfold st3; cbn [es_mbars es_roles upd_mbar upd_role]; rewrite !Nat.eqb_refl;
                      unfold mb3; cbn [mb_init_arrivals mb_init_role mb_fenced_init mb_init_vc mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_slots mb_completed_vcs rs_vc set_role_vc];
                      repeat split; try reflexivity; try (intros; reflexivity); lia.
              * destruct (Hdone s ltac:(lia)) as (Hf & He & Hr); split; [|split; [|intros _]];
                  (eapply init_mbar_ok_vc_mono; [try exact Hf; try exact He; exact (Hr eq_refl)| |exact Hvc_inc3]);
                  unfold st3, st2, st1; cbn [es_mbars upd_mbar upd_role];
                  repeat match goal with
                  | |- context[?a =? ?b] => rewrite (proj2 (Nat.eqb_neq a b) ltac:(unfold m_full, m_empty, m_raw in *; lia))
                  end; reflexivity.
            + intros m Hm; unfold st3, st2, st1; cbn [es_mbars upd_mbar upd_role];
              destruct (Hm k0 ltac:(lia)) as (H1 & H2 & H3); specialize (H3 Ecm);
              rewrite (proj2 (Nat.eqb_neq m (m_raw rp k0)) H3), (proj2 (Nat.eqb_neq m (m_empty rp k0)) H2), (proj2 (Nat.eqb_neq m (m_full k0)) H1);
              apply Hnone; intros s Hs; apply Hm; lia.
          - exists [], st2, p2.
            split; [apply KSNil|split; [unfold p2, set_prog; rewrite Nat.eqb_refl; reflexivity|split; [intros; reflexivity|]]].
            split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Huf|split; [exact Hbr|split; [exact Hsl|]]]]]].
            split; [exact Hst2_q|split; [exact Hvc_inc2|split]].
            + intros s Hs; destruct (Nat.eq_dec s k0) as [->|Hne].
              * split.
                -- exists mb1; unfold st2; cbn [es_mbars es_roles upd_mbar upd_role];
                   destruct (Nat.eqb_spec (m_full k0) (m_empty rp k0)); [unfold m_full, m_empty in *; lia|];
                   unfold st1; cbn [es_mbars upd_mbar upd_role]; rewrite !Nat.eqb_refl;
                   unfold mb1, vc2, st1; cbn [es_roles upd_mbar upd_role mb_init_arrivals mb_init_role mb_fenced_init mb_init_vc mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_slots mb_completed_vcs rs_vc set_role_vc];
                   rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; rewrite vc_inc_same; unfold vc1; rewrite vc_inc_same;
                   repeat split; try reflexivity; try (intros; reflexivity); lia.
                -- split; [|discriminate].
                   exists mb2; unfold st2; cbn [es_mbars es_roles upd_mbar upd_role]; rewrite !Nat.eqb_refl;
                   unfold mb2; cbn [mb_init_arrivals mb_init_role mb_fenced_init mb_init_vc mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_slots mb_completed_vcs rs_vc set_role_vc];
                   repeat split; try reflexivity; try (intros; reflexivity); lia.
              * destruct (Hdone s ltac:(lia)) as (Hf & He & _); split; [|split; [|discriminate]];
                  (eapply init_mbar_ok_vc_mono; [try exact Hf; exact He| |exact Hvc_inc2]);
                  unfold st2, st1; cbn [es_mbars upd_mbar upd_role];
                  repeat match goal with
                  | |- context[?a =? ?b] => rewrite (proj2 (Nat.eqb_neq a b) ltac:(unfold m_full, m_empty in *; lia))
                  end; reflexivity.
            + intros m Hm; unfold st2, st1; cbn [es_mbars upd_mbar upd_role];
              destruct (Hm k0 ltac:(lia)) as (H1 & H2 & _);
              rewrite (proj2 (Nat.eqb_neq m (m_empty rp k0)) H2), (proj2 (Nat.eqb_neq m (m_full k0)) H1);
              apply Hnone; intros s Hs; apply Hm; lia. }
        destruct Hraw as (tr_r & st_r & p_r & Hkr & Hpri & Hpro & Sr1 & Sr2 & Sr3 & Sr4 & Sr5 & Sr6 & Sr7 & _ & Sr8 & Sr9).
        destruct (IH (S k0) st_r p_r ltac:(lia) ltac:(lia) Sr1 Sr2 Sr3 Sr4 Sr5 Sr6 Sr7 Hpri Sr8 Sr9)
          as (tr3 & st3 & p3 & Hk3 & Hp3i & Hp3o & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9).
        exists ((a1, act_phase st a1) :: (a2, act_phase st1 a2) :: tr_r ++ tr3), st3, p3.
        split.
        * econstructor; [eapply ReadyRole; [exact Hpr|reflexivity]|exact Hs1|reflexivity|cbn [teach];
          econstructor; [eapply ReadyRole; [unfold p1, set_prog; rewrite Nat.eqb_refl; reflexivity|reflexivity]|exact Hs2|reflexivity|
          cbn [teach]; eapply ksched_trans; [exact Hkr|exact Hk3]]].
        * split; [exact Hp3i|split; [intros r Hr; rewrite Hp3o, Hpro by exact Hr; unfold p2, p1, set_prog; rewrite !(proj2 (Nat.eqb_neq r (pcr_init_role rp)) Hr); reflexivity|
            split; [exact R1|split; [exact R2|split; [exact R3|split; [exact R4|split; [exact R5|split; [exact R6|split; [exact R7|split; [exact R8|exact R9]]]]]]]]]]. }
    intros st p Hk Hnr Hns Hth Huf Hbr Hsl Hq Hpr Hdone Hnone.
    eapply Gen; [reflexivity|exact Hk|exact Hnr|exact Hns|exact Hth|exact Huf|exact Hbr|exact Hsl|exact Hq|exact Hpr|exact Hdone|exact Hnone].
  Qed.

  Lemma bar_sync_apply_bulk : forall st ps r,
    rs_bulk_queue (es_roles (bar_sync_apply st ps) r) = rs_bulk_queue (es_roles st r) /\
    rs_bulk_pending (es_roles (bar_sync_apply st ps) r) = rs_bulk_pending (es_roles st r).
  Proof.
    intros st ps r; unfold bar_sync_apply; cbv zeta.
    assert (Hfold : forall l (f : epoch_state -> role_id -> vclock) stx,
      rs_bulk_queue (es_roles (fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (f acc p))) l stx) r) = rs_bulk_queue (es_roles stx r) /\
      rs_bulk_pending (es_roles (fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (f acc p))) l stx) r) = rs_bulk_pending (es_roles stx r)).
    { induction l as [|y ys IH]; intros f stx; [split; reflexivity|cbn [fold_left]; destruct (IH f (upd_role stx y (set_role_vc (es_roles stx y) (f stx y)))) as [A B]; rewrite A, B; cbn [es_roles upd_role]; destruct (Nat.eqb_spec r y) as [->|]; split; reflexivity]. }
    destruct (Hfold ps (fun acc p => vc_inc p (rs_vc (es_roles acc p))) (log_sync st ps)) as [A1 B1].
    match goal with
    | |- rs_bulk_queue (es_roles (fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) ?j)) ps ?s1) r) = _ /\ _ =>
        destruct (Hfold ps (fun _ _ => j) s1) as [A2 B2]; rewrite A2, B2, A1, B1; split; reflexivity
    end.
  Qed.

  Lemma bar_sync_apply_syncs : forall st ps,
    es_syncs (bar_sync_apply st ps) = ps :: es_syncs st.
  Proof.
    intros st ps; unfold bar_sync_apply; cbv zeta.
    assert (Hfold : forall l (f : epoch_state -> role_id -> vclock) stx,
      es_syncs (fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (f acc p))) l stx) = es_syncs stx).
    { induction l as [|y ys IH]; intros f stx; [reflexivity|cbn [fold_left]; rewrite IH; reflexivity]. }
    match goal with
    | |- es_syncs (fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) ?j)) ps ?s1) = _ =>
        rewrite (Hfold ps (fun _ _ => j) s1), (Hfold ps (fun acc p => vc_inc p (rs_vc (es_roles acc p))) (log_sync st ps)); reflexivity
    end.
  Qed.

  Lemma ksched_init_to_lock0 :
    exists tr st ks p,
      ksched (pc_st0 rp) kstate0 (pc_progs rp P) tr st ks p /\
      lock_inv 0 st ks p.
  Proof.
    destruct Hpok as (_ & Hip & _).
    (* Step 1: all roles execute their init_pre scalar actions *)
    set (tails := fun r => (if r =? pcr_init_role rp then mbar_init_acts rp else []) ++ [pc_bar0 rp] ++ role_main_acts rp P r).
    destruct (ksched_all_roles_sc (pcp_init_pre P) tails (n_roles rp) (pc_st0 rp) kstate0 (pc_progs rp P) ltac:(lia) eq_refl eq_refl)
      as (tr1 & st1 & p1 & Hk1 & Hp1l & Hp1h & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E6s & Ebq).
    { intros r Hr; split; [apply Hip; exact Hr|split; [unfold pc_progs, tails; rewrite (proj2 (Nat.ltb_lt r (n_roles rp)) Hr); reflexivity|split; reflexivity]]. }
    (* Step 2: init_role runs all mbar_inits *)
    assert (Hir_lt : pcr_init_role rp < n_roles rp) by (unfold n_roles; lia).
    assert (Hp1_ir : p1 (pcr_init_role rp) = mbar_init_from rp 0 ++ [pc_bar0 rp] ++ role_main_acts rp P (pcr_init_role rp)).
    { rewrite Hp1l by exact Hir_lt; unfold tails; rewrite Nat.eqb_refl, mbar_init_from_0; reflexivity. }
    destruct (ksched_mbar_inits 0 st1 p1 ltac:(lia) E1 E2 E3 E7 ltac:(intros b; rewrite E6; reflexivity)
                ltac:(intros s; rewrite E4; reflexivity)
                ltac:(intros r; destruct (E8 r) as (_ & A1 & A2 & A3); destruct (Ebq r) as [A4 A5]; rewrite A1, A2, A3, A4, A5; repeat split)
                Hp1_ir ltac:(intros s Hs; lia) ltac:(intros m _; rewrite E5; reflexivity))
      as (tr2 & st2 & p2 & Hk2 & Hp2i & Hp2o & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    (* Step 3: init_role runs ActFenceMbarInit *)
    set (af := ActFenceMbarInit (pcr_init_role rp)).
    assert (Hwf_f : act_wf st2 af = true)
      by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, af; rewrite F1, F3, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hir_lt).
    assert (Hsf : exists st3, epoch_step st2 af = Some st3)
      by (rewrite epoch_step_unfold_wf by exact Hwf_f; unfold af; cbn [epoch_step_core]; eexists; reflexivity).
    destruct Hsf as (st3 & Hst3).
    set (p3 := set_prog p2 (pcr_init_role rp) (pc_bar0 rp :: role_main_acts rp P (pcr_init_role rp))).
    set (ks3 := teach st2 st3 kstate0 af).
    assert (Hk3 : ksched st2 kstate0 p2 [(af, act_phase st2 af)] st3 ks3 p3)
      by (eapply ksched_one; [eapply ReadyRole; [exact Hp2i|reflexivity]|exact Hst3|reflexivity]).
    assert (Hst3_eq : st3 = mk_epoch_state (es_n_roles st2) (es_n_slots st2) (es_role_threads st2) (es_roles st2) (es_slots st2)
              (fun m => match es_mbars st2 m with
                        | Some mb => if mb_init_role mb =? pcr_init_role rp then
                            Some (mk_mbar_record (mb_init_arrivals mb) (mb_init_role mb) (rs_vc (es_roles st2 (pcr_init_role rp))) true
                                    (mb_phase mb) (mb_arrived mb) (mb_pending_tx mb) (mb_issued_tmas mb) (mb_completed_tmas mb)
                                    (mb_phase_vc mb) (mb_phase_slots mb) (mb_completed_vcs mb))
                            else Some mb
                        | None => None end)
              (es_mbar_ids st2) (es_bars st2) (es_syncs st2) (es_unfenced st2))
      by (rewrite epoch_step_unfold_wf in Hst3 by exact Hwf_f; unfold af in Hst3; cbn [epoch_step_core] in Hst3; injection Hst3 as <-; reflexivity).
    (* Step 4: all roles pass pc_bar0 rp *)
    assert (Hp3_bar : forall r, In r (all_roles rp) -> exists rest, p3 r = pc_bar0 rp :: rest).
    { intros r Hin; unfold all_roles in Hin; apply in_seq in Hin.
      destruct (Nat.eq_dec r (pcr_init_role rp)) as [->|Hne].
      - eexists; unfold p3, set_prog; rewrite Nat.eqb_refl; reflexivity.
      - exists (role_main_acts rp P r); unfold p3, set_prog; rewrite (proj2 (Nat.eqb_neq r (pcr_init_role rp)) Hne), Hp2o by exact Hne.
        rewrite Hp1l by lia; unfold tails; rewrite (proj2 (Nat.eqb_neq r (pcr_init_role rp)) Hne); reflexivity. }
    assert (Hrd_bar : bridge_ready st3 p3 (pc_bar0 rp) (pass_barrier p3 (all_roles rp)))
      by (eapply ReadyBar; [unfold all_roles, n_roles; discriminate|exact Hp3_bar]).
    assert (Hwf_b : act_wf st3 (pc_bar0 rp) = true) by (apply (act_wf_bar0 rp Hwf st3); rewrite Hst3_eq; cbn [es_n_roles es_n_slots es_role_threads]; assumption).
    set (st3_b := upd_bar st3 0 (all_roles rp, total_threads rp)).
    set (st4 := bar_sync_apply st3_b (all_roles rp)).
    assert (Hs4 : epoch_step st3 (pc_bar0 rp) = Some st4).
    { rewrite epoch_step_unfold_wf by exact Hwf_b; unfold pc_bar0, all_roles, n_roles; cbn [epoch_step_core seq].
      assert (Hb0 : es_bars st3 0 = None) by (rewrite Hst3_eq; cbn [es_bars]; apply F5).
      rewrite (bar_ok_fresh st3 0 _ _ Hb0), (bar_bind_fresh st3 0 _ _ Hb0); reflexivity. }
    set (ks4 := teach st3 st4 ks3 (pc_bar0 rp)).
    set (p4 := pass_barrier p3 (all_roles rp)).
    assert (Hk4 : ksched st3 ks3 p3 [(pc_bar0 rp, act_phase st3 (pc_bar0 rp))] st4 ks4 p4)
      by (eapply ksched_one; [exact Hrd_bar|exact Hs4|reflexivity]).
    exists (tr1 ++ tr2 ++ [(af, act_phase st2 af)] ++ [(pc_bar0 rp, act_phase st3 (pc_bar0 rp))]), st4, ks4, p4.
    split; [eapply ksched_trans; [exact Hk1|eapply ksched_trans; [exact Hk2|eapply ksched_trans; [exact Hk3|exact Hk4]]]|].
    (* Verify lock_inv 0 st4 ks4 p4 *)
    pose proof (bar_sync_keeps_queues st3_b (all_roles rp)) as Hbk.
    destruct (Hbk 0) as (_ & _ & _ & Bsl & Bmb & _ & Bbr & Buf & Bnr & Bns & Bth).
    assert (Hst3_meta : es_n_roles st3 = n_roles rp /\ es_n_slots st3 = pcr_n_slots rp /\ es_role_threads st3 = pc_threads rp /\
                        es_unfenced st3 = [] /\ es_slots st3 = es_slots st2 /\ es_roles st3 = es_roles st2)
      by (rewrite Hst3_eq; cbn [es_n_roles es_n_slots es_role_threads es_unfenced es_slots es_roles]; repeat split; assumption).
    destruct Hst3_meta as (S1 & S2 & S3 & S4 & S5 & S6).
    assert (Hp4_r : forall r, r < n_roles rp -> p4 r = role_main_acts rp P r).
    { intros r Hr; unfold p4, pass_barrier, all_roles; rewrite (proj2 (nat_in_list_true_iff _ _) (proj2 (in_seq (n_roles rp) 0 r) ltac:(lia))).
      destruct (Nat.eq_dec r (pcr_init_role rp)) as [->|Hne].
      - unfold p3, set_prog; rewrite Nat.eqb_refl; reflexivity.
      - unfold p3, set_prog; rewrite (proj2 (Nat.eqb_neq r (pcr_init_role rp)) Hne), Hp2o, Hp1l by lia;
        unfold tails; rewrite (proj2 (Nat.eqb_neq r (pcr_init_role rp)) Hne); reflexivity. }
    assert (Hks4_init : forall s, s < pcr_R rp ->
      kn_init ks4 (m_full s) = Some (pcr_init_role rp, own_epoch st2 (pcr_init_role rp), 1) /\
      kn_init ks4 (m_empty rp s) = Some (pcr_init_role rp, own_epoch st2 (pcr_init_role rp), 1) /\
      (pcr_conv_mode rp = true -> kn_init ks4 (m_raw rp s) = Some (pcr_init_role rp, own_epoch st2 (pcr_init_role rp), 1))).
    { intros s Hs; destruct (F8 s Hs) as ((mbf & Ef & _ & If2 & _) & (mbe & Ee & _ & Ie2 & _) & Hr_m).
      unfold ks4, ks3, af, pc_bar0; cbn [teach set_kn set_fence kn_init kn_fence kstate0].
      rewrite Ef, Ee, If2, Ie2, !Nat.eqb_refl; split; [reflexivity|split; [reflexivity|]].
      intro Ec; destruct (Hr_m Ec) as (mbr & Er & _ & Ir2 & _); rewrite Er, Ir2, Nat.eqb_refl; reflexivity. }
    assert (Hks4_k : forall r, r < n_roles rp ->
      let k := fold_left (fun k0 q => know_join (role_gives st3 ks3 q) k0) (all_roles rp) [] in
      kn_all ks4 r = k /\ kn_lead ks4 r = k).
    { intros r Hr; unfold ks4, pc_bar0, all_roles; cbn [teach set_kn kn_all kn_lead].
      rewrite (proj2 (nat_in_list_true_iff _ _) (proj2 (in_seq (n_roles rp) 0 r) ltac:(lia))); split; reflexivity. }
    assert (Hks4_b : ks_bounded st4 ks4).
    { assert (Hrg_b : forall r, In r (all_roles rp) -> kbound (cur_bound st4 ks4) (role_gives st3 ks3 r)).
      { intros r Hr; unfold role_gives, ks3, af; cbn [teach set_fence kn_lead kn_fence kstate0].
        apply kbound_learn; [apply kbound_learn; [apply kbound_nil|]|].
        - cbn [cur_bound]; unfold ks4, ks3, af, pc_bar0; cbn [teach set_kn set_fence kn_fence kstate0]; lia.
        - cbn [cur_bound]; unfold own_epoch; unfold st4;
          pose proof (bar_sync_vc_mono st3_b (all_roles rp) r r Hr) as Hm; unfold st3_b in Hm; cbn [es_roles upd_bar] in Hm; exact Hm. }
      assert (Hk_b : kbound (cur_bound st4 ks4) (fold_left (fun k0 q => know_join (role_gives st3 ks3 q) k0) (all_roles rp) []))
        by (apply fold_know_join_kbound; [apply kbound_nil|exact Hrg_b]).
      split.
      - intros r; unfold ks4, pc_bar0; cbn [teach set_kn kn_all kn_lead];
        destruct (nat_in_list r (all_roles rp)); [split; exact Hk_b|split; apply kbound_nil].
      - split; [intros m; unfold ks4, ks3, af, pc_bar0; cbn [teach set_kn set_fence kn_now kn_done kstate0]; split; apply kbound_nil|intros s; unfold ks4, ks3, af, pc_bar0; cbn [teach set_kn set_fence kn_rf kstate0]; apply kbound_nil]. }
    assert (Hks4_ik : forall r, r < n_roles rp -> mbar_init_known ks4 (kn_all ks4 r) /\ mbar_init_known ks4 (kn_lead ks4 r)).
    { intros r Hr; destruct (Hks4_k r Hr) as [Ha Hl]; rewrite Ha, Hl.
      assert (Hmik : mbar_init_known ks4 (fold_left (fun k0 q => know_join (role_gives st3 ks3 q) k0) (all_roles rp) [])).
      { intros s Hs; destruct (Hks4_init s Hs) as (Hf & He & Hrm).
        assert (Hge_acc : own_epoch st2 (pcr_init_role rp) <=
          count_of (fold_left (fun k0 q => know_join (role_gives st3 ks3 q) k0) (all_roles rp) []) (FAcc (pcr_init_role rp))).
        { eapply Nat.le_trans; [|apply (proj1 (fold_know_join_ge (role_gives st3 ks3) (all_roles rp) [] (pcr_init_role rp) (FAcc (pcr_init_role rp))) (proj2 (in_seq (n_roles rp) 0 (pcr_init_role rp)) ltac:(lia)))].
          unfold role_gives; rewrite count_of_learn_same; unfold own_epoch; rewrite S6; lia. }
        assert (Hge_fen : 1 <= count_of (fold_left (fun k0 q => know_join (role_gives st3 ks3 q) k0) (all_roles rp) []) (FFence (pcr_init_role rp))).
        { eapply Nat.le_trans; [|apply (proj1 (fold_know_join_ge (role_gives st3 ks3) (all_roles rp) [] (pcr_init_role rp) (FFence (pcr_init_role rp))) (proj2 (in_seq (n_roles rp) 0 (pcr_init_role rp)) ltac:(lia)))].
          unfold role_gives; rewrite count_of_learn_other by discriminate; rewrite count_of_learn_same;
          unfold ks3, af; cbn [teach set_fence kn_fence kstate0]; rewrite upd_same; lia. }
        split; [unfold knows_mbar; rewrite Hf; apply andb_true_intro; split; apply knows_iff; assumption|].
        split; [unfold knows_mbar; rewrite He; apply andb_true_intro; split; apply knows_iff; assumption|].
        intro Ec; unfold knows_mbar; rewrite (Hrm Ec); apply andb_true_intro; split; apply knows_iff; assumption. }
      split; exact Hmik. }
    assert (Hst4_bq : forall r, rs_bulk_queue (es_roles st4 r) = [] /\ rs_bulk_pending (es_roles st4 r) = []).
    { intros r; unfold st4; pose proof (bar_sync_apply_bulk st3_b (all_roles rp) r) as [B1 B2];
      rewrite B1, B2; unfold st3_b; cbn [es_roles upd_bar]; rewrite S6; destruct (F7 r) as (_ & _ & _ & B3 & B4); split; assumption. }
    assert (Hst4_sl : forall x, es_slots st4 x = empty_slot_record)
      by (intros x; unfold st4; rewrite Bsl; unfold st3_b; cbn [es_slots upd_bar]; rewrite S5, F6; reflexivity).
    unfold lock_inv.
    split; [lia|split; [unfold st4; rewrite Bnr; exact S1|split; [unfold st4; rewrite Bns; exact S2|split; [unfold st4; rewrite Bth; exact S3|]]]].
    split.
    { split; [unfold st4; rewrite Bbr; unfold st3_b; cbn [es_bars upd_bar]; reflexivity|].
      split; [intro Ec; left; unfold st4; rewrite Bbr; unfold st3_b; cbn [es_bars upd_bar];
              rewrite (proj2 (Nat.eqb_neq (prod_bar rp) 0) ltac:(unfold prod_bar; lia)); rewrite Hst3_eq; cbn [es_bars]; apply F5|].
      split; [exact (proj1 (Hst4_bq (prod_role rp)))|split; [exact (proj2 (Hst4_bq (prod_role rp)))|]].
      intros c Hc; split; [intros vs _; unfold cons_vote_idle; rewrite Hst4_sl; repeat split|].
      split; [exact (proj1 (Hst4_bq c))|split; [exact (proj2 (Hst4_bq c))|]].
      split; [intros x _; unfold bulk_slot_idle; rewrite Hst4_sl; cbn [sl_owner sl_proxy sl_writer sl_readers empty_slot_record]; split; [split; [reflexivity|split; [discriminate|split; [exact I|intros rr re []]]]|split; [exact I|intros rr re []]]|].
      intros _; left; unfold st4; rewrite Bbr; unfold st3_b; cbn [es_bars upd_bar];
      rewrite (proj2 (Nat.eqb_neq (cons_bar c) 0) ltac:(unfold cons_bar; lia)); rewrite Hst3_eq; cbn [es_bars]; apply F5. }
    split; [unfold st4; rewrite Buf; exact S4|].
    split; [intros x; rewrite Hst4_sl; cbn [sl_proxy empty_slot_record]; discriminate|].
    split; [exact Hks4_b|].
    split; [intros r f0; unfold ks4, ks3, af, pc_bar0; cbn [teach set_kn set_fence kn_all kn_lead kstate0]; destruct (nat_in_list r (all_roles rp)); lia|].
    split; [intros x f0 n0 Hin; unfold ks4, ks3, af, pc_bar0 in Hin; cbn [teach set_kn set_fence kn_rf kstate0] in Hin; contradiction|].
    split. { intros r Hr; unfold p4, pass_barrier, all_roles; destruct (nat_in_list r (seq 0 (n_roles rp))) eqn:Ein; [apply nat_in_list_true_iff, in_seq in Ein; lia|unfold p3, set_prog; rewrite (proj2 (Nat.eqb_neq r (pcr_init_role rp)) ltac:(lia)), Hp2o, Hp1h by lia; unfold pc_progs; rewrite (proj2 (Nat.ltb_ge r (n_roles rp)) Hr); reflexivity]. }
    split; [rewrite Hp4_r by (unfold prod_role, n_roles; lia); apply role_main_prod|].
    split; [intros c Hc; rewrite Hp4_r by (unfold n_roles; lia); apply role_main_cons; exact Hc|].
    split; [destruct (Hbk (prod_role rp)) as (Q1 & Q2 & Q3 & _); unfold st4; rewrite Q1, Q2, Q3; unfold st3_b; cbn [es_roles upd_bar]; rewrite S6; destruct (F7 (prod_role rp)) as (A1 & A2 & A3 & _); repeat split; assumption|].
    split.
    { intros c Hc; destruct (Hbk c) as (Q1 & Q2 & Q3 & _); unfold st4; rewrite Q1, Q2, Q3; unfold st3_b; cbn [es_roles upd_bar]; rewrite S6;
      destruct (F7 c) as (A1 & A2 & A3 & _); cbn [has_prev_of]; rewrite andb_false_r; repeat split; assumption. }
    split; [intros s Hs; exists (own_epoch st2 (pcr_init_role rp)); exact (Hks4_init s Hs)|].
    split; [exact Hks4_ik|].
    split; [intros m Hm; unfold st4; rewrite Bmb; unfold st3_b; cbn [es_mbars upd_bar]; rewrite Hst3_eq; cbn [es_mbars]; rewrite F9 by exact Hm; reflexivity|].
    intros s Hs. destruct (F8 s Hs) as ((mbf & Ef & A1 & A2 & _ & _ & A5 & A6 & A7 & A8 & A9 & A10 & A11) &
                                        (mbe & Ee & B1 & B2 & _ & _ & B5 & B6 & B7 & B8 & B9 & B10 & B11) & Hrm_s).
    unfold full_ph_at, empty_ph_at, has_prev_of; cbn [Nat.eqb negb andb]; rewrite !rev_of_0 by exact HR; cbv zeta.
    eexists _, _.
    assert (Emf : es_mbars st4 (m_full s) = Some (mk_mbar_record (mb_init_arrivals mbf) (mb_init_role mbf) (rs_vc (es_roles st2 (pcr_init_role rp))) true (mb_phase mbf) (mb_arrived mbf) (mb_pending_tx mbf) (mb_issued_tmas mbf) (mb_completed_tmas mbf) (mb_phase_vc mbf) (mb_phase_slots mbf) (mb_completed_vcs mbf)))
      by (unfold st4; rewrite Bmb; unfold st3_b; cbn [es_mbars upd_bar]; rewrite Hst3_eq; cbn [es_mbars]; rewrite Ef, A2, Nat.eqb_refl; reflexivity).
    assert (Eme : es_mbars st4 (m_empty rp s) = Some (mk_mbar_record (mb_init_arrivals mbe) (mb_init_role mbe) (rs_vc (es_roles st2 (pcr_init_role rp))) true (mb_phase mbe) (mb_arrived mbe) (mb_pending_tx mbe) (mb_issued_tmas mbe) (mb_completed_tmas mbe) (mb_phase_vc mbe) (mb_phase_slots mbe) (mb_completed_vcs mbe)))
      by (unfold st4; rewrite Bmb; unfold st3_b; cbn [es_mbars upd_bar]; rewrite Hst3_eq; cbn [es_mbars]; rewrite Ee, B2, Nat.eqb_refl; reflexivity).
    split; [exact Emf|split; [exact Eme|]].
    cbn [mb_init_arrivals mb_init_role mb_fenced_init mb_init_vc mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs].
    split; [exact A1|split; [exact A2|split; [reflexivity|]]].
    split; [exact B1|split; [exact B2|split; [reflexivity|]]].
    split.
    { intros r Hr; pose proof (bar_sync_vc_ge st3_b (all_roles rp) r (pcr_init_role rp)
        (proj2 (in_seq (n_roles rp) 0 r) ltac:(lia)) (proj2 (in_seq (n_roles rp) 0 (pcr_init_role rp)) ltac:(lia))) as Hge;
      unfold st3_b in Hge; cbn [es_roles upd_bar] in Hge; rewrite S6 in Hge; unfold st4, st3_b; split; exact Hge. }
    split; [exact A5|split; [exact A6|split; [exact A7|split; [exact A8|split; [exact A9|split; [exact A10|]]]]]].
    split; [exact B5|split; [exact B6|split; [exact B7|split; [exact B8|split; [exact B9|split; [exact B10|]]]]]].
    split; [intros ph Hlt; lia|split; [intros ph cvc Hcv; rewrite A11 in Hcv; discriminate|split; [intros ph Hlt; lia|]]].
    split.
    { split; [lia|intro Ec; destruct (Hrm_s Ec) as (mbr & Er & R1 & R2 & _ & _ & R5 & R6 & R7 & R8 & R9 & R10 & R11)].
      eexists _; split; [unfold st4; rewrite Bmb; unfold st3_b; cbn [es_mbars upd_bar]; rewrite Hst3_eq; cbn [es_mbars]; rewrite Er, R2, Nat.eqb_refl; reflexivity|].
      cbn [mb_init_arrivals mb_init_role mb_fenced_init mb_init_vc mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs].
      split; [exact R1|split; [exact R2 || reflexivity|split; [reflexivity|]]].
      split.
      { intros r Hr; pose proof (bar_sync_vc_ge st3_b (all_roles rp) r (pcr_init_role rp)
          (proj2 (in_seq (n_roles rp) 0 r) ltac:(lia)) (proj2 (in_seq (n_roles rp) 0 (pcr_init_role rp)) ltac:(lia))) as Hge;
        unfold st3_b in Hge; cbn [es_roles upd_bar] in Hge; rewrite S6 in Hge; exact Hge. }
      split; [exact R5|split; [exact R6|split; [exact R7|split; [exact R8|split; [exact R9|split; [exact R10|]]]]]].
      split; [intros ph Hlt; lia|split; [intros ph cvc Hcv; rewrite R11 in Hcv; discriminate|]].
      destruct Hks4_b as [Hb _]; destruct (Hb (prod_role rp)) as [Hba Hbl];
      pose proof (kbound_count_le _ _ (FPhase (m_raw rp s)) Hba) as Hlea;
      pose proof (kbound_count_le _ _ (FPhase (m_raw rp s)) Hbl) as Hle;
      cbn [cur_bound] in Hlea, Hle; unfold phase_of, st4 in Hlea, Hle; rewrite Bmb in Hlea, Hle; unfold st3_b in Hlea, Hle; cbn [es_mbars upd_bar] in Hlea, Hle;
      rewrite Hst3_eq in Hlea, Hle; cbn [es_mbars] in Hlea, Hle; rewrite Er, R2, Nat.eqb_refl in Hlea, Hle; cbn [mb_phase] in Hlea, Hle; split; lia. }
    split; [intros H; lia|].
    split.
    { intros c Hc; destruct Hks4_b as [Hb _]; destruct (Hb c) as [Hba _].
      pose proof (kbound_count_le _ _ (FPhase (m_full s)) Hba) as Hle.
      cbn [cur_bound] in Hle; unfold phase_of, st4 in Hle; rewrite Bmb in Hle; unfold st3_b in Hle; cbn [es_mbars upd_bar] in Hle;
      rewrite Hst3_eq in Hle; cbn [es_mbars] in Hle; rewrite Ef, A2, Nat.eqb_refl in Hle; cbn [mb_phase] in Hle; split; lia. }
    split; [intros c ph cvc Hc Hlt; lia|split; [intros ph cvc Hlt; lia|]].
    intros x Hx.
    rewrite Hst4_sl; cbn [sl_owner sl_writer sl_proxy sl_readers empty_slot_record owner_eq_wgmma].
    split. { unfold wgq_of, st4; intros c Hc; destruct (Hbk c) as (Q1 & Q2 & _); rewrite Q1, Q2; unfold st3_b; cbn [es_roles upd_bar]; rewrite S6; destruct (F7 c) as (X1 & X2 & _); rewrite X1, X2; reflexivity. }
    split; [intros rr re []|].
    split; [intros _; unfold ks4, ks3, af, pc_bar0; cbn [teach set_kn set_fence kn_rf kstate0]; repeat split|split; [intros ph0 H; discriminate|]].
    intros _; split; [intros rr re []|split; [intros f0 n0 Hin; unfold ks4, ks3, af, pc_bar0 in Hin; cbn [teach set_kn set_fence kn_rf kstate0] in Hin; contradiction|intros _ ph0 H; discriminate]].
  Qed.

  (** ** Phase 2: Chunk-step lockstep schedule ([lock_inv g -> lock_inv (S g)]) *)

  Lemma full_ph_step : forall g s0, s0 < pcr_R rp ->
    full_ph_at (S g) s0 = if s0 =? g mod pcr_R rp then S (full_ph_at g s0) else full_ph_at g s0.
  Proof. intros g s0 Hs; unfold full_ph_at; apply rev_of_succ; assumption. Qed.

  Lemma empty_ph_at_cur : forall g,
    empty_ph_at g (g mod pcr_R rp) = g / pcr_R rp /\ full_ph_at g (g mod pcr_R rp) = g / pcr_R rp.
  Proof.
    intros g; unfold empty_ph_at, full_ph_at; split.
    - destruct (has_prev_of (pcp_drain P) g) eqn:Hp; [|apply rev_of_at; exact HR].
      unfold has_prev_of in Hp; apply andb_prop in Hp as [Hne _]; apply negb_true_iff, Nat.eqb_neq in Hne.
      destruct g as [|g']; [lia|replace (S g' - 1) with g' by lia].
      pose proof (rev_of_succ (pcr_R rp) g' (S g' mod pcr_R rp) HR (Nat.mod_upper_bound (S g') (pcr_R rp) ltac:(lia))) as Hs.
      pose proof (prev_stage_neq (pcr_R rp) (S g') HR ltac:(lia)) as Hneq.
      replace (S g' - 1) with g' in Hneq by lia.
      rewrite (proj2 (Nat.eqb_neq _ _) (Nat.neq_sym _ _ Hneq)) in Hs.
      rewrite <- Hs; apply rev_of_at; exact HR.
    - apply rev_of_at; exact HR.
  Qed.

  Definition adv_empty (g s0 : nat) : bool :=
    (has_prev_of (pcp_drain P) g && (s0 =? (g - 1) mod pcr_R rp)) ||
    (pcp_drain P g && (s0 =? g mod pcr_R rp)).

  Lemma empty_ph_step : forall g s0, s0 < pcr_R rp ->
    empty_ph_at (S g) s0 = if adv_empty g s0 then S (empty_ph_at g s0) else empty_ph_at g s0.
  Proof.
    intros g s0 Hs; unfold empty_ph_at, adv_empty.
    destruct (pcp_drain P g) eqn:Hdr; unfold has_prev_of.
    - replace (S g - 1) with g by lia; cbn [Nat.eqb negb andb]; rewrite Hdr; cbn [negb andb orb].
      destruct (has_prev_of (pcp_drain P) g) eqn:Hp; unfold has_prev_of in Hp; rewrite Hp; cbn [andb orb].
      + apply andb_prop in Hp as [Hne _]; apply negb_true_iff, Nat.eqb_neq in Hne.
        destruct g as [|g']; [lia|replace (S g' - 1) with g' by lia].
        pose proof (prev_stage_neq (pcr_R rp) (S g') HR ltac:(lia)) as Hneq.
        replace (S g' - 1) with g' in Hneq by lia.
        rewrite !rev_of_succ by assumption.
        destruct (Nat.eqb_spec s0 (S g' mod pcr_R rp)) as [Hs1|H1];
          destruct (Nat.eqb_spec s0 (g' mod pcr_R rp)) as [Hs2|H2]; try lia; reflexivity.
      + rewrite rev_of_succ by assumption; reflexivity.
    - replace (S g - 1) with g by lia; cbn [Nat.eqb negb andb]; rewrite Hdr; cbn [negb andb orb].
      destruct (has_prev_of (pcp_drain P) g) eqn:Hp; unfold has_prev_of in Hp; rewrite Hp; cbn [andb orb].
      + apply andb_prop in Hp as [Hne _]; apply negb_true_iff, Nat.eqb_neq in Hne.
        destruct g as [|g']; [lia|replace (S g' - 1) with g' by lia].
        rewrite rev_of_succ, orb_false_r by assumption; reflexivity.
      + reflexivity.
  Qed.

  Lemma ks_bounded_mono : forall st1 ks1 st2 ks2,
    (forall r, own_epoch st1 r <= own_epoch st2 r) ->
    (forall r, kn_fence ks1 r <= kn_fence ks2 r) ->
    (forall m, phase_of st1 m <= phase_of st2 m) ->
    kn_all ks2 = kn_all ks1 -> kn_lead ks2 = kn_lead ks1 ->
    kn_now ks2 = kn_now ks1 -> kn_done ks2 = kn_done ks1 -> kn_rf ks2 = kn_rf ks1 ->
    ks_bounded st1 ks1 -> ks_bounded st2 ks2.
  Proof.
    intros st1 ks1 st2 ks2 H1 H2 H3 E1 E2 E3 E4 E5 (Ha & Hm & Hr).
    pose proof (cur_bound_mono st1 ks1 st2 ks2 H1 H2 H3) as Hm0.
    split; [intros r; rewrite E1, E2; destruct (Ha r); split; eapply kbound_mono; eauto|].
    split; [intros m; rewrite E3, E4; destruct (Hm m); split; eapply kbound_mono; eauto|].
    intros s; rewrite E5; eapply kbound_mono; [exact Hm0|apply Hr].
  Qed.

  Lemma ks_bounded_cur_mono : forall st1 st2 ks,
    (forall f, cur_bound st1 ks f <= cur_bound st2 ks f) ->
    ks_bounded st1 ks -> ks_bounded st2 ks.
  Proof.
    intros st1 st2 ks Hcb (Ha & Hm & Hr).
    split; [intros r; destruct (Ha r); split; eapply kbound_mono; eauto|].
    split; [intros m; destruct (Hm m); split; eapply kbound_mono; eauto|].
    intros s; eapply kbound_mono; [exact Hcb|apply Hr].
  Qed.

  (** Execute producer's TMA issue list [l] on mbarrier [m_t] (leaving [ks] unchanged) *)
  Lemma ksched_prod_tma_list : forall s m_t l st ks p tail mbf,
    s < pcr_R rp ->
    es_n_roles st = n_roles rp -> es_n_slots st = pcr_n_slots rp -> es_role_threads st = pc_threads rp ->
    es_unfenced st = [] ->
    (forall x, sl_proxy (es_slots st x) <> VisGeneric) ->
    rs_wgmma_queue (es_roles st (prod_role rp)) = [] ->
    rs_wgmma_pending_regs (es_roles st (prod_role rp)) = [] ->
    es_mbars st m_t = Some mbf ->
    mb_fenced_init mbf = true ->
    mb_init_vc mbf (mb_init_role mbf) <= rs_vc (es_roles st (prod_role rp)) (mb_init_role mbf) ->
    knows_mbar ks (kn_lead ks (prod_role rp)) m_t = true ->
    count_of (kn_lead ks (prod_role rp)) (FPhase m_t) = mb_phase mbf ->
    NoDup (map snd l) ->
    Forall (fun pr => forallb (is_sc_r (prod_role rp)) (fst pr) = true /\
                      In (snd pr) (pcr_stage_slots rp s)) l ->
    (forall x, In x (map snd l) ->
      sl_owner (es_slots st x) = OwnerNone /\
      slot_writer_happens_before (rs_vc (es_roles st (prod_role rp))) (es_slots st x) = true /\
      slot_readers_happen_before (rs_vc (es_roles st (prod_role rp))) (es_slots st x) = true /\
      knows_writer st ks (kn_lead ks (prod_role rp)) x = true /\
      knows_readers st (kn_lead ks (prod_role rp)) x = true /\
      knows_store_fence st ks (kn_lead ks (prod_role rp)) x = true /\
      knows_read_fences ks (kn_lead ks (prod_role rp)) x = true) ->
    p (prod_role rp) = flat_map (fun pr => fst pr ++ [ActMbarTmaIssue (prod_role rp) m_t [snd pr]]) l ++ tail ->
    exists tr st1 p1,
      ksched st ks p tr st1 ks p1 /\
      p1 (prod_role rp) = tail /\ (forall q, q <> prod_role rp -> p1 q = p q) /\
      es_n_roles st1 = n_roles rp /\ es_n_slots st1 = pcr_n_slots rp /\ es_role_threads st1 = pc_threads rp /\
      es_bars st1 = es_bars st /\ es_unfenced st1 = [] /\
      (forall q, rs_vc (es_roles st1 q) = rs_vc (es_roles st q) /\
                 rs_wgmma_queue (es_roles st1 q) = rs_wgmma_queue (es_roles st q) /\
                 rs_wgmma_pending_smem (es_roles st1 q) = rs_wgmma_pending_smem (es_roles st q) /\
                 rs_wgmma_pending_regs (es_roles st1 q) = rs_wgmma_pending_regs (es_roles st q)) /\
      (forall q, q <> prod_role rp -> es_roles st1 q = es_roles st q) /\
      (forall m, m <> m_t -> es_mbars st1 m = es_mbars st m) /\
      (exists mbf1, es_mbars st1 m_t = Some mbf1 /\
        mb_init_arrivals mbf1 = mb_init_arrivals mbf /\ mb_init_role mbf1 = mb_init_role mbf /\
        mb_init_vc mbf1 = mb_init_vc mbf /\ mb_fenced_init mbf1 = mb_fenced_init mbf /\
        mb_phase mbf1 = mb_phase mbf /\ mb_arrived mbf1 = mb_arrived mbf /\
        mb_pending_tx mbf1 = mb_pending_tx mbf /\ mb_issued_tmas mbf1 = mb_issued_tmas mbf + length l /\
        mb_completed_tmas mbf1 = mb_completed_tmas mbf /\ mb_phase_vc mbf1 = mb_phase_vc mbf /\
        mb_completed_vcs mbf1 = mb_completed_vcs mbf /\
        (forall x, In x (mb_phase_slots mbf1) <-> In x (mb_phase_slots mbf) \/ In x (map snd l))) /\
      (forall x, In x (map snd l) -> sl_owner (es_slots st1 x) = OwnerTma m_t (mb_phase mbf) /\ sl_proxy (es_slots st1 x) = VisNone) /\
      (forall x, ~ In x (map snd l) -> es_slots st1 x = es_slots st x) /\
      es_syncs st1 = es_syncs st /\
      (forall q, rs_bulk_queue (es_roles st1 q) = rs_bulk_queue (es_roles st q) /\
                 rs_bulk_pending (es_roles st1 q) = rs_bulk_pending (es_roles st q)).
  Proof.
    intros s m_t l. induction l as [|[sc x] l IH]; intros st ks p tail mbf Hs Hnr Hns Hth Huf Hpx Hpq Hpr Embf Hfi Hiv Hkm Hph Hnd Hfl Hsl Hprog.
    - exists [], st, p; split; [apply KSNil|split; [exact Hprog|split; [intros; reflexivity|]]].
      split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [reflexivity|split; [exact Huf|]]]]].
      split; [intros; repeat split; reflexivity|split; [intros; reflexivity|split; [intros; reflexivity|]]].
      split; [exists mbf; repeat split; try exact Embf; try reflexivity; try (cbn [length]; lia); cbn [map In]; [intro; left; assumption|intros [H|[]]; exact H]|].
      split; [intros x0 []|split; [intros; reflexivity|split; [reflexivity|intros; split; reflexivity]]].
    - cbn [flat_map map fst snd] in Hnd, Hprog; inversion Hnd as [|? ? Hnx Hndl]; subst;
      inversion Hfl as [|? ? [Hsc Hxin] Hfl']; subst; cbn [fst snd] in Hsc, Hxin; rewrite <- !app_assoc in Hprog; cbn [app] in Hprog.
      assert (Hpr_lt : prod_role rp < n_roles rp) by (unfold prod_role, n_roles; lia).
      destruct (ksched_sc_list (prod_role rp) sc st ks p (ActMbarTmaIssue (prod_role rp) m_t [x] :: flat_map (fun pr => fst pr ++ [ActMbarTmaIssue (prod_role rp) m_t [snd pr]]) l ++ tail)
                  Hnr Hth Hpr_lt Hsc Hprog ltac:(intros rg _; apply reg_in_flight_nil; assumption))
        as (tr1 & st1 & p1 & Hk1 & Hp1r & Hp1o & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & _ & E6s & Ebq).
      assert (Hx_lt : x < pcr_n_slots rp) by (apply (proj1 (Forall_forall _ _) (proj2 (proj2 (pcr_Hslots_ok rp Hwf s Hs)))); exact Hxin).
      assert (Hwf_t : act_wf st1 (ActMbarTmaIssue (prod_role rp) m_t [x]) = true).
      { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, slot_ok; rewrite E1, E2, E3, Hnr, Hns, Hth, layout_ok_pc by exact Hwf;
        cbn [forallb]; rewrite (proj2 (Nat.ltb_lt _ _) Hpr_lt), (proj2 (Nat.ltb_lt _ _) Hx_lt); reflexivity. }
      destruct (Hsl x (or_introl eq_refl)) as (Hown & Hwhb & Hrhb & Hkw & Hkr & Hksf & Hkrf).
      destruct (E8 (prod_role rp)) as (Evc & Eq1 & Eq2 & Eq3).
      assert (Hvis : mbar_visible_to (rs_vc (es_roles st1 (prod_role rp))) (prod_role rp) mbf = true)
        by (unfold mbar_visible_to; rewrite Hfi; destruct (prod_role rp =? mb_init_role mbf); [reflexivity|cbn [andb]; apply vc_happens_after_iff; rewrite Evc; exact Hiv]).
      assert (Hsok : slot_writable_by (rs_vc (es_roles st1 (prod_role rp))) (es_slots st1 x) && slot_reads_fenced st1 x && slot_store_fenced st1 x = true).
      { unfold slot_writable_by, slot_reads_fenced, slot_store_fenced; rewrite E4, Evc, E7, Huf, Hown, Hwhb, Hrhb;
        destruct (sl_writer (es_slots st x)) as [[q0 e0]|]; [destruct (sl_proxy (es_slots st x)) eqn:Epx; try reflexivity; exfalso; apply (Hpx x); exact Epx|reflexivity]. }
      set (mbf1 := mk_mbar_record (mb_init_arrivals mbf) (mb_init_role mbf) (mb_init_vc mbf) (mb_fenced_init mbf)
                     (mb_phase mbf) (mb_arrived mbf) (mb_pending_tx mbf) (S (mb_issued_tmas mbf)) (mb_completed_tmas mbf)
                     (mb_phase_vc mbf) (nat_list_union (mb_phase_slots mbf) [x]) (mb_completed_vcs mbf)).
      set (st2 := upd_slot (upd_mbar st1 m_t mbf1) x
                    (mk_slot_record (sl_writer (es_slots st1 x)) (sl_readers (es_slots st1 x)) VisNone (OwnerTma m_t (mb_phase mbf)))).
      assert (Hs2 : epoch_step st1 (ActMbarTmaIssue (prod_role rp) m_t [x]) = Some st2).
      { rewrite epoch_step_unfold_wf by exact Hwf_t; cbn [epoch_step_core forallb fold_left]; rewrite E5, Embf, Hvis, andb_true_r, Hsok; reflexivity. }
      assert (Hnm : needs_met st1 ks (ActMbarTmaIssue (prod_role rp) m_t [x]) = true).
      { cbn [needs_met forallb]; rewrite Hkm; unfold phase_of; rewrite E5, Embf, Hph, Nat.eqb_refl.
        assert (Ekw : knows_writer st1 ks (kn_lead ks (prod_role rp)) x = true) by (unfold knows_writer, role_env; rewrite E1, E4; exact Hkw).
        assert (Ekr : knows_readers st1 (kn_lead ks (prod_role rp)) x = true) by (unfold knows_readers; rewrite E4; exact Hkr).
        assert (Eksf : knows_store_fence st1 ks (kn_lead ks (prod_role rp)) x = true) by (unfold knows_store_fence, role_env; rewrite E1, E4; exact Hksf).
        rewrite Ekw, Ekr, Eksf, Hkrf; reflexivity. }
      set (p2 := set_prog p1 (prod_role rp) (flat_map (fun pr => fst pr ++ [ActMbarTmaIssue (prod_role rp) m_t [snd pr]]) l ++ tail)).
      assert (Hk2 : ksched st1 ks p1 [(ActMbarTmaIssue (prod_role rp) m_t [x], act_phase st1 (ActMbarTmaIssue (prod_role rp) m_t [x]))] st2 ks p2)
        by (eapply ksched_one; [eapply ReadyRole; [exact Hp1r|reflexivity]|exact Hs2|exact Hnm]).
      destruct (IH st2 ks p2 tail mbf1 Hs ltac:(unfold st2; cbn; congruence) ltac:(unfold st2; cbn; congruence) ltac:(unfold st2; cbn; congruence)
                  ltac:(unfold st2; cbn; congruence)
                  ltac:(intros x0; unfold st2; cbn [es_slots upd_slot upd_mbar]; destruct (Nat.eqb_spec x0 x); [cbn; discriminate|rewrite E4; apply Hpx])
                  ltac:(unfold st2; cbn; congruence) ltac:(unfold st2; cbn; congruence)
                  ltac:(unfold st2; cbn [es_mbars upd_slot upd_mbar]; rewrite Nat.eqb_refl; reflexivity)
                  Hfi ltac:(unfold st2; cbn [es_roles upd_slot upd_mbar]; rewrite Evc; exact Hiv)
                  Hkm Hph Hndl Hfl')
        as (tr3 & st3 & p3 & Hk3 & Hp3r & Hp3o & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & (mbf2 & Em2 & M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10 & M11 & M12) & Fsl & Foth & F6s & Fbq).
      + intros x0 Hx0; assert (Hxne : x0 <> x) by (intro; subst; contradiction).
        unfold st2; cbn [es_slots es_roles upd_slot upd_mbar]; rewrite (proj2 (Nat.eqb_neq x0 x) Hxne), E4, Evc.
        destruct (Hsl x0 (or_intror Hx0)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7).
        repeat split; try assumption; [unfold knows_writer, role_env; cbn [es_n_roles es_slots upd_slot upd_mbar]; rewrite E1, (proj2 (Nat.eqb_neq x0 x) Hxne), E4; exact A4
                                      |unfold knows_readers; cbn [es_slots upd_slot upd_mbar]; rewrite (proj2 (Nat.eqb_neq x0 x) Hxne), E4; exact A5
                                      |unfold knows_store_fence, role_env; cbn [es_n_roles es_slots upd_slot upd_mbar]; rewrite E1, (proj2 (Nat.eqb_neq x0 x) Hxne), E4; exact A6].
      + unfold p2, set_prog; rewrite Nat.eqb_refl; reflexivity.
      + exists (tr1 ++ [(ActMbarTmaIssue (prod_role rp) m_t [x], act_phase st1 (ActMbarTmaIssue (prod_role rp) m_t [x]))] ++ tr3), st3, p3.
        split; [eapply ksched_trans; [exact Hk1|eapply ksched_trans; [exact Hk2|exact Hk3]]|].
        split; [exact Hp3r|split; [intros q Hq; rewrite Hp3o by exact Hq; unfold p2, set_prog; rewrite (proj2 (Nat.eqb_neq q (prod_role rp)) Hq), Hp1o by exact Hq; reflexivity|]].
        split; [exact F1|split; [exact F2|split; [exact F3|split; [rewrite F4; unfold st2; cbn [es_bars upd_slot upd_mbar]; exact E6|split; [exact F5|]]]]].
        split. { intros q; destruct (F6 q) as (A1 & A2 & A3 & A4); unfold st2 in *; cbn [es_roles upd_slot upd_mbar] in *; destruct (E8 q) as (B1 & B2 & B3 & B4); repeat split; congruence. }
        split; [intros q Hq; rewrite F7 by exact Hq; unfold st2; cbn [es_roles upd_slot upd_mbar]; apply E9; exact Hq|].
        split; [intros m Hm; rewrite F8 by exact Hm; unfold st2; cbn [es_mbars upd_slot upd_mbar]; rewrite (proj2 (Nat.eqb_neq m m_t) Hm), E5; reflexivity|].
        split.
        * exists mbf2; split; [exact Em2|].
          split; [exact M1|split; [exact M2|split; [exact M3|split; [exact M4|split; [exact M5|split; [exact M6|]]]]]].
          split; [exact M7|split; [cbn [length]; unfold mbf1 in M8; cbn [mb_issued_tmas] in M8; lia|split; [exact M9|split; [exact M10|split; [exact M11|]]]]].
          intros x0; rewrite M12; unfold mbf1; cbn [mb_phase_slots]; rewrite nat_list_union_in; cbn [map snd In]; tauto.
        * split.
          -- intros x0 [<-|Hin]; [|apply Fsl; exact Hin].
             rewrite Foth by exact Hnx; unfold st2; cbn [es_slots upd_slot upd_mbar]; rewrite Nat.eqb_refl; split; reflexivity.
          -- split.
             ++ intros x0 Hni; cbn [map snd In] in Hni; rewrite Foth by tauto;
                unfold st2; cbn [es_slots upd_slot upd_mbar]; rewrite (proj2 (Nat.eqb_neq x0 x) ltac:(intro; apply Hni; left; congruence)), E4; reflexivity.
             ++ split; [rewrite F6s; unfold st2; cbn [es_syncs upd_slot upd_mbar]; exact E6s|].
                intros q; destruct (Fbq q) as [A5 A6]; unfold st2 in *; cbn [es_roles upd_slot upd_mbar] in *; destruct (Ebq q) as [B5 B6]; split; congruence.
  Qed.

  (** Execute [k] steps of [ActMbarTmaComplete m_t], completing the phase on the final step *)
  Lemma ksched_tma_completes : forall k m_t st ks p mbf,
    1 <= k ->
    es_n_roles st = n_roles rp -> es_n_slots st = pcr_n_slots rp -> es_role_threads st = pc_threads rp ->
    es_mbars st m_t = Some mbf ->
    mb_init_arrivals mbf = 1 -> mb_arrived mbf = 1 ->
    mb_pending_tx mbf = k -> mb_completed_tmas mbf + k = mb_issued_tmas mbf ->
    exists tr st1 ks1,
      ksched st ks p tr st1 ks1 p /\
      let env_e := S (rs_vc (es_roles st (env_role rp)) (env_role rp)) in
      let cvc := vc_set (env_role rp) env_e (mb_phase_vc mbf) in
      let mbf1 := mk_mbar_record (mb_init_arrivals mbf) (mb_init_role mbf) (mb_init_vc mbf) (mb_fenced_init mbf)
                    (S (mb_phase mbf)) 0 0 0 0 vc_empty [] (fun ph => if ph =? mb_phase mbf then Some cvc else mb_completed_vcs mbf ph) in
      es_n_roles st1 = n_roles rp /\ es_n_slots st1 = pcr_n_slots rp /\ es_role_threads st1 = pc_threads rp /\
      es_bars st1 = es_bars st /\ es_unfenced st1 = es_unfenced st /\
      es_roles st1 (env_role rp) = set_role_vc (es_roles st (env_role rp)) (vc_inc (env_role rp) (rs_vc (es_roles st (env_role rp)))) /\
      (forall q, q <> env_role rp -> es_roles st1 q = es_roles st q) /\
      es_mbars st1 m_t = Some mbf1 /\
      (forall m, m <> m_t -> es_mbars st1 m = es_mbars st m) /\
      (forall x, In x (mb_phase_slots mbf) -> sl_owner (es_slots st x) = OwnerTma m_t (mb_phase mbf) ->
        es_slots st1 x = mk_slot_record (Some (env_role rp, env_e)) [] VisBoth OwnerNone) /\
      (forall x, ~ In x (mb_phase_slots mbf) -> es_slots st1 x = es_slots st x) /\
      ks1 = mk_kstate (kn_all ks) (kn_lead ks) (kn_fence ks)
              (upd (kn_now ks) m_t [])
              (upd (kn_done ks) m_t (learn (FPhase m_t) (S (mb_phase mbf)) (kn_now ks m_t)))
              ((env_e, (m_t, S (mb_phase mbf))) :: kn_env ks)
              (kn_px ks) (kn_init ks) (kn_rf ks) /\
      es_syncs st1 = es_syncs st.
  Proof.
    induction k as [|k IH]; intros m_t st ks p mbf Hk Hnr Hns Hth Embf Hia Har Htx Hcm; [lia|].
    assert (Hwf_c : act_wf st (ActMbarTmaComplete m_t) = true)
      by (unfold act_wf, roles_layout_ok, act_shape_ok; rewrite Hnr, Hth, layout_ok_pc by exact Hwf; reflexivity).
    set (mb_mid := mk_mbar_record (mb_init_arrivals mbf) (mb_init_role mbf) (mb_init_vc mbf) (mb_fenced_init mbf)
                     (mb_phase mbf) (mb_arrived mbf) k (mb_issued_tmas mbf) (S (mb_completed_tmas mbf))
                     (mb_phase_vc mbf) (mb_phase_slots mbf) (mb_completed_vcs mbf)).
    assert (Hstep : epoch_step st (ActMbarTmaComplete m_t) = Some (mbar_maybe_complete st m_t mb_mid)).
    { rewrite epoch_step_unfold_wf by exact Hwf_c; cbn [epoch_step_core]; rewrite Embf, Htx, (proj2 (Nat.ltb_lt (mb_completed_tmas mbf) (mb_issued_tmas mbf)) ltac:(lia)); reflexivity. }
    destruct k as [|k'].
    - (* Final completion step: mbar_maybe_complete fires! *)
      unfold mbar_maybe_complete in Hstep; cbv zeta in Hstep.
      assert (Hcond : ((mb_arrived mb_mid =? mb_init_arrivals mb_mid) && (mb_pending_tx mb_mid =? 0) &&
                       (mb_completed_tmas mb_mid =? mb_issued_tmas mb_mid)) = true)
        by (unfold mb_mid; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas]; rewrite Har, Hia, (proj2 (Nat.eqb_eq (S (mb_completed_tmas mbf)) (mb_issued_tmas mbf)) ltac:(lia)); reflexivity).
      rewrite Hcond in Hstep; cbv iota in Hstep.
      unfold role_env in Hstep; rewrite Hnr in Hstep.
      set (env_e := S (rs_vc (es_roles st (env_role rp)) (env_role rp))).
      set (cvc := vc_set (env_role rp) env_e (mb_phase_vc mbf)).
      set (mbf1 := mk_mbar_record (mb_init_arrivals mbf) (mb_init_role mbf) (mb_init_vc mbf) (mb_fenced_init mbf)
                     (S (mb_phase mbf)) 0 0 0 0 vc_empty [] (fun ph => if ph =? mb_phase mbf then Some cvc else mb_completed_vcs mbf ph)).
      set (st_pre := upd_mbar (upd_role st (env_role rp) (set_role_vc (es_roles st (env_role rp)) (vc_inc (env_role rp) (rs_vc (es_roles st (env_role rp)))))) m_t mbf1).
      set (fslot := fun (acc : epoch_state) (s0 : slot_id) =>
                      let sl := es_slots acc s0 in
                      match sl_owner sl with
                      | OwnerTma m' p' => if (m' =? m_t) && (p' =? mb_phase mbf)
                                          then upd_slot acc s0 (mk_slot_record (Some (env_role rp, env_e)) [] VisBoth OwnerNone) else acc
                      | _ => acc end).
      set (st1 := fold_left fslot (mb_phase_slots mbf) st_pre).
      assert (Hstep1 : epoch_step st (ActMbarTmaComplete m_t) = Some st1) by exact Hstep.
      assert (Hmeta : es_n_roles st1 = es_n_roles st_pre /\ es_n_slots st1 = es_n_slots st_pre /\
                      es_role_threads st1 = es_role_threads st_pre /\ es_bars st1 = es_bars st_pre /\
                      es_unfenced st1 = es_unfenced st_pre /\ es_roles st1 = es_roles st_pre /\
                      es_mbars st1 = es_mbars st_pre /\ es_syncs st1 = es_syncs st_pre).
      { unfold st1; generalize (mb_phase_slots mbf) st_pre; intros l; induction l as [|x l IHl]; intros stx;
          [repeat split|cbn [fold_left]; destruct (IHl (fslot stx x)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8);
           assert (Hf : es_n_roles (fslot stx x) = es_n_roles stx /\ es_n_slots (fslot stx x) = es_n_slots stx /\
                        es_role_threads (fslot stx x) = es_role_threads stx /\ es_bars (fslot stx x) = es_bars stx /\
                        es_unfenced (fslot stx x) = es_unfenced stx /\ es_roles (fslot stx x) = es_roles stx /\
                        es_mbars (fslot stx x) = es_mbars stx /\ es_syncs (fslot stx x) = es_syncs stx)
             by (unfold fslot; destruct (sl_owner (es_slots stx x)); try (repeat split); match goal with |- context[if ?c then _ else _] => destruct c; repeat split end);
           destruct Hf as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8); repeat split; congruence]. }
      destruct Hmeta as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8).
      assert (Hph0 : phase_of st m_t = mb_phase mbf) by (unfold phase_of; rewrite Embf; reflexivity).
      assert (Hph1 : phase_of st1 m_t = S (mb_phase mbf))
        by (unfold phase_of; rewrite M7; unfold st_pre; cbn [es_mbars upd_mbar upd_role]; rewrite Nat.eqb_refl; reflexivity).
      assert (Henv1 : own_epoch st1 (role_env st1) = env_e)
        by (unfold own_epoch, role_env; rewrite M1, M6; unfold st_pre; cbn [es_n_roles es_roles upd_mbar upd_role]; rewrite Hnr; fold (env_role rp); rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; rewrite vc_inc_same; reflexivity).
      pose proof (mbar_tma_fold_slots st_pre m_t (mb_phase mbf) (env_role rp) env_e (mb_phase_slots mbf)) as [Hfl1 Hfl2].
      exists [(ActMbarTmaComplete m_t, act_phase st (ActMbarTmaComplete m_t))], st1, (teach st st1 ks (ActMbarTmaComplete m_t)).
      split; [eapply ksched_one; [eapply ReadyTma; [exact Embf|lia]|exact Hstep1|reflexivity]|].
      split; [rewrite M1; exact Hnr|split; [rewrite M2; exact Hns|split; [rewrite M3; exact Hth|]]].
      split; [rewrite M4; reflexivity|split; [rewrite M5; reflexivity|]].
      split; [rewrite M6; unfold st_pre; cbn [es_roles upd_mbar upd_role]; rewrite Nat.eqb_refl; reflexivity|].
      split; [intros q Hq; rewrite M6; unfold st_pre; cbn [es_roles upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq q (env_role rp)) Hq); reflexivity|].
      split; [rewrite M7; unfold st_pre; cbn [es_mbars upd_mbar upd_role]; rewrite Nat.eqb_refl; reflexivity|].
      split; [intros m Hm; rewrite M7; unfold st_pre; cbn [es_mbars upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq m m_t) Hm); reflexivity|].
      split; [intros x Hin Hown; apply Hfl1; [exact Hin|exact Hown]|].
      split.
      { intros x Hni; unfold st1; rewrite fold_left_slots_other with (P := fun s0 => ~ In s0 (mb_phase_slots mbf));
          [reflexivity|intros acc y Hy Hx; unfold fslot; destruct (sl_owner (es_slots acc y)); try reflexivity;
           match goal with |- context[if ?c then _ else _] => destruct c; [cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq x y) ltac:(intro; subst; contradiction)); reflexivity|reflexivity] end
          |exact Hni]. }
      split; [cbn [teach]; unfold close_phase; rewrite Hph0, Hph1, (proj2 (Nat.eqb_neq (mb_phase mbf) (S (mb_phase mbf))) ltac:(lia)), Henv1; reflexivity|rewrite M8; reflexivity].
    - (* Non-final completion step *)
      unfold mbar_maybe_complete in Hstep; cbv zeta in Hstep.
      assert (Hcond : ((mb_arrived mb_mid =? mb_init_arrivals mb_mid) && (mb_pending_tx mb_mid =? 0) &&
                       (mb_completed_tmas mb_mid =? mb_issued_tmas mb_mid)) = false)
        by (unfold mb_mid; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas Nat.eqb]; rewrite andb_false_r; reflexivity).
      rewrite Hcond in Hstep; cbv iota in Hstep.
      set (st_mid := upd_mbar st m_t mb_mid).
      fold st_mid in Hstep.
      assert (Htc : teach st st_mid ks (ActMbarTmaComplete m_t) = ks).
      { cbn [teach]; unfold close_phase, phase_of; rewrite Embf; unfold st_mid; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; unfold mb_mid; cbn [mb_phase]; rewrite Nat.eqb_refl; reflexivity. }
      destruct (IH m_t st_mid ks p mb_mid ltac:(lia) Hnr Hns Hth
                  ltac:(unfold st_mid; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; reflexivity)
                  Hia Har eq_refl ltac:(unfold mb_mid; cbn; lia))
        as (tr2 & st2 & ks2 & Hk2 & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13).
      exists ((ActMbarTmaComplete m_t, act_phase st (ActMbarTmaComplete m_t)) :: tr2), st2, ks2.
      split; [econstructor; [eapply ReadyTma; [exact Embf|lia]|exact Hstep|reflexivity|rewrite Htc; exact Hk2]|].
      split; [exact A1|split; [exact A2|split; [exact A3|split; [exact A4|split; [exact A5|]]]]].
      split; [exact A6|split; [exact A7|split; [exact A8|]]].
      split; [intros m Hm; rewrite A9 by exact Hm; unfold st_mid; cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq m m_t) Hm); reflexivity|].
      split; [exact A10|split; [exact A11|split; [exact A12|exact A13]]].
  Qed.

  (** Execute producer's converter steps [ppc_conv] when [pcr_conv_mode rp = true] *)
  Lemma ksched_conv_steps : forall s vis dr dw wr steps st ks p tail,
    pcr_conv_mode rp = true -> s < pcr_R rp ->
    es_n_roles st = n_roles rp -> es_n_slots st = pcr_n_slots rp -> es_role_threads st = pc_threads rp ->
    prod_bar_ok rp st ->
    rs_wgmma_queue (es_roles st (prod_role rp)) = [] ->
    rs_wgmma_pending_regs (es_roles st (prod_role rp)) = [] ->
    conv_steps_ok rp s vis dr dw wr steps ->
    p (prod_role rp) = flat_map (conv_step_acts rp) steps ++ tail ->
    (forall r0 x0, In (r0, x0) (es_unfenced st) -> r0 = prod_role rp /\ In x0 (pcr_stage_slots rp s)) ->
    (forall f, count_of (kn_all ks (prod_role rp)) f <= count_of (kn_lead ks (prod_role rp)) f) ->
    ks_bounded st ks ->
    (forall x, In x (pcr_stage_slots rp s) ->
      sl_owner (es_slots st x) = OwnerNone /\
      (In x vis -> ~ In x dw -> proxy_generic_ok (sl_proxy (es_slots st x)) = true /\
        slot_has_visible_writer (rs_vc (es_roles st (prod_role rp))) (es_slots st x) = true /\
        knows_writer st ks (kn_all ks (prod_role rp)) x = true) /\
      (~ In x dw ->
        slot_writer_happens_before (rs_vc (es_roles st (prod_role rp))) (es_slots st x) = true /\
        knows_writer st ks (kn_all ks (prod_role rp)) x = true /\
        (~ In x dr ->
          slot_readers_happen_before (rs_vc (es_roles st (prod_role rp))) (es_slots st x) = true /\
          knows_readers st (kn_all ks (prod_role rp)) x = true)) /\
      (In x wr ->
        sl_proxy (es_slots st x) = VisGeneric /\ sl_readers (es_slots st x) = [] /\
        exists we, sl_writer (es_slots st x) = Some (prod_role rp, we) /\ we <= own_epoch st (prod_role rp)) /\
      (In x dw ->
        sl_proxy (es_slots st x) = VisGeneric /\ sl_readers (es_slots st x) = [] /\
        exists we, sl_writer (es_slots st x) = Some (prod_role rp, we) /\ we <= own_epoch st (prod_role rp)) /\
      (In x dr ->
        forall rr re, In (rr, re) (sl_readers (es_slots st x)) ->
          (rr = prod_role rp /\ re <= own_epoch st (prod_role rp)) \/
          (re <= rs_vc (es_roles st (prod_role rp)) rr /\ knows (kn_all ks (prod_role rp)) (FAcc rr) re = true))) ->
    exists tr st1 ks1 p1,
      ksched st ks p tr st1 ks1 p1 /\
      p1 (prod_role rp) = tail /\ (forall q, q <> prod_role rp -> p1 q = p q) /\
      es_n_roles st1 = n_roles rp /\ es_n_slots st1 = pcr_n_slots rp /\ es_role_threads st1 = pc_threads rp /\
      es_mbars st1 = es_mbars st /\
      (forall b, b <> prod_bar rp -> es_bars st1 b = es_bars st b) /\
      prod_bar_ok rp st1 /\
      (exists pref, es_syncs st1 = pref ++ es_syncs st) /\
      (forall r0 x0, In (r0, x0) (es_unfenced st1) -> r0 = prod_role rp /\ In x0 (pcr_stage_slots rp s)) /\
      (forall q, q <> prod_role rp -> es_roles st1 q = es_roles st q) /\
      (forall q0, rs_vc (es_roles st (prod_role rp)) q0 <= rs_vc (es_roles st1 (prod_role rp)) q0) /\
      rs_wgmma_queue (es_roles st1 (prod_role rp)) = [] /\
      rs_wgmma_pending_smem (es_roles st1 (prod_role rp)) = rs_wgmma_pending_smem (es_roles st (prod_role rp)) /\
      rs_wgmma_pending_regs (es_roles st1 (prod_role rp)) = [] /\
      rs_bulk_queue (es_roles st1 (prod_role rp)) = rs_bulk_queue (es_roles st (prod_role rp)) /\
      rs_bulk_pending (es_roles st1 (prod_role rp)) = rs_bulk_pending (es_roles st (prod_role rp)) /\
      (forall x, ~ In x (pcr_stage_slots rp s) -> es_slots st1 x = es_slots st x) /\
      (forall x, In x (pcr_stage_slots rp s) ->
        sl_owner (es_slots st1 x) = OwnerNone /\ sl_proxy (es_slots st1 x) = VisGeneric /\ sl_readers (es_slots st1 x) = [] /\
        exists we, sl_writer (es_slots st1 x) = Some (prod_role rp, we) /\ we <= own_epoch st1 (prod_role rp)) /\
      (forall q, q <> prod_role rp -> kn_all ks1 q = kn_all ks q /\ kn_lead ks1 q = kn_lead ks q) /\
      (forall f, count_of (kn_all ks (prod_role rp)) f <= count_of (kn_all ks1 (prod_role rp)) f /\
                 count_of (kn_lead ks (prod_role rp)) f <= count_of (kn_lead ks1 (prod_role rp)) f /\
                 count_of (kn_all ks1 (prod_role rp)) f <= count_of (kn_lead ks1 (prod_role rp)) f) /\
      kn_fence ks1 = kn_fence ks /\ kn_now ks1 = kn_now ks /\ kn_done ks1 = kn_done ks /\
      kn_env ks1 = kn_env ks /\ kn_px ks1 = kn_px ks /\ kn_init ks1 = kn_init ks /\ kn_rf ks1 = kn_rf ks /\
      ks_bounded st1 ks1.
  Proof.
    intros s vis dr dw wr steps. revert vis dr dw wr.
    induction steps as [|step rest IH]; intros vis dr dw wr st ks p tail Ecm Hs Hnr Hns Hth Hpbr Hpq Hpr Hcok Hprog Huf Hall_le Hkb Hsl.
    - cbn [flat_map app] in Hprog.
      exists [], st, ks, p; split; [apply KSNil|split; [exact Hprog|split; [intros; reflexivity|]]].
      split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [reflexivity|split; [intros; reflexivity|split; [exact Hpbr|]]]]]].
      split; [exists []; reflexivity|split; [exact Huf|split; [intros; reflexivity|split; [intros; lia|]]]].
      split; [exact Hpq|split; [reflexivity|split; [exact Hpr|split; [reflexivity|split; [reflexivity|]]]]].
      split; [intros; reflexivity|split; [intros x Hx; destruct (Hsl x Hx) as (O & _ & _ & W & _ & _); destruct (W (Hcok x Hx)) as (Px & Rd & Wr); split; [exact O|split; [exact Px|split; [exact Rd|exact Wr]]]|]].
      split; [intros; split; reflexivity|split; [intros f; split; [lia|split; [lia|apply Hall_le]]|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|exact Hkb]]]]]]]]].
    - assert (Hpr_lt : prod_role rp < n_roles rp) by (unfold prod_role, n_roles; lia).
      cbn [flat_map conv_step_acts] in Hprog; rewrite <- !app_assoc in Hprog; cbn [app] in Hprog.
      destruct step as [acts|x|x|]; cbn [conv_steps_ok] in Hcok.
      + (* ConvSc acts *)
        destruct Hcok as [Hsc Hcok'].
        destruct (ksched_sc_list (prod_role rp) acts st ks p (flat_map (conv_step_acts rp) rest ++ tail)
                    Hnr Hth Hpr_lt Hsc Hprog ltac:(intros rg _; apply reg_in_flight_nil; assumption))
          as (tr1 & st1 & p1 & Hk1 & Hp1r & Hp1o & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & _ & E6s & Ebq).
        destruct (E8 (prod_role rp)) as (Evp & Eq1 & Eq2 & Eq3); destruct (Ebq (prod_role rp)) as [Bq1 Bq2].
        assert (Hcb1 : forall f, cur_bound st ks f = cur_bound st1 ks f).
        { intros [r0|r0|m0]; cbn [cur_bound]; [unfold own_epoch; destruct (E8 r0) as [V _]; congruence|reflexivity|unfold phase_of; rewrite E5; reflexivity]. }
        assert (Hkb1 : ks_bounded st1 ks) by (eapply ks_bounded_cur_mono; [intros f; rewrite Hcb1; lia|exact Hkb]).
        destruct (IH vis dr dw wr st1 ks p1 tail Ecm Hs ltac:(congruence) ltac:(congruence) ltac:(congruence)
                    ltac:(intro Ec; rewrite E6; exact (Hpbr Ec)) ltac:(congruence) ltac:(congruence) Hcok' Hp1r
                    ltac:(rewrite E7; exact Huf) Hall_le Hkb1)
          as (tr2 & st2 & ks2 & p2 & Hk2 & P2r & P2o & F1 & F2 & F3 & F4 & F5 & F6 & [pref F7] & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27).
        * intros x0 Hx0; destruct (Hsl x0 Hx0) as (O & V & C & W & D & R); rewrite E4, Evp;
          split; [exact O|split; [intros Hv Hndw; destruct (V Hv Hndw) as (A1 & A2 & A3); split; [exact A1|split; [exact A2|unfold knows_writer, role_env; rewrite E1, E4; exact A3]]|]].
          split; [intros Hnd2; destruct (C Hnd2) as (A1 & A3 & A24); split; [exact A1|split; [unfold knows_writer, role_env; rewrite E1, E4; exact A3|intros Hnd1; destruct (A24 Hnd1) as [A2 A4]; split; [exact A2|unfold knows_readers; rewrite E4; exact A4]]]|].
          unfold own_epoch in *; rewrite Evp; split; [exact W|split; [exact D|exact R]].
        * exists (tr1 ++ tr2), st2, ks2, p2.
          split; [eapply ksched_trans; [exact Hk1|exact Hk2]|split; [exact P2r|split; [intros q Hq; rewrite P2o, Hp1o by exact Hq; reflexivity|]]].
          split; [exact F1|split; [exact F2|split; [exact F3|split; [congruence|split; [intros b Hb; rewrite F5, E6 by exact Hb; reflexivity|split; [exact F6|]]]]]].
          split; [exists pref; rewrite F7, E6s; reflexivity|split; [exact F8|split; [intros q Hq; rewrite F9, E9 by exact Hq; reflexivity|split; [intros q0; rewrite <- Evp; apply F10|]]]].
          split; [exact F11|split; [congruence|split; [exact F13|split; [congruence|split; [congruence|]]]]].
          split; [intros x0 Hni; rewrite F16, E4 by exact Hni; reflexivity|split; [exact F17|split; [exact F18|split; [exact F19|]]]].
          split; [exact F20|split; [exact F21|split; [exact F22|split; [exact F23|split; [exact F24|split; [exact F25|split; [exact F26|exact F27]]]]]]].
      + (* ConvRead x *)
        destruct Hcok as (Hxin & Hvis_x & Hndw_x & Hcok').
        assert (Hx_lt : x < pcr_n_slots rp) by (apply (proj1 (Forall_forall _ _) (proj2 (proj2 (pcr_Hslots_ok rp Hwf s Hs)))); exact Hxin).
        assert (Hwf_g : act_wf st (ActGenericRead (prod_role rp) x) = true)
          by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, slot_ok; rewrite Hnr, Hns, Hth, layout_ok_pc by exact Hwf;
              rewrite (proj2 (Nat.ltb_lt _ _) Hpr_lt), (proj2 (Nat.ltb_lt _ _) Hx_lt); reflexivity).
        destruct (Hsl x Hxin) as (Hown_x & Hvis_ok & _ & _ & _ & _); destruct (Hvis_ok Hvis_x Hndw_x) as (Hpx_x & Hvw_x & Hkw_x).
        set (vc1 := vc_inc (prod_role rp) (rs_vc (es_roles st (prod_role rp)))).
        set (sl1 := mk_slot_record (sl_writer (es_slots st x)) (epoch_pair_add (prod_role rp) (vc1 (prod_role rp)) (sl_readers (es_slots st x))) (sl_proxy (es_slots st x)) (sl_owner (es_slots st x))).
        set (st1 := upd_slot (upd_role (set_unfenced st (unfenced_add (prod_role rp) x (es_unfenced st))) (prod_role rp) (set_role_vc (es_roles st (prod_role rp)) vc1)) x sl1).
        assert (Hs1 : epoch_step st (ActGenericRead (prod_role rp) x) = Some st1).
        { rewrite epoch_step_unfold_wf by exact Hwf_g; cbn [epoch_step_core];
          unfold st1, sl1; rewrite Hown_x, Hvw_x, Hpx_x; reflexivity. }
        assert (Hvc_ge : forall q0, rs_vc (es_roles st (prod_role rp)) q0 <= rs_vc (es_roles st1 (prod_role rp)) q0).
        { intros q0; unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc];
          unfold vc1; apply vc_inc_ge. }
        assert (Hcb1 : forall f, cur_bound st ks f <= cur_bound st1 ks f).
        { apply cur_bound_mono; [intros r0; unfold own_epoch; destruct (Nat.eq_dec r0 (prod_role rp)) as [->|Hne]; [apply Hvc_ge|unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite (proj2 (Nat.eqb_neq r0 (prod_role rp)) Hne); lia]
                                |intros; lia|intros; unfold phase_of, st1; cbn; lia]. }
        assert (Hkb1 : ks_bounded st1 ks) by (eapply ks_bounded_cur_mono; [exact Hcb1|exact Hkb]).
        destruct (IH vis (x :: dr) dw (remove Nat.eq_dec x wr) st1 ks (set_prog p (prod_role rp) (flat_map (conv_step_acts rp) rest ++ tail)) tail
                    Ecm Hs Hnr Hns Hth Hpbr
                    ltac:(unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; exact Hpq)
                    ltac:(unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; exact Hpr)
                    Hcok' ltac:(unfold set_prog; rewrite Nat.eqb_refl; reflexivity)
                    ltac:(intros r0 x0 Hin; unfold st1 in Hin; cbn [es_unfenced upd_slot upd_role set_unfenced] in Hin; apply unfenced_add_in in Hin as [[-> ->]|Hin]; [split; [reflexivity|exact Hxin]|apply Huf; exact Hin])
                    Hall_le Hkb1)
          as (tr2 & st2 & ks2 & p2 & Hk2 & P2r & P2o & F1 & F2 & F3 & F4 & F5 & F6 & [pref F7] & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27).
        * intros x0 Hx0; destruct (Hsl x0 Hx0) as (O & V & C & W & D & R).
          assert (Esl0 : sl_owner (es_slots st1 x0) = sl_owner (es_slots st x0) /\
                         sl_proxy (es_slots st1 x0) = sl_proxy (es_slots st x0) /\
                         sl_writer (es_slots st1 x0) = sl_writer (es_slots st x0))
            by (unfold st1; cbn [es_slots upd_slot upd_role set_unfenced]; destruct (Nat.eqb_spec x0 x) as [->|]; repeat split).
          destruct Esl0 as (O0 & P0 & W0).
          split; [rewrite O0; exact O|].
          split.
          { intros Hv Hndw; destruct (V Hv Hndw) as (A1 & A2 & A3); split; [rewrite P0; exact A1|split; [|unfold knows_writer, role_env; rewrite W0; exact A3]].
            unfold slot_has_visible_writer in *; rewrite W0; destruct (sl_writer (es_slots st x0)) as [[wr0 we0]|]; [|discriminate];
            apply vc_happens_after_iff in A2; apply vc_happens_after_iff; eapply Nat.le_trans; [exact A2|apply Hvc_ge]. }
          split.
          { intros Hnd2; destruct (C Hnd2) as (A1 & A3 & A24); split.
            - unfold slot_writer_happens_before in *; rewrite W0; destruct (sl_writer (es_slots st x0)) as [[wr0 we0]|]; [|reflexivity];
              apply vc_happens_after_iff in A1; apply vc_happens_after_iff; eapply Nat.le_trans; [exact A1|apply Hvc_ge].
            - split; [unfold knows_writer, role_env; rewrite W0; exact A3|].
              intros Hnd1; assert (Hnex : x0 <> x) by (intro E; apply Hnd1; left; symmetry; exact E);
              assert (Hndr : ~ In x0 dr) by (intro Hin; apply Hnd1; right; exact Hin);
              destruct (A24 Hndr) as [A2 A4];
              assert (Esx : es_slots st1 x0 = es_slots st x0) by (unfold st1; cbn [es_slots upd_slot upd_role set_unfenced]; rewrite (proj2 (Nat.eqb_neq x0 x) Hnex); reflexivity);
              rewrite Esx; split;
                [unfold slot_readers_happen_before in *; rewrite forallb_forall in A2 |- *; intros [rr0 re0] Hin;
                 specialize (A2 (rr0, re0) Hin); apply vc_happens_after_iff in A2; apply vc_happens_after_iff; eapply Nat.le_trans; [exact A2|apply Hvc_ge]
                |unfold knows_readers; rewrite Esx; exact A4]. }
          split.
          { intro Hw; apply in_remove in Hw as [Hw Hnex]; destruct (W Hw) as (A1 & A2 & [we [Ew Hwe]]).
            assert (Esx : es_slots st1 x0 = es_slots st x0) by (unfold st1; cbn [es_slots upd_slot upd_role set_unfenced]; rewrite (proj2 (Nat.eqb_neq x0 x) Hnex); reflexivity).
            rewrite Esx; split; [exact A1|split; [exact A2|exists we; split; [exact Ew|eapply Nat.le_trans; [exact Hwe|apply Hvc_ge]]]]. }
          split.
          { intro Hd; assert (Hnex : x0 <> x) by (intro E; subst x0; contradiction).
            destruct (D Hd) as (A1 & A2 & [we [Ew Hwe]]).
            assert (Esx : es_slots st1 x0 = es_slots st x0) by (unfold st1; cbn [es_slots upd_slot upd_role set_unfenced]; rewrite (proj2 (Nat.eqb_neq x0 x) Hnex); reflexivity).
            rewrite Esx; split; [exact A1|split; [exact A2|exists we; split; [exact Ew|eapply Nat.le_trans; [exact Hwe|apply Hvc_ge]]]]. }
          intros [<-|Hdr] rr re Hin.
          -- unfold st1 in Hin; cbn [es_slots upd_slot upd_role set_unfenced] in Hin; rewrite Nat.eqb_refl in Hin; cbn [sl_readers sl1] in Hin.
             apply epoch_pair_add_in in Hin as [[-> ->]|Hin0].
             ++ left; split; [reflexivity|unfold own_epoch, st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; lia].
             ++ destruct (in_dec Nat.eq_dec x dr) as [Hin_dr|Hni_dr].
                ** destruct (R Hin_dr rr re Hin0) as [[-> Hle]|[Hle Hkn]]; [left; split; [reflexivity|eapply Nat.le_trans; [exact Hle|apply Hvc_ge]]|right; split; [eapply Nat.le_trans; [exact Hle|apply Hvc_ge]|exact Hkn]].
                ** destruct (proj2 (proj2 (C Hndw_x)) Hni_dr) as [A2 A4]; unfold slot_readers_happen_before in A2; unfold knows_readers in A4; rewrite forallb_forall in A2, A4;
                   right; split; [specialize (A2 (rr, re) Hin0); apply vc_happens_after_iff in A2; eapply Nat.le_trans; [exact A2|apply Hvc_ge]|exact (A4 (rr, re) Hin0)].
          -- destruct (Nat.eq_dec x0 x) as [->|Hnex].
             ++ unfold st1 in Hin; cbn [es_slots upd_slot upd_role set_unfenced] in Hin; rewrite Nat.eqb_refl in Hin; cbn [sl_readers sl1] in Hin;
                apply epoch_pair_add_in in Hin as [[-> ->]|Hin0];
                [left; split; [reflexivity|unfold own_epoch, st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; lia]|];
                destruct (R Hdr rr re Hin0) as [[-> Hle]|[Hle Hkn]]; [left; split; [reflexivity|eapply Nat.le_trans; [exact Hle|apply Hvc_ge]]|right; split; [eapply Nat.le_trans; [exact Hle|apply Hvc_ge]|exact Hkn]].
             ++ unfold st1 in Hin; cbn [es_slots upd_slot upd_role set_unfenced] in Hin; rewrite (proj2 (Nat.eqb_neq x0 x) Hnex) in Hin;
                destruct (R Hdr rr re Hin) as [[-> Hle]|[Hle Hkn]]; [left; split; [reflexivity|eapply Nat.le_trans; [exact Hle|apply Hvc_ge]]|right; split; [eapply Nat.le_trans; [exact Hle|apply Hvc_ge]|exact Hkn]].
        * exists ((ActGenericRead (prod_role rp) x, act_phase st (ActGenericRead (prod_role rp) x)) :: tr2), st2, ks2, p2.
          split; [econstructor; [eapply ReadyRole; [exact Hprog|reflexivity]|exact Hs1|cbn [needs_met]; exact Hkw_x|cbn [teach]; exact Hk2]|].
          split; [exact P2r|split; [intros q Hq; rewrite P2o by exact Hq; unfold set_prog; rewrite (proj2 (Nat.eqb_neq q (prod_role rp)) Hq); reflexivity|]].
          split; [exact F1|split; [exact F2|split; [exact F3|split; [exact F4|split; [exact F5|split; [exact F6|]]]]]].
          split; [exists pref; exact F7|split; [exact F8|split; [intros q Hq; rewrite F9 by exact Hq; unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite (proj2 (Nat.eqb_neq q (prod_role rp)) Hq); reflexivity|]]].
          split; [intros q0; eapply Nat.le_trans; [apply Hvc_ge|apply F10]|].
          split; [exact F11|split; [rewrite F12; unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; reflexivity|split; [exact F13|split; [rewrite F14; unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; reflexivity|split; [rewrite F15; unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; reflexivity|]]]]].
          split; [intros x0 Hni; rewrite F16 by exact Hni; unfold st1; cbn [es_slots upd_slot upd_role set_unfenced]; rewrite (proj2 (Nat.eqb_neq x0 x) ltac:(intro E; subst x0; contradiction)); reflexivity|].
          split; [exact F17|split; [exact F18|split; [exact F19|split; [exact F20|split; [exact F21|split; [exact F22|split; [exact F23|split; [exact F24|split; [exact F25|split; [exact F26|exact F27]]]]]]]]]].
      + (* ConvWrite x *)
        destruct Hcok as (Hxin & Hndr_x & Hndw_x & Hcok').
        assert (Hx_lt : x < pcr_n_slots rp) by (apply (proj1 (Forall_forall _ _) (proj2 (proj2 (pcr_Hslots_ok rp Hwf s Hs)))); exact Hxin).
        assert (Hwf_g : act_wf st (ActGenericWrite (prod_role rp) x) = true)
          by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, slot_ok; rewrite Hnr, Hns, Hth, layout_ok_pc by exact Hwf;
              rewrite (proj2 (Nat.ltb_lt _ _) Hpr_lt), (proj2 (Nat.ltb_lt _ _) Hx_lt); reflexivity).
        destruct (Hsl x Hxin) as (Hown_x & _ & Hcl_x & _ & _ & _); destruct (Hcl_x Hndw_x) as (Hwhb_x & Hkw_x & Hrd_x); destruct (Hrd_x Hndr_x) as (Hrhb_x & Hkr_x).
        set (vc1 := vc_inc (prod_role rp) (rs_vc (es_roles st (prod_role rp)))).
        set (sl1 := mk_slot_record (Some (prod_role rp, vc1 (prod_role rp))) [] VisGeneric OwnerNone).
        set (st1 := upd_slot (upd_role st (prod_role rp) (set_role_vc (es_roles st (prod_role rp)) vc1)) x sl1).
        assert (Hs1 : epoch_step st (ActGenericWrite (prod_role rp) x) = Some st1).
        { rewrite epoch_step_unfold_wf by exact Hwf_g; cbn [epoch_step_core];
          unfold slot_writable_by; rewrite Hown_x, Hwhb_x, Hrhb_x; reflexivity. }
        assert (Hvc_ge : forall q0, rs_vc (es_roles st (prod_role rp)) q0 <= rs_vc (es_roles st1 (prod_role rp)) q0).
        { intros q0; unfold st1; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc];
          unfold vc1; apply vc_inc_ge. }
        assert (Hcb1 : forall f, cur_bound st ks f <= cur_bound st1 ks f).
        { apply cur_bound_mono; [intros r0; unfold own_epoch; destruct (Nat.eq_dec r0 (prod_role rp)) as [->|Hne]; [apply Hvc_ge|unfold st1; cbn [es_roles upd_slot upd_role]; rewrite (proj2 (Nat.eqb_neq r0 (prod_role rp)) Hne); lia]
                                |intros; lia|intros; unfold phase_of, st1; cbn; lia]. }
        assert (Hkb1 : ks_bounded st1 ks) by (eapply ks_bounded_cur_mono; [exact Hcb1|exact Hkb]).
        destruct (IH vis dr (x :: dw) (x :: wr) st1 ks (set_prog p (prod_role rp) (flat_map (conv_step_acts rp) rest ++ tail)) tail
                    Ecm Hs Hnr Hns Hth Hpbr
                    ltac:(unfold st1; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; exact Hpq)
                    ltac:(unfold st1; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; exact Hpr)
                    Hcok' ltac:(unfold set_prog; rewrite Nat.eqb_refl; reflexivity) Huf Hall_le Hkb1)
          as (tr2 & st2 & ks2 & p2 & Hk2 & P2r & P2o & F1 & F2 & F3 & F4 & F5 & F6 & [pref F7] & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27).
        * intros x0 Hx0; destruct (Nat.eq_dec x0 x) as [->|Hnex].
          -- unfold st1; cbn [es_slots upd_slot upd_role]; rewrite Nat.eqb_refl; cbn [sl_owner sl_proxy sl_writer sl_readers sl1].
             split; [reflexivity|].
             split; [intros _ Hndw; exfalso; apply Hndw; left; reflexivity|].
             split; [intros Hndw; exfalso; apply Hndw; left; reflexivity|].
             split; [intros _; split; [reflexivity|split; [reflexivity|exists (vc1 (prod_role rp)); split; [reflexivity|unfold own_epoch, st1; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; lia]]]|].
             split; [intros _; split; [reflexivity|split; [reflexivity|exists (vc1 (prod_role rp)); split; [reflexivity|unfold own_epoch, st1; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; lia]]]|].
             intros Hdr; exfalso; exact (Hndr_x Hdr).
          -- assert (Esx : es_slots st1 x0 = es_slots st x0) by (unfold st1; cbn [es_slots upd_slot upd_role]; rewrite (proj2 (Nat.eqb_neq x0 x) Hnex); reflexivity).
             destruct (Hsl x0 Hx0) as (O & V & C & W & D & R); rewrite Esx.
             split; [exact O|].
             split.
             { intros Hv Hndw; assert (Hndw0 : ~ In x0 dw) by (intro Hin; apply Hndw; right; exact Hin);
               destruct (V Hv Hndw0) as (A1 & A2 & A3); split; [exact A1|split; [|unfold knows_writer, role_env; rewrite Esx; exact A3]].
               unfold slot_has_visible_writer in *; destruct (sl_writer (es_slots st x0)) as [[wr0 we0]|]; [|discriminate];
               apply vc_happens_after_iff in A2; apply vc_happens_after_iff; eapply Nat.le_trans; [exact A2|apply Hvc_ge]. }
             split.
             { intros Hnd2; assert (Hndw0 : ~ In x0 dw) by (intro Hin; apply Hnd2; right; exact Hin).
               destruct (C Hndw0) as (A1 & A3 & A24); split.
               - unfold slot_writer_happens_before in *; destruct (sl_writer (es_slots st x0)) as [[wr0 we0]|]; [|reflexivity];
                 apply vc_happens_after_iff in A1; apply vc_happens_after_iff; eapply Nat.le_trans; [exact A1|apply Hvc_ge].
               - split; [unfold knows_writer, role_env; rewrite Esx; exact A3|].
                 intros Hnd1; destruct (A24 Hnd1) as [A2 A4]; split;
                   [unfold slot_readers_happen_before in *; rewrite forallb_forall in A2 |- *; intros [rr0 re0] Hin;
                    specialize (A2 (rr0, re0) Hin); apply vc_happens_after_iff in A2; apply vc_happens_after_iff; eapply Nat.le_trans; [exact A2|apply Hvc_ge]
                   |unfold knows_readers; rewrite Esx; exact A4]. }
             split; [intros [->|Hw]; [contradiction|destruct (W Hw) as (A1 & A2 & [we [Ew Hwe]]); split; [exact A1|split; [exact A2|exists we; split; [exact Ew|eapply Nat.le_trans; [exact Hwe|apply Hvc_ge]]]]]|].
             split; [intros [->|Hd]; [contradiction|destruct (D Hd) as (A1 & A2 & [we [Ew Hwe]]); split; [exact A1|split; [exact A2|exists we; split; [exact Ew|eapply Nat.le_trans; [exact Hwe|apply Hvc_ge]]]]]|].
             intros Hdr rr re Hin; destruct (R Hdr rr re Hin) as [[-> Hle]|[Hle Hkn]]; [left; split; [reflexivity|eapply Nat.le_trans; [exact Hle|apply Hvc_ge]]|right; split; [eapply Nat.le_trans; [exact Hle|apply Hvc_ge]|exact Hkn]].
        * exists ((ActGenericWrite (prod_role rp) x, act_phase st (ActGenericWrite (prod_role rp) x)) :: tr2), st2, ks2, p2.
          split; [econstructor; [eapply ReadyRole; [exact Hprog|reflexivity]|exact Hs1|cbn [needs_met]; rewrite Hkw_x, Hkr_x; reflexivity|cbn [teach]; exact Hk2]|].
          split; [exact P2r|split; [intros q Hq; rewrite P2o by exact Hq; unfold set_prog; rewrite (proj2 (Nat.eqb_neq q (prod_role rp)) Hq); reflexivity|]].
          split; [exact F1|split; [exact F2|split; [exact F3|split; [exact F4|split; [exact F5|split; [exact F6|]]]]]].
          split; [exists pref; exact F7|split; [exact F8|split; [intros q Hq; rewrite F9 by exact Hq; unfold st1; cbn [es_roles upd_slot upd_role]; rewrite (proj2 (Nat.eqb_neq q (prod_role rp)) Hq); reflexivity|]]].
          split; [intros q0; eapply Nat.le_trans; [apply Hvc_ge|apply F10]|].
          split; [exact F11|split; [rewrite F12; unfold st1; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; reflexivity|split; [exact F13|split; [rewrite F14; unfold st1; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; reflexivity|split; [rewrite F15; unfold st1; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; reflexivity|]]]]].
          split; [intros x0 Hni; rewrite F16 by exact Hni; unfold st1; cbn [es_slots upd_slot upd_role]; rewrite (proj2 (Nat.eqb_neq x0 x) ltac:(intro E; subst x0; contradiction)); reflexivity|].
          split; [exact F17|split; [exact F18|split; [exact F19|split; [exact F20|split; [exact F21|split; [exact F22|split; [exact F23|split; [exact F24|split; [exact F25|split; [exact F26|exact F27]]]]]]]]]].
      + (* ConvBar *)
        set (ab := ActBarSync (prod_bar rp) [prod_role rp] (pcr_prod_threads rp)).
        assert (Hwf_b : act_wf st ab = true).
        { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, role_threads_sum, ab; rewrite Hnr, Hth, layout_ok_pc by exact Hwf;
          cbn [forallb nodupb nat_in_list existsb map fold_right negb];
          rewrite (proj2 (Nat.ltb_lt _ _) Hpr_lt); unfold pc_threads, prod_role;
          rewrite Nat.ltb_irrefl, Nat.add_0_r, Nat.eqb_refl;
          assert (Hpb : prod_bar rp < 16) by (unfold prod_bar; pose proof (proj1 (pcr_Hconv_ok rp Hwf Ecm)); lia);
          rewrite (proj2 (Nat.ltb_lt _ _) Hpb); reflexivity. }
        set (st_b := bar_bind st (prod_bar rp) [prod_role rp] (pcr_prod_threads rp)).
        set (st1 := bar_sync_apply st_b [prod_role rp]).
        assert (Hs1 : epoch_step st ab = Some st1).
        { rewrite epoch_step_unfold_wf by exact Hwf_b; unfold ab; cbn [epoch_step_core].
          destruct (Hpbr Ecm) as [Hb_none|Hb_same];
            [rewrite (bar_ok_fresh st _ _ _ Hb_none); reflexivity
            |rewrite (bar_ok_bound_same st _ _ _ Hb_same); reflexivity]. }
        assert (Hb_meta : es_n_roles st_b = n_roles rp /\ es_n_slots st_b = pcr_n_slots rp /\ es_role_threads st_b = pc_threads rp /\
                          es_roles st_b = es_roles st /\ es_slots st_b = es_slots st /\ es_mbars st_b = es_mbars st /\
                          es_unfenced st_b = es_unfenced st /\ es_syncs st_b = es_syncs st /\
                          es_bars st_b (prod_bar rp) = Some ([prod_role rp], pcr_prod_threads rp) /\
                          (forall b, b <> prod_bar rp -> es_bars st_b b = es_bars st b)).
        { unfold st_b; destruct (Hpbr Ecm) as [Hb_none|Hb_same].
          - rewrite (bar_bind_fresh st _ _ _ Hb_none); cbn [es_n_roles es_n_slots es_role_threads es_roles es_slots es_mbars es_unfenced es_syncs es_bars upd_bar]; repeat split; try assumption; [rewrite Nat.eqb_refl; reflexivity|intros b Hb; destruct (Nat.eqb_spec b (prod_bar rp)); [lia|reflexivity]].
          - rewrite (bar_bind_bound st _ _ _ _ Hb_same); repeat split; try assumption; intros; reflexivity. }
        destruct Hb_meta as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
        pose proof (bar_sync_keeps_queues st_b [prod_role rp]) as Hbk.
        destruct (Hbk (prod_role rp)) as (Q1 & Q2 & Q3 & Bsl & Bmb & _ & Bbr & Buf & Bnr & Bns & Bth).
        assert (Hst1_syn : es_syncs st1 = [prod_role rp] :: es_syncs st)
          by (unfold st1; rewrite bar_sync_apply_syncs, B8; reflexivity).
        assert (Hst1_ro : forall q, q <> prod_role rp -> es_roles st1 q = es_roles st q)
          by (intros q Hq; unfold st1, bar_sync_apply, log_sync; cbn [es_roles upd_role fold_left]; rewrite !(proj2 (Nat.eqb_neq q (prod_role rp)) Hq), B4; reflexivity).
        assert (Hvc_ge : forall q0, rs_vc (es_roles st (prod_role rp)) q0 <= rs_vc (es_roles st1 (prod_role rp)) q0).
        { intros q0; pose proof (bar_sync_vc_ge_any st_b [prod_role rp] (prod_role rp) (prod_role rp) q0 (or_introl eq_refl) (or_introl eq_refl)) as Hm; rewrite B4 in Hm; exact Hm. }
        assert (Hst1_bq : rs_bulk_queue (es_roles st1 (prod_role rp)) = rs_bulk_queue (es_roles st (prod_role rp)) /\
                          rs_bulk_pending (es_roles st1 (prod_role rp)) = rs_bulk_pending (es_roles st (prod_role rp)))
          by (unfold st1, bar_sync_apply, log_sync; cbn [es_roles upd_role fold_left]; rewrite Nat.eqb_refl, B4; split; reflexivity).
        set (ks1 := teach st st1 ks ab).
        set (kp := know_join (role_gives st ks (prod_role rp)) []).
        assert (Hks1_eq : ks1 = set_kn ks (fun r => if nat_in_list r [prod_role rp] then kp else kn_all ks r)
                                          (fun r => if nat_in_list r [prod_role rp] then kp else kn_lead ks r) (kn_now ks))
          by reflexivity.
        assert (Hkp_ge : forall f, count_of (kn_lead ks (prod_role rp)) f <= count_of kp f /\
                                   count_of (kn_all ks (prod_role rp)) f <= count_of kp f).
        { intros f; pose proof (count_of_join_ge_l (role_gives st ks (prod_role rp)) [] f) as Hjl.
          change (know_join (role_gives st ks (prod_role rp)) []) with kp in Hjl.
          unfold role_gives in Hjl;
          assert (Hrg : count_of (kn_lead ks (prod_role rp)) f <= count_of (learn (FAcc (prod_role rp)) (own_epoch st (prod_role rp)) (learn (FFence (prod_role rp)) (kn_fence ks (prod_role rp)) (kn_lead ks (prod_role rp)))) f)
            by (eapply Nat.le_trans; [apply count_of_learn_ge|apply count_of_learn_ge]).
          pose proof (Hall_le f); split; lia. }
        assert (Hkp_acc : own_epoch st (prod_role rp) <= count_of kp (FAcc (prod_role rp))).
        { unfold kp; eapply Nat.le_trans; [|apply count_of_join_ge_l]; unfold role_gives; rewrite count_of_learn_same; lia. }
        assert (Hcb1 : forall f, cur_bound st ks f <= cur_bound st1 ks1 f).
        { apply cur_bound_mono; [intros r0; unfold own_epoch; destruct (Nat.eq_dec r0 (prod_role rp)) as [->|Hne]; [apply Hvc_ge|rewrite Hst1_ro by exact Hne; lia]
                                |intros r0; rewrite Hks1_eq; cbn; lia|intros m0; unfold phase_of; unfold st1; rewrite Bmb, B6; lia]. }
        assert (Hkb1 : ks_bounded st1 ks1).
        { destruct Hkb as (Ba & Bm & Br).
          assert (Hkp_b : kbound (cur_bound st1 ks1) kp).
          { unfold kp; apply kbound_join; [|apply kbound_nil]; unfold role_gives;
            apply kbound_learn; [apply kbound_learn; [eapply kbound_mono; [exact Hcb1|apply Ba]|cbn [cur_bound]; rewrite Hks1_eq; cbn; lia]
                                |cbn [cur_bound]; unfold own_epoch; apply Hvc_ge]. }
          split; [intros r0; rewrite Hks1_eq; cbn [set_kn kn_all kn_lead]; destruct (nat_in_list r0 [prod_role rp]); [split; exact Hkp_b|destruct (Ba r0); split; eapply kbound_mono; [exact Hcb1|assumption|exact Hcb1|assumption]]|].
          split; [intros m0; rewrite Hks1_eq; cbn [set_kn kn_now kn_done]; destruct (Bm m0); split; eapply kbound_mono; [exact Hcb1|assumption|exact Hcb1|assumption]|].
          intros x0; rewrite Hks1_eq; cbn [set_kn kn_rf]; eapply kbound_mono; [exact Hcb1|apply Br]. }
        set (p1 := pass_barrier p [prod_role rp]).
        assert (Hp1_r : p1 (prod_role rp) = flat_map (conv_step_acts rp) rest ++ tail)
          by (unfold p1, pass_barrier; cbn [nat_in_list existsb]; rewrite Nat.eqb_refl; cbn [orb]; rewrite Hprog; reflexivity).
        assert (Hp1_o : forall q, q <> prod_role rp -> p1 q = p q)
          by (intros q Hq; unfold p1, pass_barrier; cbn [nat_in_list existsb]; rewrite (proj2 (Nat.eqb_neq q (prod_role rp)) Hq); reflexivity).
        assert (Hrd_b : bridge_ready st p ab p1).
        { eapply ReadyBar; [discriminate|intros r [<-|[]]; exists (flat_map (conv_step_acts rp) rest ++ tail); exact Hprog]. }
        destruct (IH (dw ++ vis) [] [] wr st1 ks1 p1 tail Ecm Hs ltac:(unfold st1; rewrite Bnr; exact B1)
                    ltac:(unfold st1; rewrite Bns; exact B2) ltac:(unfold st1; rewrite Bth; exact B3)
                    ltac:(intros _; right; unfold st1; rewrite Bbr; exact B9)
                    ltac:(unfold st1; rewrite Q1, B4; exact Hpq) ltac:(unfold st1; rewrite Q3, B4; exact Hpr)
                    Hcok Hp1_r ltac:(unfold st1; rewrite Buf, B7; exact Huf)
                    ltac:(intros f; rewrite Hks1_eq; cbn [set_kn kn_all kn_lead nat_in_list existsb]; rewrite Nat.eqb_refl; cbn [orb]; lia)
                    Hkb1)
          as (tr2 & st2 & ks2 & p2 & Hk2 & P2r & P2o & F1 & F2 & F3 & F4 & F5 & F6 & [pref F7] & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27).
        * intros x0 Hx0; destruct (Hsl x0 Hx0) as (O & V & C & W & D & R).
          assert (Esx : es_slots st1 x0 = es_slots st x0) by (unfold st1; rewrite Bsl, B5; reflexivity).
          assert (Hst1_nr : es_n_roles st1 = n_roles rp) by (unfold st1; rewrite Bnr; exact B1).
          assert (Hka1 : kn_all ks1 (prod_role rp) = kp) by (rewrite Hks1_eq; cbn [set_kn kn_all nat_in_list existsb]; rewrite Nat.eqb_refl; reflexivity).
          rewrite Esx; split; [exact O|].
          split.
          { intros Hv _. apply in_app_or in Hv as [Hdw|Hvis0].
            - destruct (D Hdw) as (P0 & _ & [we [Ew Hwe]]); split; [rewrite P0; reflexivity|].
              split; [unfold slot_has_visible_writer; rewrite Ew; apply vc_happens_after_iff; eapply Nat.le_trans; [exact Hwe|apply Hvc_ge]|].
              unfold knows_writer, role_env; rewrite Esx, Ew, Hst1_nr, (proj2 (Nat.eqb_neq (prod_role rp) (n_roles rp)) ltac:(unfold prod_role, n_roles; lia)), Hka1;
              apply knows_iff; eapply Nat.le_trans; [exact Hwe|exact Hkp_acc].
            - destruct (in_dec Nat.eq_dec x0 dw) as [Hdw|Hndw].
              + destruct (D Hdw) as (P0 & _ & [we [Ew Hwe]]); split; [rewrite P0; reflexivity|].
                split; [unfold slot_has_visible_writer; rewrite Ew; apply vc_happens_after_iff; eapply Nat.le_trans; [exact Hwe|apply Hvc_ge]|].
                unfold knows_writer, role_env; rewrite Esx, Ew, Hst1_nr, (proj2 (Nat.eqb_neq (prod_role rp) (n_roles rp)) ltac:(unfold prod_role, n_roles; lia)), Hka1;
                apply knows_iff; eapply Nat.le_trans; [exact Hwe|exact Hkp_acc].
              + destruct (V Hvis0 Hndw) as (A1 & A2 & A3); split; [exact A1|].
                split; [unfold slot_has_visible_writer in *; destruct (sl_writer (es_slots st x0)) as [[wr0 we0]|]; [|discriminate];
                        apply vc_happens_after_iff in A2; apply vc_happens_after_iff; eapply Nat.le_trans; [exact A2|apply Hvc_ge]|].
                unfold knows_writer, role_env in A3 |- *; rewrite Esx, Hst1_nr, Hnr in *;
                destruct (sl_writer (es_slots st x0)) as [[wr0 we0]|]; [|reflexivity];
                destruct (wr0 =? n_roles rp);
                  [rewrite Hka1, Hks1_eq; cbn [set_kn kn_env]; destruct (find _ (kn_env ks)) as [[? [m0 n0]]|]; [|discriminate];
                   apply knows_iff in A3; apply knows_iff; eapply Nat.le_trans; [exact A3|apply (proj2 (Hkp_ge _))]
                  |rewrite Hka1; apply knows_iff in A3; apply knows_iff; eapply Nat.le_trans; [exact A3|apply (proj2 (Hkp_ge _))]]. }
          split.
          { intros _.
            destruct (in_dec Nat.eq_dec x0 dw) as [Hdw|Hndw].
            - destruct (D Hdw) as (_ & Rd0 & [we [Ew Hwe]]).
              split; [unfold slot_writer_happens_before; rewrite Ew; apply vc_happens_after_iff; eapply Nat.le_trans; [exact Hwe|apply Hvc_ge]|].
              split; [unfold knows_writer, role_env; rewrite Esx, Ew, Hst1_nr, (proj2 (Nat.eqb_neq (prod_role rp) (n_roles rp)) ltac:(unfold prod_role, n_roles; lia)), Hka1;
                      apply knows_iff; eapply Nat.le_trans; [exact Hwe|exact Hkp_acc]|].
              intros _; split; [unfold slot_readers_happen_before; rewrite Rd0; reflexivity|unfold knows_readers; rewrite Esx, Rd0; reflexivity].
            - destruct (C Hndw) as (A1 & A3 & A24).
              split; [unfold slot_writer_happens_before in *; destruct (sl_writer (es_slots st x0)) as [[wr0 we0]|]; [|reflexivity];
                      apply vc_happens_after_iff in A1; apply vc_happens_after_iff; eapply Nat.le_trans; [exact A1|apply Hvc_ge]|].
              split; [unfold knows_writer, role_env in A3 |- *; rewrite Esx, Hst1_nr, Hnr in *;
                      destruct (sl_writer (es_slots st x0)) as [[wr0 we0]|]; [|reflexivity];
                      destruct (wr0 =? n_roles rp);
                        [rewrite Hka1, Hks1_eq; cbn [set_kn kn_env]; destruct (find _ (kn_env ks)) as [[? [m0 n0]]|]; [|discriminate];
                         apply knows_iff in A3; apply knows_iff; eapply Nat.le_trans; [exact A3|apply (proj2 (Hkp_ge _))]
                        |rewrite Hka1; apply knows_iff in A3; apply knows_iff; eapply Nat.le_trans; [exact A3|apply (proj2 (Hkp_ge _))]]|].
              intros _; destruct (in_dec Nat.eq_dec x0 dr) as [Hdr|Hndr].
              + split.
                * unfold slot_readers_happen_before; apply forallb_forall; intros [rr0 re0] Hin;
                  destruct (R Hdr rr0 re0 Hin) as [[-> Hle]|[Hle _]]; apply vc_happens_after_iff; eapply Nat.le_trans; [exact Hle|apply Hvc_ge|exact Hle|apply Hvc_ge].
                * unfold knows_readers; rewrite Esx, Hka1; apply forallb_forall; intros [rr0 re0] Hin; cbn [fst snd];
                  destruct (R Hdr rr0 re0 Hin) as [[-> Hle]|[_ Hkn]]; apply knows_iff;
                  [eapply Nat.le_trans; [exact Hle|exact Hkp_acc]|apply knows_iff in Hkn; eapply Nat.le_trans; [exact Hkn|apply (proj2 (Hkp_ge _))]].
              + destruct (A24 Hndr) as [A2 A4]; split.
                * unfold slot_readers_happen_before in *; rewrite forallb_forall in A2 |- *; intros [rr0 re0] Hin;
                  specialize (A2 (rr0, re0) Hin); apply vc_happens_after_iff in A2; apply vc_happens_after_iff; eapply Nat.le_trans; [exact A2|apply Hvc_ge].
                * unfold knows_readers in A4 |- *; rewrite Esx, Hka1; rewrite forallb_forall in A4 |- *;
                  intros [rr0 re0] Hin; specialize (A4 (rr0, re0) Hin); cbn [fst snd] in A4 |- *;
                  apply knows_iff in A4; apply knows_iff; eapply Nat.le_trans; [exact A4|apply (proj2 (Hkp_ge _))]. }
          split; [intro Hw; destruct (W Hw) as (A1 & A2 & [we [Ew Hwe]]); split; [exact A1|split; [exact A2|exists we; split; [exact Ew|eapply Nat.le_trans; [exact Hwe|apply Hvc_ge]]]]|].
          split; [intros []|intros []].
        * exists ((ab, act_phase st ab) :: tr2), st2, ks2, p2.
          split; [econstructor; [exact Hrd_b|exact Hs1|reflexivity|exact Hk2]|].
          split; [exact P2r|split; [intros q Hq; rewrite P2o, Hp1_o by exact Hq; reflexivity|]].
          split; [exact F1|split; [exact F2|split; [exact F3|split; [rewrite F4; unfold st1; rewrite Bmb, B6; reflexivity|]]]].
          split; [intros b Hb; rewrite F5 by exact Hb; unfold st1; rewrite Bbr; apply B10; exact Hb|split; [exact F6|]].
          split; [exists (pref ++ [[prod_role rp]]); rewrite F7, Hst1_syn, <- app_assoc; reflexivity|].
          split; [exact F8|split; [intros q Hq; rewrite F9, Hst1_ro by exact Hq; reflexivity|split; [intros q0; eapply Nat.le_trans; [apply Hvc_ge|apply F10]|]]].
          split; [exact F11|split; [rewrite F12; unfold st1; rewrite Q2, B4; reflexivity|split; [exact F13|split; [rewrite F14; exact (proj1 Hst1_bq)|split; [rewrite F15; exact (proj2 Hst1_bq)|]]]]].
          split; [intros x0 Hni; rewrite F16 by exact Hni; unfold st1; rewrite Bsl, B5; reflexivity|split; [exact F17|]].
          split; [intros q Hq; destruct (F18 q Hq) as [Ka Kl]; rewrite Ka, Kl, Hks1_eq; cbn [set_kn kn_all kn_lead nat_in_list existsb]; rewrite (proj2 (Nat.eqb_neq q (prod_role rp)) Hq); split; reflexivity|].
          split; [intros f; destruct (F19 f) as (Ka & Kl & Kal); rewrite Hks1_eq in Ka, Kl; cbn [set_kn kn_all kn_lead nat_in_list existsb] in Ka, Kl; rewrite Nat.eqb_refl in Ka, Kl; cbn [orb] in Ka, Kl; destruct (Hkp_ge f); split; [lia|split; [lia|exact Kal]]|].
          rewrite Hks1_eq in F20, F21, F22, F23, F24, F25, F26;
          split; [exact F20|split; [exact F21|split; [exact F22|split; [exact F23|split; [exact F24|split; [exact F25|split; [exact F26|exact F27]]]]]]].
  Qed.

  (** Execute consumer [c]'s [pcc_rd] list (generic reads of stage [s] + AR-disjoint scalar ops) *)
  Lemma ksched_cons_rd_list : forall c s l st ks p tail,
    c < pcr_n_cons rp -> s < pcr_R rp ->
    es_n_roles st = n_roles rp -> es_n_slots st = pcr_n_slots rp -> es_role_threads st = pc_threads rp ->
    forallb (if pcr_read_mode rp then is_rd_r rp c s else is_scx_r (pcr_AR rp) c) l = true ->
    p c = l ++ tail ->
    rs_wgmma_pending_regs (es_roles st c) = [] ->
    Forall (fun grp => Forall (fun rg => In rg (pcr_AR rp)) (wg_regs grp)) (rs_wgmma_queue (es_roles st c)) ->
    (forall r0 x0, In (r0, x0) (es_unfenced st) -> r0 = c /\ In x0 (pcr_stage_slots rp s)) ->
    (forall x, In x (pcr_stage_slots rp s) ->
      owner_eq_wgmma rp st x (sl_owner (es_slots st x)) /\
      sl_proxy (es_slots st x) = VisBoth /\
      slot_has_visible_writer (rs_vc (es_roles st c)) (es_slots st x) = true /\
      knows_writer st ks (kn_all ks c) x = true /\
      (forall rr re, In (rr, re) (sl_readers (es_slots st x)) -> rr < pcr_n_cons rp /\ re <= own_epoch st rr)) ->
    exists tr st1 p1,
      ksched st ks p tr st1 ks p1 /\
      p1 c = tail /\ (forall q, q <> c -> p1 q = p q) /\
      es_n_roles st1 = n_roles rp /\ es_n_slots st1 = pcr_n_slots rp /\ es_role_threads st1 = pc_threads rp /\
      es_mbars st1 = es_mbars st /\ es_bars st1 = es_bars st /\
      (pcr_read_mode rp = false -> es_unfenced st1 = es_unfenced st) /\
      (forall r0 x0, In (r0, x0) (es_unfenced st1) -> r0 = c /\ In x0 (pcr_stage_slots rp s)) /\
      (forall q, q <> c -> es_roles st1 q = es_roles st q) /\
      (forall q, rs_vc (es_roles st c) q <= rs_vc (es_roles st1 c) q) /\
      (forall q, q <> c -> rs_vc (es_roles st1 c) q = rs_vc (es_roles st c) q) /\
      rs_wgmma_queue (es_roles st1 c) = rs_wgmma_queue (es_roles st c) /\
      rs_wgmma_pending_smem (es_roles st1 c) = rs_wgmma_pending_smem (es_roles st c) /\
      rs_wgmma_pending_regs (es_roles st1 c) = rs_wgmma_pending_regs (es_roles st c) /\
      (forall x, ~ In x (pcr_stage_slots rp s) -> es_slots st1 x = es_slots st x) /\
      (forall x, In x (pcr_stage_slots rp s) ->
        sl_writer (es_slots st1 x) = sl_writer (es_slots st x) /\
        sl_proxy (es_slots st1 x) = sl_proxy (es_slots st x) /\
        sl_owner (es_slots st1 x) = sl_owner (es_slots st x) /\
        (forall rr re, In (rr, re) (sl_readers (es_slots st1 x)) -> rr < pcr_n_cons rp /\ re <= own_epoch st1 rr) /\
        (forall rr re, rr <> c -> In (rr, re) (sl_readers (es_slots st1 x)) -> In (rr, re) (sl_readers (es_slots st x)))) /\
      es_syncs st1 = es_syncs st /\
      (forall q, rs_bulk_queue (es_roles st1 q) = rs_bulk_queue (es_roles st q) /\
                 rs_bulk_pending (es_roles st1 q) = rs_bulk_pending (es_roles st q)).
  Proof.
    intros c s l. induction l as [|a l IH]; intros st ks p tail Hc Hs Hnr Hns Hth Hrd Hpc Hpr Hq Huf Hsl.
    - exists [], st, p; split; [apply KSNil|split; [exact Hpc|split; [intros; reflexivity|]]].
      split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [reflexivity|split; [reflexivity|]]]]].
      split; [intros; reflexivity|split; [exact Huf|split; [intros; reflexivity|]]].
      split; [intros; lia|split; [intros; reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]].
      split; [intros; reflexivity|split; [intros x Hx; destruct (Hsl x Hx) as (_ & _ & _ & _ & Hr); split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [exact Hr|intros rr re _ Hin; exact Hin]]]]|split; [reflexivity|intros; split; reflexivity]]].
    - cbn [forallb app] in Hrd, Hpc; apply andb_prop in Hrd as [Ha Hl].
      assert (Hc_lt : c < n_roles rp) by (unfold n_roles; lia).
      assert (Hcase : is_scx_r (pcr_AR rp) c a = true \/ (pcr_read_mode rp = true /\ exists x, a = ActGenericRead c x /\ In x (pcr_stage_slots rp s))).
      { destruct (pcr_read_mode rp) eqn:Erm; [|left; exact Ha].
        unfold is_rd_r in Ha; destruct (is_scx_r (pcr_AR rp) c a) eqn:Esc; [left; reflexivity|].
        right; split; [reflexivity|destruct a; try discriminate; apply andb_prop in Ha as [Heq Hin];
          apply Nat.eqb_eq in Heq; subst; apply nat_in_list_true_iff in Hin; eexists; split; [reflexivity|exact Hin]]. }
      destruct Hcase as [Hscx | [Erm [x [-> Hxin]]]].
      + (* Scalar action *)
        assert (Hsc : is_sc_r c a = true) by (apply (is_scx_imp_sc rp c a); exact Hscx).
        destruct (sc_step_ok rp Hwf st c a Hnr Hth Hc_lt Hsc) as (_ & st1 & Hst1 & E1 & E2 & E3 & E4 & E5 & E6 & E6s & E7 & E8 & E9 & _).
        { intros rg Hrg; destruct (reg_in_flight (es_roles st c) rg) eqn:Er; [|reflexivity]; exfalso;
          pose proof (reg_in_flight_AR rp (es_roles st c) rg ltac:(rewrite Hpr; constructor) Hq Er) as Hin;
          destruct Hrg as [->| ->]; unfold is_scx_r in Hscx; apply andb_prop in Hscx as [_ Hn]; apply negb_true_iff in Hn; apply nat_in_list_true_iff in Hin; congruence. }
        assert (Hnm : needs_met st ks a = true) by (destruct a; try discriminate; reflexivity).
        assert (Htc : teach st st1 ks a = ks) by (destruct a; try discriminate; reflexivity).
        destruct (E8 c) as (Evc & Eq1 & Eq2 & Eq3 & _).
        destruct (IH st1 ks (set_prog p c (l ++ tail)) tail Hc Hs ltac:(congruence) ltac:(congruence) ltac:(congruence) Hl
                    ltac:(unfold set_prog; rewrite Nat.eqb_refl; reflexivity) ltac:(congruence) ltac:(rewrite Eq1; exact Hq)
                    ltac:(rewrite E7; exact Huf))
          as (tr2 & st2 & p2 & Hk2 & Hp2c & Hp2o & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F6s & Fbq).
        * intros x0 Hx0; destruct (Hsl x0 Hx0) as (A1 & A2 & A3 & A4 & A5).
          split; [rewrite E4; eapply owner_eq_wgmma_ext; [|exact A1]; intros q0 Hq0; destruct (E8 q0) as (_ & Q1 & Q2 & _); unfold wgq_of; rewrite Q1, Q2; reflexivity|].
          split; [rewrite E4; exact A2|split; [rewrite E4, Evc; exact A3|]].
          split; [unfold knows_writer, role_env; rewrite E1, E4; exact A4|].
          intros rr re Hin; rewrite E4 in Hin; destruct (A5 rr re Hin) as [H1 H2]; split; [exact H1|unfold own_epoch; destruct (E8 rr) as [Evr _]; rewrite Evr; exact H2].
        * exists ((a, act_phase st a) :: tr2), st2, p2.
          split; [econstructor; [eapply ReadyRole; [exact Hpc|apply act_role_sc; exact Hsc]|exact Hst1|exact Hnm|rewrite Htc; exact Hk2]|].
          split; [exact Hp2c|split; [intros q Hq0; rewrite Hp2o by exact Hq0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq q c) Hq0); reflexivity|]].
          split; [exact F1|split; [exact F2|split; [exact F3|split; [congruence|split; [congruence|]]]]].
          split; [intros Hm; rewrite F6, E7 by exact Hm; reflexivity|split; [exact F7|split; [intros q Hq0; rewrite F8, E9 by exact Hq0; reflexivity|]]].
          split; [intros q; rewrite <- Evc; apply F9|split; [intros q Hq0; rewrite F10, Evc by exact Hq0; reflexivity|]].
          split; [congruence|split; [congruence|split; [congruence|]]].
          split; [intros x0 Hni; rewrite F14, E4 by exact Hni; reflexivity|].
          split; [intros x0 Hx0; destruct (F15 x0 Hx0) as (B1 & B2 & B3 & B4 & B5); rewrite E4 in B1, B2, B3, B5; split; [exact B1|split; [exact B2|split; [exact B3|split; [exact B4|exact B5]]]]|].
          split; [congruence|intros q; destruct (Fbq q) as [A5 A6]; destruct (E8 q) as (_ & _ & _ & _ & B5 & B6); split; congruence].
      + (* ActGenericRead c x *)
        assert (Hx_lt : x < pcr_n_slots rp) by (apply (proj1 (Forall_forall _ _) (proj2 (proj2 (pcr_Hslots_ok rp Hwf s Hs)))); exact Hxin).
        assert (Hwf_g : act_wf st (ActGenericRead c x) = true)
          by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, slot_ok; rewrite Hnr, Hns, Hth, layout_ok_pc by exact Hwf;
              rewrite (proj2 (Nat.ltb_lt c (n_roles rp)) Hc_lt), (proj2 (Nat.ltb_lt x (pcr_n_slots rp)) Hx_lt); reflexivity).
        destruct (Hsl x Hxin) as (Hown & Hpx & Hvis & Hkw & Hrdx).
        set (vc1 := vc_inc c (rs_vc (es_roles st c))).
        set (sl1 := mk_slot_record (sl_writer (es_slots st x)) (epoch_pair_add c (vc1 c) (sl_readers (es_slots st x))) (sl_proxy (es_slots st x)) (sl_owner (es_slots st x))).
        set (st1 := upd_slot (upd_role (set_unfenced st (unfenced_add c x (es_unfenced st))) c (set_role_vc (es_roles st c) vc1)) x sl1).
        assert (Hs1 : epoch_step st (ActGenericRead c x) = Some st1).
        { rewrite epoch_step_unfold_wf by exact Hwf_g; cbn [epoch_step_core];
          rewrite Hpx, (owner_wgmma_allows_read rp st x _ Hown), Hvis; unfold st1, sl1; rewrite Hpx; reflexivity. }
        assert (Hvc_ge : forall q, rs_vc (es_roles st c) q <= rs_vc (es_roles st1 c) q).
        { intros q; unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc];
          unfold vc1; destruct (Nat.eq_dec q c) as [->|Hne]; [rewrite vc_inc_same; lia|rewrite vc_inc_other by exact Hne; lia]. }
        assert (Hown_ge : forall rr, own_epoch st rr <= own_epoch st1 rr).
        { intros rr; unfold own_epoch; destruct (Nat.eq_dec rr c) as [->|Hne]; [apply Hvc_ge|unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite (proj2 (Nat.eqb_neq rr c) Hne); lia]. }
        destruct (IH st1 ks (set_prog p c (l ++ tail)) tail Hc Hs Hnr Hns Hth Hl
                    ltac:(unfold set_prog; rewrite Nat.eqb_refl; reflexivity)
                    ltac:(unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; exact Hpr)
                    ltac:(unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; exact Hq))
          as (tr2 & st2 & p2 & Hk2 & Hp2c & Hp2o & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F6s & Fbq).
        * intros r0 x0 Hin; unfold st1 in Hin; cbn [es_unfenced upd_slot upd_role set_unfenced] in Hin;
          apply unfenced_add_in in Hin; destruct Hin as [[-> ->]|Hin]; [split; [reflexivity|exact Hxin]|apply Huf; exact Hin].
        * intros x0 Hx0; destruct (Hsl x0 Hx0) as (A1 & A2 & A3 & A4 & A5).
          assert (Esl0 : sl_writer (es_slots st1 x0) = sl_writer (es_slots st x0) /\
                         sl_proxy (es_slots st1 x0) = sl_proxy (es_slots st x0) /\
                         sl_owner (es_slots st1 x0) = sl_owner (es_slots st x0))
            by (unfold st1; cbn [es_slots upd_slot upd_role set_unfenced]; destruct (Nat.eqb_spec x0 x) as [->|]; [cbn; repeat split|repeat split]).
          destruct Esl0 as (W0 & P0 & O0).
          split; [rewrite O0; eapply owner_eq_wgmma_ext; [|exact A1]; intros q0 Hq0; unfold st1, wgq_of; cbn [es_roles upd_slot upd_role set_unfenced]; destruct (Nat.eqb_spec q0 c) as [->|]; reflexivity|].
          split; [rewrite P0; exact A2|].
          split. { unfold slot_has_visible_writer in *; rewrite W0; destruct (sl_writer (es_slots st x0)) as [[wr we]|]; [|discriminate];
                   apply vc_happens_after_iff in A3; apply vc_happens_after_iff; eapply Nat.le_trans; [exact A3|apply Hvc_ge]. }
          split; [unfold knows_writer, role_env; rewrite W0; exact A4|].
          intros rr re Hin; unfold st1 in Hin; cbn [es_slots upd_slot upd_role set_unfenced] in Hin;
          destruct (Nat.eqb_spec x0 x) as [->|Hne]; [|destruct (A5 rr re Hin) as [H1 H2]; split; [exact H1|eapply Nat.le_trans; [exact H2|apply Hown_ge]]].
          cbn [sl_readers sl1] in Hin; apply epoch_pair_add_in in Hin; destruct Hin as [[-> ->]|Hin].
          -- split; [exact Hc|unfold own_epoch, st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; lia].
          -- destruct (A5 rr re Hin) as [H1 H2]; split; [exact H1|eapply Nat.le_trans; [exact H2|apply Hown_ge]].
        * exists ((ActGenericRead c x, act_phase st (ActGenericRead c x)) :: tr2), st2, p2.
          split; [econstructor; [eapply ReadyRole; [exact Hpc|reflexivity]|exact Hs1|cbn [needs_met]; exact Hkw|cbn [teach]; exact Hk2]|].
          split; [exact Hp2c|split; [intros q Hq0; rewrite Hp2o by exact Hq0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq q c) Hq0); reflexivity|]].
          split; [exact F1|split; [exact F2|split; [exact F3|split; [exact F4|split; [exact F5|]]]]].
          split; [intros Hm; congruence|split; [exact F7|]].
          split; [intros q Hq0; rewrite F8 by exact Hq0; unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite (proj2 (Nat.eqb_neq q c) Hq0); reflexivity|].
          split; [intros q; eapply Nat.le_trans; [apply Hvc_ge|apply F9]|].
          split; [intros q Hq0; rewrite F10 by exact Hq0; unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; unfold vc1; apply vc_inc_other; exact Hq0|].
          split; [rewrite F11; unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; reflexivity|].
          split; [rewrite F12; unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; reflexivity|].
          split; [rewrite F13; unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; reflexivity|].
          split; [intros x0 Hni; rewrite F14 by exact Hni; unfold st1; cbn [es_slots upd_slot upd_role set_unfenced]; rewrite (proj2 (Nat.eqb_neq x0 x) ltac:(intro; subst; contradiction)); reflexivity|].
          split.
          -- intros x0 Hx0; destruct (F15 x0 Hx0) as (B1 & B2 & B3 & B4 & B5).
             assert (Esl0 : sl_writer (es_slots st1 x0) = sl_writer (es_slots st x0) /\
                            sl_proxy (es_slots st1 x0) = sl_proxy (es_slots st x0) /\
                            sl_owner (es_slots st1 x0) = sl_owner (es_slots st x0))
               by (unfold st1; cbn [es_slots upd_slot upd_role set_unfenced]; destruct (Nat.eqb_spec x0 x) as [->|]; [cbn; repeat split|repeat split]).
             destruct Esl0 as (W0 & P0 & O0); split; [congruence|split; [congruence|split; [congruence|split; [exact B4|]]]].
             intros rr re Hrr Hin; specialize (B5 rr re Hrr Hin); unfold st1 in B5; cbn [es_slots upd_slot upd_role set_unfenced] in B5;
             destruct (Nat.eqb_spec x0 x) as [->|]; [cbn [sl_readers sl1] in B5; apply epoch_pair_add_in in B5; destruct B5 as [[? _]|H2]; [lia|exact H2]|exact B5].
          -- split; [exact F6s|intros q; destruct (Fbq q) as [A5 A6]; rewrite A5, A6; unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; destruct (Nat.eqb_spec q c) as [->|]; split; reflexivity].
  Qed.

  (** Execute consumer [c]'s [pcc_iss] list (WGMMA issues on stage [s] + AR-disjoint scalar ops) *)
  Lemma ksched_cons_iss_list : forall c s l st ks p tail,
    c < pcr_n_cons rp -> s < pcr_R rp ->
    es_n_roles st = n_roles rp -> es_n_slots st = pcr_n_slots rp -> es_role_threads st = pc_threads rp ->
    forallb (is_iss_r rp c s) l = true ->
    p c = l ++ tail ->
    Forall (fun x => In x (pcr_stage_slots rp s)) (rs_wgmma_pending_smem (es_roles st c)) ->
    Forall (fun rg => In rg (pcr_AR rp)) (rs_wgmma_pending_regs (es_roles st c)) ->
    Forall (fun grp => Forall (fun rg => In rg (pcr_AR rp)) (wg_regs grp)) (rs_wgmma_queue (es_roles st c)) ->
    Forall (fun rg => ~ In rg (pcr_AR rp)) (rs_wgmma_touched_regs (es_roles st c)) ->
    (forall x, In x (pcr_stage_slots rp s) ->
      owner_eq_wgmma rp st x (sl_owner (es_slots st x)) /\
      sl_proxy (es_slots st x) = VisBoth /\
      slot_has_visible_writer (rs_vc (es_roles st c)) (es_slots st x) = true /\
      knows_writer st ks (kn_all ks c) x = true /\
      knows_fence st ks (kn_all ks c) x = true) ->
    exists tr st1 p1,
      ksched st ks p tr st1 ks p1 /\
      p1 c = tail /\ (forall q, q <> c -> p1 q = p q) /\
      es_n_roles st1 = n_roles rp /\ es_n_slots st1 = pcr_n_slots rp /\ es_role_threads st1 = pc_threads rp /\
      es_mbars st1 = es_mbars st /\ es_bars st1 = es_bars st /\ es_unfenced st1 = es_unfenced st /\
      (forall q, q <> c -> es_roles st1 q = es_roles st q) /\
      rs_vc (es_roles st1 c) = rs_vc (es_roles st c) /\
      rs_wgmma_queue (es_roles st1 c) = rs_wgmma_queue (es_roles st c) /\
      Forall (fun x => In x (pcr_stage_slots rp s)) (rs_wgmma_pending_smem (es_roles st1 c)) /\
      Forall (fun rg => In rg (pcr_AR rp)) (rs_wgmma_pending_regs (es_roles st1 c)) /\
      (forall x, ~ In x (pcr_stage_slots rp s) -> es_slots st1 x = es_slots st x) /\
      (forall x, In x (pcr_stage_slots rp s) ->
        owner_eq_wgmma rp st1 x (sl_owner (es_slots st1 x)) /\
        sl_writer (es_slots st1 x) = sl_writer (es_slots st x) /\
        sl_readers (es_slots st1 x) = sl_readers (es_slots st x) /\
        sl_proxy (es_slots st1 x) = sl_proxy (es_slots st x)) /\
      es_syncs st1 = es_syncs st /\
      (forall q, rs_bulk_queue (es_roles st1 q) = rs_bulk_queue (es_roles st q) /\
                 rs_bulk_pending (es_roles st1 q) = rs_bulk_pending (es_roles st q)).
  Proof.
    intros c s l. induction l as [|a l IH]; intros st ks p tail Hc Hs Hnr Hns Hth Hiss Hpc Hps Hpr Hq Htr Hsl.
    - exists [], st, p; split; [apply KSNil|split; [exact Hpc|split; [intros; reflexivity|]]].
      split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]]].
      split; [intros; reflexivity|split; [reflexivity|split; [reflexivity|split; [exact Hps|split; [exact Hpr|]]]]].
      split; [intros; reflexivity|split; [intros x Hx; destruct (Hsl x Hx) as [Hown _]; split; [exact Hown|repeat split]|split; [reflexivity|intros; split; reflexivity]]].
    - cbn [forallb app] in Hiss, Hpc; apply andb_prop in Hiss as [Ha Hl].
      assert (Hc_lt : c < n_roles rp) by (unfold n_roles; lia).
      unfold is_iss_r in Ha; destruct (is_scx_r (pcr_AR rp) c a) eqn:Esc.
      + (* AR-disjoint scalar action *)
        assert (Hsc : is_sc_r c a = true) by (apply (is_scx_imp_sc rp c a); exact Esc).
        destruct (sc_step_ok rp Hwf st c a Hnr Hth Hc_lt Hsc) as (_ & st1 & Hst1 & E1 & E2 & E3 & E4 & E5 & E6 & E6s & E7 & E8 & E9 & E10).
        { intros rg Hrg.
          assert (Hnin : ~ In rg (pcr_AR rp))
            by (destruct Hrg as [->| ->]; unfold is_scx_r in Esc; apply andb_prop in Esc as [_ Hn]; apply negb_true_iff in Hn; intro Hin; apply nat_in_list_true_iff in Hin; congruence).
          unfold reg_in_flight; apply orb_false_iff; split.
          - destruct (nat_in_list rg (rs_wgmma_pending_regs (es_roles st c))) eqn:En; [exfalso; apply Hnin; apply nat_in_list_true_iff in En; apply (proj1 (Forall_forall _ _) Hpr); exact En|reflexivity].
          - unfold reg_in_wgmma_queue; destruct (existsb _ _) eqn:Ee; [exfalso; apply existsb_exists in Ee as [grp [Hgi Hri]]; apply nat_in_list_true_iff in Hri;
              apply Hnin; apply (proj1 (Forall_forall _ _) (proj1 (Forall_forall _ _) Hq grp Hgi)); exact Hri|reflexivity]. }
        assert (Hnm : needs_met st ks a = true) by (destruct a; try discriminate; reflexivity).
        assert (Htc : teach st st1 ks a = ks) by (destruct a; try discriminate; reflexivity).
        destruct (E8 c) as (Evc & Eq1 & Eq2 & Eq3 & _).
        destruct (IH st1 ks (set_prog p c (l ++ tail)) tail Hc Hs ltac:(congruence) ltac:(congruence) ltac:(congruence) Hl
                    ltac:(unfold set_prog; rewrite Nat.eqb_refl; reflexivity)
                    ltac:(rewrite Eq2; exact Hps) ltac:(rewrite Eq3; exact Hpr) ltac:(rewrite Eq1; exact Hq))
          as (tr2 & st2 & p2 & Hk2 & Hp2c & Hp2o & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F6s & Fbq).
        * apply Forall_forall; intros rg Hin; destruct (E10 rg Hin) as [H0| ->]; [apply (proj1 (Forall_forall _ _) Htr); exact H0|].
          unfold is_scx_r in Esc; apply andb_prop in Esc as [_ Hn]; apply negb_true_iff in Hn; intro H2; apply nat_in_list_true_iff in H2; congruence.
        * intros x0 Hx0; destruct (Hsl x0 Hx0) as (A1 & A2 & A3 & A4 & A5).
          split; [rewrite E4; eapply owner_eq_wgmma_ext; [|exact A1]; intros q0 Hq0; destruct (E8 q0) as (_ & Q1 & Q2 & _); unfold wgq_of; rewrite Q1, Q2; reflexivity|].
          split; [rewrite E4; exact A2|split; [rewrite E4, Evc; exact A3|]].
          split; [unfold knows_writer, role_env; rewrite E1, E4; exact A4|unfold knows_fence, role_env; rewrite E1, E4; exact A5].
        * exists ((a, act_phase st a) :: tr2), st2, p2.
          split; [econstructor; [eapply ReadyRole; [exact Hpc|apply act_role_sc; exact Hsc]|exact Hst1|exact Hnm|rewrite Htc; exact Hk2]|].
          split; [exact Hp2c|split; [intros q Hq0; rewrite Hp2o by exact Hq0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq q c) Hq0); reflexivity|]].
          split; [exact F1|split; [exact F2|split; [exact F3|split; [congruence|split; [congruence|split; [congruence|]]]]]].
          split; [intros q Hq0; rewrite F7, E9 by exact Hq0; reflexivity|split; [congruence|split; [congruence|split; [exact F10|split; [exact F11|]]]]].
          split; [intros x0 Hni; rewrite F12, E4 by exact Hni; reflexivity|].
          split; [intros x0 Hx0; destruct (F13 x0 Hx0) as (B1 & B2 & B3 & B4); rewrite E4 in B2, B3, B4; split; [exact B1|split; [exact B2|split; [exact B3|exact B4]]]|].
          split; [congruence|intros q; destruct (Fbq q) as [A5 A6]; destruct (E8 q) as (_ & _ & _ & _ & B5 & B6); split; congruence].
      + (* ActWgmmaIssue c ss rgs *)
        destruct a; try discriminate.
        apply andb_prop in Ha as [Ha1 Hrgf]; apply andb_prop in Ha1 as [Ha2 Hssf]; apply andb_prop in Ha2 as [Ha3 _]; apply andb_prop in Ha3 as [Heqc _]; apply Nat.eqb_eq in Heqc; subst.
        assert (Hss_in : forall x, In x smem -> In x (pcr_stage_slots rp s))
          by (intros x Hx; apply nat_in_list_true_iff; exact (proj1 (forallb_forall _ _) Hssf x Hx)).
        assert (Hrg_in : forall rg, In rg regs -> In rg (pcr_AR rp))
          by (intros rg Hrg; apply nat_in_list_true_iff; exact (proj1 (forallb_forall _ _) Hrgf rg Hrg)).
        assert (Hwf_i : act_wf st (ActWgmmaIssue c smem regs) = true).
        { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, slot_ok; rewrite Hnr, Hns, Hth, layout_ok_pc by exact Hwf;
          rewrite (proj2 (Nat.ltb_lt c (n_roles rp)) Hc_lt), (role_wg_ok_cons rp st c Hnr Hth Hc); cbn [andb];
          apply forallb_forall; intros x Hx; apply Nat.ltb_lt; apply (proj1 (Forall_forall _ _) (proj2 (proj2 (pcr_Hslots_ok rp Hwf s Hs)))); apply Hss_in; exact Hx. }
        assert (Hsm_ok : forallb (fun x => proxy_async_ok (sl_proxy (es_slots st x)) && slot_owner_allows_wgmma (sl_owner (es_slots st x)) && slot_has_visible_writer (rs_vc (es_roles st c)) (es_slots st x)) smem = true).
        { apply forallb_forall; intros x Hx; destruct (Hsl x (Hss_in x Hx)) as (A1 & A2 & A3 & _);
          rewrite A2, (owner_wgmma_allows rp st x _ A1), A3; reflexivity. }
        assert (Hrg_ok : forallb (fun rg => negb (nat_in_list rg (rs_wgmma_touched_regs (es_roles st c)))) regs = true).
        { apply forallb_forall; intros rg Hrg; apply negb_true_iff; destruct (nat_in_list rg (rs_wgmma_touched_regs (es_roles st c))) eqn:En; [|reflexivity];
          apply nat_in_list_true_iff in En; exfalso; apply (proj1 (Forall_forall _ _) Htr rg En); apply Hrg_in; exact Hrg. }
        set (rs := es_roles st c).
        set (rs' := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs)
                      (smem ++ rs_wgmma_pending_smem rs) (regs ++ rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs)
                      (rs_bulk_queue rs) (rs_bulk_pending rs)).
        set (st_pre := upd_role st c rs').
        set (fadd := fun (acc : epoch_state) (s0 : slot_id) =>
                       let sl := es_slots acc s0 in
                       upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl)))).
        set (st1 := fold_left fadd smem st_pre).
        assert (Hs1 : epoch_step st (ActWgmmaIssue c smem regs) = Some st1)
          by (rewrite epoch_step_unfold_wf by exact Hwf_i; cbn [epoch_step_core]; rewrite Hsm_ok, Hrg_ok; reflexivity).
        assert (Hnm : needs_met st ks (ActWgmmaIssue c smem regs) = true)
          by (cbn [needs_met]; apply forallb_forall; intros x Hx; destruct (Hsl x (Hss_in x Hx)) as (_ & _ & _ & A4 & A5); rewrite A4, A5; reflexivity).
        assert (Hmeta : es_n_roles st1 = es_n_roles st_pre /\ es_n_slots st1 = es_n_slots st_pre /\
                        es_role_threads st1 = es_role_threads st_pre /\ es_roles st1 = es_roles st_pre /\
                        es_mbars st1 = es_mbars st_pre /\ es_bars st1 = es_bars st_pre /\
                        es_unfenced st1 = es_unfenced st_pre /\ es_syncs st1 = es_syncs st_pre /\
                        (forall x, ~ In x smem -> es_slots st1 x = es_slots st_pre x)).
        { unfold st1; generalize smem st_pre; intros l0; induction l0 as [|y ys IHy]; intros stx; [repeat split|].
          cbn [fold_left]; destruct (IHy (fadd stx y)) as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M7s & M8).
          split; [exact M1|split; [exact M2|split; [exact M3|split; [exact M4|split; [exact M5|split; [exact M6|split; [exact M7|split; [exact M7s|]]]]]]]].
          intros x Hni; cbn [In] in Hni; rewrite M8 by tauto; unfold fadd; cbn [es_slots upd_slot];
          rewrite (proj2 (Nat.eqb_neq x y) ltac:(intro; apply Hni; left; congruence)); reflexivity. }
        destruct Hmeta as (Hfa1 & Hfa2 & Hfa3 & Hfa4 & Hfa5 & Hfa6 & Hfa7 & Hfa7s & Hfa9).
        set (rs_n := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs)
                       (smem ++ rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs)
                       (rs_bulk_queue rs) (rs_bulk_pending rs)).
        set (st1' := fold_left fadd smem (upd_role st c rs_n)).
        assert (Hsl_eq : es_slots st1 = es_slots st1').
        { unfold st1, st1'; assert (Gen : forall l0 a b, es_slots a = es_slots b -> es_slots (fold_left fadd l0 a) = es_slots (fold_left fadd l0 b)).
          { intros l0; induction l0 as [|y ys IHy]; intros a b Hab; [exact Hab|cbn [fold_left]; apply IHy; unfold fadd; cbn [es_slots upd_slot]; rewrite Hab; reflexivity]. }
          apply Gen; reflexivity. }
        assert (Hroles1' : es_roles st1' = es_roles (upd_role st c rs_n)).
        { unfold st1'; generalize smem (upd_role st c rs_n); intros l0; induction l0 as [|y ys IHy]; intros stx; [reflexivity|cbn [fold_left]; rewrite IHy; reflexivity]. }
        destruct (fold_wgmma_add rp smem c st Hc ltac:(intros s0 Hs0; apply Hsl; apply Hss_in; exact Hs0) ltac:(auto) rs_n st1' eq_refl eq_refl)
          as (Hown1' & Hpres1').
        assert (Hown1 : forall x, In x (pcr_stage_slots rp s) -> owner_eq_wgmma rp st1 x (sl_owner (es_slots st1 x))).
        { intros x Hx; rewrite Hsl_eq; eapply owner_eq_wgmma_ext; [|apply Hown1'; apply Hsl; exact Hx].
          intros q Hq0; unfold wgq_of; rewrite Hfa4, Hroles1'; unfold st_pre; cbn [es_roles upd_role];
          destruct (Nat.eqb_spec q c) as [->|]; reflexivity. }
        destruct (IH st1 ks (set_prog p c (l ++ tail)) tail Hc Hs ltac:(rewrite Hfa1; exact Hnr)
                    ltac:(rewrite Hfa2; exact Hns) ltac:(rewrite Hfa3; exact Hth) Hl
                    ltac:(unfold set_prog; rewrite Nat.eqb_refl; reflexivity)
                    ltac:(rewrite Hfa4; unfold st_pre; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_pending_smem rs']; apply Forall_app; split; [apply Forall_forall; exact Hss_in|exact Hps])
                    ltac:(rewrite Hfa4; unfold st_pre; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_pending_regs rs']; apply Forall_app; split; [apply Forall_forall; exact Hrg_in|exact Hpr])
                    ltac:(rewrite Hfa4; unfold st_pre; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; exact Hq)
                    ltac:(rewrite Hfa4; unfold st_pre; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; exact Htr))
          as (tr2 & st2 & p2 & Hk2 & Hp2c & Hp2o & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F6s & Fbq).
        * intros x0 Hx0; destruct (Hsl x0 Hx0) as (_ & A2 & A3 & A4 & A5).
          destruct (Hpres1' x0) as (W & R & P0); rewrite <- Hsl_eq in W, R, P0.
          split; [apply Hown1; exact Hx0|split; [rewrite P0; exact A2|]].
          split; [unfold slot_has_visible_writer in *; rewrite W, Hfa4; unfold st_pre; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; exact A3|].
          split; [unfold knows_writer, role_env in *; rewrite Hfa1, W; exact A4
                 |unfold knows_fence, role_env in *; rewrite Hfa1, W; exact A5].
        * exists ((ActWgmmaIssue c smem regs, act_phase st (ActWgmmaIssue c smem regs)) :: tr2), st2, p2.
          split; [econstructor; [eapply ReadyRole; [exact Hpc|reflexivity]|exact Hs1|exact Hnm|cbn [teach]; exact Hk2]|].
          split; [exact Hp2c|split; [intros q Hq0; rewrite Hp2o by exact Hq0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq q c) Hq0); reflexivity|]].
          split; [exact F1|split; [exact F2|split; [exact F3|]]].
          split; [rewrite F4, Hfa5; reflexivity|split; [rewrite F5, Hfa6; reflexivity|split; [rewrite F6, Hfa7; reflexivity|]]].
          split; [intros q Hq0; rewrite F7 by exact Hq0; rewrite Hfa4; unfold st_pre; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq q c) Hq0); reflexivity|].
          split; [rewrite F8, Hfa4; unfold st_pre; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity|].
          split; [rewrite F9, Hfa4; unfold st_pre; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity|].
          split; [exact F10|split; [exact F11|]].
          split; [intros x0 Hni; rewrite F12 by exact Hni; rewrite Hfa9; [reflexivity|intro Hin; apply Hni; apply Hss_in; exact Hin]|].
          split; [intros x0 Hx0; destruct (F13 x0 Hx0) as (B1 & B2 & B3 & B4); destruct (Hpres1' x0) as (W & R & P0); rewrite <- Hsl_eq in W, R, P0;
                  split; [exact B1|split; [rewrite B2; exact W|split; [rewrite B3; exact R|rewrite B4; exact P0]]]|].
          split; [rewrite F6s, Hfa7s; reflexivity|intros q; destruct (Fbq q) as [A5 A6]; rewrite A5, A6, Hfa4; unfold st_pre; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q c) as [->|]; split; reflexivity].
  Qed.

  (** ** Intermediate invariant after producer + first [k] consumers finish chunk [g] *)

  Definition cons_loop_inv (g k : nat) (st : epoch_state) (ks : kstate) (p : role_progs) : Prop :=
    let s := g mod pcr_R rp in
    let q := g / pcr_R rp in
    let has_p := has_prev_of (pcp_drain P) g in
    let prev := (g - 1) mod pcr_R rp in
    let dr := pcp_drain P g in
    g < pcp_total P /\ k <= pcr_n_cons rp /\
    es_n_roles st = n_roles rp /\ es_n_slots st = pcr_n_slots rp /\ es_role_threads st = pc_threads rp /\
    (es_bars st 0 = Some (all_roles rp, total_threads rp) /\
     prod_bar_ok rp st /\
     rs_bulk_queue (es_roles st (prod_role rp)) = [] /\
     rs_bulk_pending (es_roles st (prod_role rp)) = [] /\
     (forall c, c < k -> cons_priv_know (S g) st ks c) /\
     (forall c, k <= c -> c < pcr_n_cons rp -> cons_priv_know g st ks c)) /\
    es_unfenced st = [] /\
    (forall x, sl_proxy (es_slots st x) <> VisGeneric) /\
    ks_bounded st ks /\
    (forall r f, count_of (kn_all ks r) f <= count_of (kn_lead ks r) f) /\
    (forall x f0 n0, In (f0, n0) (kn_rf ks x) ->
      exists r0, f0 = FFence r0 /\
        (r0 < pcr_n_cons rp \/ (pcr_conv_mode rp = true /\ r0 = prod_role rp)) /\
        n0 <= kn_fence ks r0) /\
    (* Programs *)
    (forall r, n_roles rp <= r -> p r = []) /\
    p (prod_role rp) = prod_chunks_from rp P (S g) ++ role_tail_full rp P (prod_role rp) /\
    (forall c, c < k -> p c = cons_chunks_from rp P c (S g) ++ role_tail_full rp P c) /\
    (forall c, k <= c -> c < pcr_n_cons rp -> p c = cons_chunks_from rp P c g ++ role_tail_full rp P c) /\
    (* WGMMA queues *)
    (rs_wgmma_queue (es_roles st (prod_role rp)) = [] /\
     rs_wgmma_pending_smem (es_roles st (prod_role rp)) = [] /\
     rs_wgmma_pending_regs (es_roles st (prod_role rp)) = []) /\
    (forall c, c < k ->
      rs_wgmma_pending_smem (es_roles st c) = [] /\ rs_wgmma_pending_regs (es_roles st c) = [] /\
      (if negb dr then exists grp, rs_wgmma_queue (es_roles st c) = [grp] /\
          Forall (fun x => In x (pcr_stage_slots rp s)) (wg_smem_slots grp) /\
          Forall (fun rg => In rg (pcr_AR rp)) (wg_regs grp)
       else rs_wgmma_queue (es_roles st c) = [])) /\
    (forall c, k <= c -> c < pcr_n_cons rp ->
      rs_wgmma_pending_smem (es_roles st c) = [] /\ rs_wgmma_pending_regs (es_roles st c) = [] /\
      (if has_p then exists grp, rs_wgmma_queue (es_roles st c) = [grp] /\
          Forall (fun x => In x (pcr_stage_slots rp prev)) (wg_smem_slots grp) /\
          Forall (fun rg => In rg (pcr_AR rp)) (wg_regs grp)
       else rs_wgmma_queue (es_roles st c) = [])) /\
    (* Mbar init knowledge & unknown mbars *)
    (forall s0, s0 < pcr_R rp ->
      exists e_ir, kn_init ks (m_full s0) = Some (pcr_init_role rp, e_ir, 1) /\
                   kn_init ks (m_empty rp s0) = Some (pcr_init_role rp, e_ir, 1) /\
                   (pcr_conv_mode rp = true -> kn_init ks (m_raw rp s0) = Some (pcr_init_role rp, e_ir, 1))) /\
    (forall r, r < n_roles rp -> mbar_init_known ks (kn_all ks r) /\ mbar_init_known ks (kn_lead ks r)) /\
    (forall m, mbar_not_in_prefix rp (pcr_R rp) m -> es_mbars st m = None) /\
    (* Stage [s] full-mbar done knowledge for remaining consumers *)
    count_of (kn_done ks (m_full s)) (FPhase (m_full s)) = S q /\
    count_of (kn_done ks (m_full s)) (FPhase (m_empty rp s)) >= q /\
    (* Per-stage state *)
    forall s0, s0 < pcr_R rp ->
      let fp' := full_ph_at (S g) s0 in
      let ep0 := empty_ph_at g s0 in
      let ep' := empty_ph_at (S g) s0 in
      let partial := adv_empty g s0 && (k <? pcr_n_cons rp) in
      exists mbf mbe,
        es_mbars st (m_full s0) = Some mbf /\ es_mbars st (m_empty rp s0) = Some mbe /\
        mb_init_arrivals mbf = m_full_arrivals rp /\ mb_init_role mbf = pcr_init_role rp /\ mb_fenced_init mbf = true /\
        mb_init_arrivals mbe = 128 * pcr_n_cons rp /\ mb_init_role mbe = pcr_init_role rp /\ mb_fenced_init mbe = true /\
        (forall r, r < n_roles rp ->
          mb_init_vc mbf (pcr_init_role rp) <= rs_vc (es_roles st r) (pcr_init_role rp) /\
          mb_init_vc mbe (pcr_init_role rp) <= rs_vc (es_roles st r) (pcr_init_role rp)) /\
        mb_phase mbf = fp' /\ mb_arrived mbf = 0 /\ mb_pending_tx mbf = 0 /\ mb_issued_tmas mbf = 0 /\ mb_completed_tmas mbf = 0 /\ mb_phase_slots mbf = [] /\
        (forall ph, ph < fp' -> exists cvc, mb_completed_vcs mbf ph = Some cvc) /\
        (forall ph cvc, mb_completed_vcs mbf ph = Some cvc -> cvc (env_role rp) <= rs_vc (es_roles st (env_role rp)) (env_role rp)) /\
        (* Producer knowledge *)
        (count_of (kn_lead ks (prod_role rp)) (FPhase (m_empty rp s0)) >= fp' - 1 /\ stage_mraw_know st ks s0 fp') /\
        (* Consumer knowledge & VC of m_full s0 *)
        (forall c, c < pcr_n_cons rp ->
          let cfp := if (c <? k) || negb (s0 =? s) then fp' else q in
          count_of (kn_all ks c) (FPhase (m_full s0)) = cfp /\
          count_of (kn_all ks c) (FPhase (m_empty rp s0)) >= cfp - 1 /\
          (forall ph cvc, ph < cfp -> mb_completed_vcs mbf ph = Some cvc -> forall q0, cvc q0 <= rs_vc (es_roles st c) q0)) /\
        (* m_empty rp s0: partial vs quiescent *)
        mb_pending_tx mbe = 0 /\ mb_issued_tmas mbe = 0 /\ mb_completed_tmas mbe = 0 /\ mb_phase_slots mbe = [] /\
        (if partial then
           mb_phase mbe = ep0 /\ mb_arrived mbe = 128 * k /\
           (forall ph, ph < ep0 -> exists cvc, mb_completed_vcs mbe ph = Some cvc) /\
           (ep0 > 0 -> count_of (kn_done ks (m_empty rp s0)) (FPhase (m_empty rp s0)) = ep0 /\
                       count_of (kn_done ks (m_empty rp s0)) (FPhase (m_full s0)) >= ep0) /\
           (forall ph cvc, ph < ep0 -> mb_completed_vcs mbf ph = Some cvc ->
             exists cvce, mb_completed_vcs mbe ph = Some cvce /\ forall q0, cvc q0 <= cvce q0) /\
           (k > 0 -> count_of (kn_now ks (m_empty rp s0)) (FPhase (m_full s0)) >= fp' /\
                     (forall cvc, mb_completed_vcs mbf ep0 = Some cvc -> forall q0, cvc q0 <= mb_phase_vc mbe q0))
         else
           mb_phase mbe = ep' /\ mb_arrived mbe = 0 /\
           (forall ph, ph < ep' -> exists cvc, mb_completed_vcs mbe ph = Some cvc) /\
           (ep' > 0 -> count_of (kn_done ks (m_empty rp s0)) (FPhase (m_empty rp s0)) = ep' /\
                       count_of (kn_done ks (m_empty rp s0)) (FPhase (m_full s0)) >= ep') /\
           (forall ph cvc, ph < ep' -> mb_completed_vcs mbf ph = Some cvc ->
             exists cvce, mb_completed_vcs mbe ph = Some cvce /\ forall q0, cvc q0 <= cvce q0)) /\
        (* Slots of stage s0 *)
        (forall x, In x (pcr_stage_slots rp s0) ->
          owner_eq_wgmma rp st x (sl_owner (es_slots st x)) /\
          (forall rr re, In (rr, re) (sl_readers (es_slots st x)) -> rr < pcr_n_cons rp /\ re <= own_epoch st rr) /\
          (fp' = 0 -> sl_writer (es_slots st x) = None /\ sl_proxy (es_slots st x) = VisNone /\
                      sl_readers (es_slots st x) = [] /\ kn_rf ks x = []) /\
          (forall ph0, fp' = S ph0 -> stage_written_know st ks s0 ph0 mbf x) /\
          (if partial then
             (forall rr re, In (rr, re) (sl_readers (es_slots st x)) ->
               rr < k -> knows (kn_now ks (m_empty rp s0)) (FAcc rr) re = true /\ re <= mb_phase_vc mbe rr) /\
             (forall f0 n0, In (f0, n0) (kn_rf ks x) ->
               exists r0, f0 = FFence r0 /\
                 ((r0 < pcr_n_cons rp /\ (r0 < k -> knows (kn_now ks (m_empty rp s0)) (FFence r0) n0 = true)) \/
                  (pcr_conv_mode rp = true /\ r0 = prod_role rp /\ (k > 0 -> knows (kn_now ks (m_empty rp s0)) (FFence (prod_role rp)) n0 = true)))) /\
             (pcr_conv_mode rp = true -> k > 0 -> forall ph0, fp' = S ph0 ->
               match sl_writer (es_slots st x), kn_px ks x with
               | Some (wr, we), Some (pr, pf) =>
                   wr = prod_role rp /\ pr = prod_role rp /\
                   knows (kn_now ks (m_empty rp s0)) (FAcc (prod_role rp)) we = true /\
                   knows (kn_now ks (m_empty rp s0)) (FFence (prod_role rp)) pf = true
               | _, _ => False
               end)
           else
             ep' = fp' ->
               (forall rr re, In (rr, re) (sl_readers (es_slots st x)) ->
                 rr < pcr_n_cons rp /\ ep' > 0 /\
                 knows (kn_done ks (m_empty rp s0)) (FAcc rr) re = true /\
                 exists cvce, mb_completed_vcs mbe (ep' - 1) = Some cvce /\ re <= cvce rr) /\
               (forall f0 n0, In (f0, n0) (kn_rf ks x) ->
                 ep' > 0 /\ knows (kn_done ks (m_empty rp s0)) f0 n0 = true) /\
               (pcr_conv_mode rp = true -> forall ph0, fp' = S ph0 ->
                 match sl_writer (es_slots st x), kn_px ks x with
                 | Some (wr, we), Some (pr, pf) =>
                     wr = prod_role rp /\ pr = prod_role rp /\
                     knows (kn_done ks (m_empty rp s0)) (FAcc (prod_role rp)) we = true /\
                     knows (kn_done ks (m_empty rp s0)) (FFence (prod_role rp)) pf = true
                 | _, _ => False
                 end))).

  Lemma ksched_prod_chunk : forall g st ks p,
    g < pcp_total P ->
    lock_inv g st ks p ->
    exists tr st1 ks1 p1,
      ksched st ks p tr st1 ks1 p1 /\
      cons_loop_inv g 0 st1 ks1 p1.
  Proof.
    intros g st ks p Hg Hinv.
    destruct Hinv as (_ & Hnr & Hns & Hth & (Hbr0 & Hpbr & Hpbq & Hpbp & Hcpk) & Huf & Hpx & Hkb & Hall_le & Hrf_gl &
                      Hphi & Hpprod & Hpcons & (Hpq & Hpps & Hppr) & Hcq &
                      Hkinit & Hmik & Hmnon & Hstg).
    destruct Hpok as (_ & _ & Hp_ok & _ & _ & _ & _).
    specialize (Hp_ok g Hg) as (Hpre_sc & Hmid_sc & Htma_map & Htma_sc & Hconv_ok & Hpost_sc).
    set (s := g mod pcr_R rp). set (q := g / pcr_R rp).
    set (has_p := has_prev_of (pcp_drain P) g). set (prev := (g - 1) mod pcr_R rp).
    set (ch := pcp_prod P g).
    set (m_tma := if pcr_conv_mode rp then m_raw rp s else m_full s).
    set (tma_slots := if pcr_conv_mode rp then pcr_raw_slots rp s else pcr_stage_slots rp s).
    set (conv_tail := if pcr_conv_mode rp then
                        [ActMbarTryWait (prod_role rp) (m_raw rp s) (Nat.odd q) false] ++
                        flat_map (conv_step_acts rp) (ppc_conv ch) ++
                        [ActFenceProxyAsync (prod_role rp) false; ActMbarArrive (prod_role rp) (m_full s) 1 false]
                      else []).
    fold ch s tma_slots in Hpre_sc, Hmid_sc, Htma_map, Htma_sc, Hconv_ok, Hpost_sc.
    assert (Hs : s < pcr_R rp) by (apply Nat.mod_upper_bound; lia).
    assert (Hpr_lt : prod_role rp < n_roles rp) by (unfold prod_role, n_roles; lia).
    assert (Hpr_ne_env : prod_role rp <> env_role rp) by (unfold prod_role, env_role, n_roles; lia).
    assert (Henv_ne_c : forall c, c < pcr_n_cons rp -> c <> env_role rp /\ c <> prod_role rp) by (intros c Hc; unfold env_role, prod_role, n_roles; lia).
    destruct (pcr_Hslots_ok rp Hwf s Hs) as (Hs_ne & Hs_nd & Hs_bd).
    assert (Hs_len : 1 <= length (pcr_stage_slots rp s)) by (destruct (pcr_stage_slots rp s); [contradiction|cbn; lia]).
    (* Unfold producer program for chunk g *)
    rewrite prod_chunks_from_unfold in Hpprod by exact Hg.
    unfold prod_chunk_acts in Hpprod; fold ch s q m_tma tma_slots in Hpprod.
    rewrite <- !app_assoc in Hpprod; cbn [app] in Hpprod.
    (* Step 1: ppc_pre *)
    set (rest1 := ActMbarTryWait (prod_role rp) (m_empty rp s) (negb (Nat.odd q)) true ::
                  ppc_mid ch ++ ActMbarExpectTx (prod_role rp) m_tma (length tma_slots) true ::
                  flat_map (fun pr => fst pr ++ [ActMbarTmaIssue (prod_role rp) m_tma [snd pr]]) (ppc_tma ch) ++
                  conv_tail ++ ppc_post ch ++ prod_chunks_from rp P (S g) ++ role_tail_full rp P (prod_role rp)).
    assert (Hpprod' : p (prod_role rp) = ppc_pre ch ++ rest1)
      by (rewrite Hpprod; unfold rest1, conv_tail; destruct (pcr_conv_mode rp); cbn [app]; repeat rewrite <- app_assoc; reflexivity).
    destruct (ksched_sc_list (prod_role rp) (ppc_pre ch) st ks p rest1 Hnr Hth Hpr_lt Hpre_sc Hpprod'
                ltac:(intros rg _; apply reg_in_flight_nil; assumption))
      as (tr1 & st1 & p1 & Hk1 & Hp1r & Hp1o & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & _ & E6s & Ebq1).
    (* Extract stage [s] facts *)
    destruct (empty_ph_at_cur g) as [Hep_s Hfp_s]; fold s q in Hep_s, Hfp_s.
    destruct (Hstg s Hs) as (mbf & mbe & Embf & Embe & Fia & Fir & Ffi & Eia & Eir & Efi & Hiv_s &
                             Fph & Far & Ftx & Fis & Fcm & Fps &
                             Eph & Ear & Etx & Eis & Ecm & Eps &
                             Hfcv & Hfenv & Hecv & [Hpl_s Hraw_s] & Hed_s & Hcl_s & Hcv_c & Hcv_e & Hsl_s).
    rewrite Hfp_s, Hep_s in *.
    (* Step 2: ActMbarTryWait prod (m_empty rp s) (negb (Nat.odd q)) true *)
    set (aw := ActMbarTryWait (prod_role rp) (m_empty rp s) (negb (Nat.odd q)) true).
    assert (Hwf_w : act_wf st1 aw = true)
      by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, aw; rewrite E1, E3, Hnr, Hth, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hpr_lt).
    assert (Hvis_e : mbar_visible_to (rs_vc (es_roles st1 (prod_role rp))) (prod_role rp) mbe = true).
    { unfold mbar_visible_to; rewrite Efi, Eir; destruct (prod_role rp =? pcr_init_role rp); [reflexivity|].
      cbn [andb]; apply vc_happens_after_iff; destruct (E8 (prod_role rp)) as [Evp _]; rewrite Evp; apply (proj2 (Hiv_s (prod_role rp) Hpr_lt)). }
    assert (Hpar_w : Bool.eqb (Nat.odd q) (negb (Nat.odd q)) = false) by (destruct (Nat.odd q); reflexivity).
    assert (Hstep_w : exists st2, epoch_step st1 aw = Some st2 /\
      es_n_roles st2 = n_roles rp /\ es_n_slots st2 = pcr_n_slots rp /\ es_role_threads st2 = pc_threads rp /\
      es_slots st2 = es_slots st /\ es_mbars st2 = es_mbars st /\ es_bars st2 = es_bars st /\ es_unfenced st2 = [] /\
      es_syncs st2 = es_syncs st /\
      (forall r0, r0 <> prod_role rp -> es_roles st2 r0 = es_roles st r0) /\
      (forall q0, rs_vc (es_roles st (prod_role rp)) q0 <= rs_vc (es_roles st2 (prod_role rp)) q0) /\
      rs_wgmma_queue (es_roles st2 (prod_role rp)) = [] /\
      rs_wgmma_pending_smem (es_roles st2 (prod_role rp)) = [] /\
      rs_wgmma_pending_regs (es_roles st2 (prod_role rp)) = [] /\
      rs_bulk_queue (es_roles st2 (prod_role rp)) = [] /\
      rs_bulk_pending (es_roles st2 (prod_role rp)) = [] /\
      (forall ph0, q = S ph0 -> exists cvce, mb_completed_vcs mbe ph0 = Some cvce /\
         forall q0, cvce q0 <= rs_vc (es_roles st2 (prod_role rp)) q0)).
    { destruct (E8 (prod_role rp)) as (Evp & Eqp1 & Eqp2 & Eqp3); destruct (Ebq1 (prod_role rp)) as [Bqp1 Bqp2].
      destruct q as [|q'] eqn:Eq.
      - exists st1; split; [rewrite epoch_step_unfold_wf by exact Hwf_w; unfold aw; cbn [epoch_step_core]; rewrite E5, Embe, Hvis_e, Eph, Hpar_w; reflexivity|].
        split; [congruence|split; [congruence|split; [congruence|split; [exact E4|split; [exact E5|split; [exact E6|split; [congruence|split; [exact E6s|]]]]]]]].
        split; [exact E9|split; [intros; rewrite Evp; lia|split; [congruence|split; [congruence|split; [congruence|split; [congruence|split; [congruence|intros; lia]]]]]]].
      - destruct (Hecv q' ltac:(lia)) as [cvce Hcvce].
        set (st2 := upd_role st1 (prod_role rp) (set_role_vc (es_roles st1 (prod_role rp)) (vc_join (rs_vc (es_roles st1 (prod_role rp))) cvce))).
        exists st2; split.
        + rewrite epoch_step_unfold_wf by exact Hwf_w; unfold aw; cbn [epoch_step_core]; rewrite E5, Embe, Hvis_e, Eph, Hpar_w, Hcvce; reflexivity.
        + split; [unfold st2; cbn [es_n_roles upd_role]; congruence|split; [unfold st2; cbn [es_n_slots upd_role]; congruence|split; [unfold st2; cbn [es_role_threads upd_role]; congruence|split; [exact E4|split; [exact E5|split; [exact E6|split; [unfold st2; cbn [es_unfenced upd_role]; congruence|split; [exact E6s|]]]]]]]].
          split; [intros r0 Hr0; unfold st2; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq r0 (prod_role rp)) Hr0); apply E9; exact Hr0|].
          split; [intros q0; unfold st2; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; rewrite Evp; apply vc_join_ge_l|].
          split; [unfold st2; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue set_role_vc]; congruence|].
          split; [unfold st2; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_pending_smem set_role_vc]; congruence|].
          split; [unfold st2; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_pending_regs set_role_vc]; congruence|].
          split; [unfold st2; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_bulk_queue set_role_vc]; congruence|].
          split; [unfold st2; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_bulk_pending set_role_vc]; congruence|].
          intros ph0 Hph0; injection Hph0 as ->; exists cvce; split; [exact Hcvce|intros q0; unfold st2; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; apply vc_join_ge_r]. }
    destruct Hstep_w as (st2 & Hs2 & W1 & W2 & W3 & W4 & W5 & W6 & W7 & W6s & W8 & W9 & W10 & W11 & W12 & W10b & W11b & W13).
    assert (Hnm_w : needs_met st1 ks aw = true).
    { unfold aw; cbn [needs_met]; rewrite (proj1 (proj2 (proj2 (Hmik (prod_role rp) Hpr_lt) s Hs))); cbn [andb];
      apply Nat.leb_le; unfold phase_of; rewrite E5, Embe, Eph; lia. }
    set (ks2 := teach st1 st2 ks aw).
    set (p2 := set_prog p1 (prod_role rp) (ppc_mid ch ++ ActMbarExpectTx (prod_role rp) m_tma (length tma_slots) true ::
                  flat_map (fun pr => fst pr ++ [ActMbarTmaIssue (prod_role rp) m_tma [snd pr]]) (ppc_tma ch) ++
                  conv_tail ++ ppc_post ch ++ prod_chunks_from rp P (S g) ++ role_tail_full rp P (prod_role rp))).
    assert (Hk2 : ksched st1 ks p1 [(aw, act_phase st1 aw)] st2 ks2 p2)
      by (eapply ksched_one; [eapply ReadyRole; [exact Hp1r|reflexivity]|exact Hs2|exact Hnm_w]).
    assert (Hks2_ld : forall f, count_of (kn_lead ks (prod_role rp)) f <= count_of (kn_lead ks2 (prod_role rp)) f /\
                                count_of (kn_done ks (m_empty rp s)) f <= count_of (kn_lead ks2 (prod_role rp)) f).
    { intros f; unfold ks2, aw; cbn [teach set_kn kn_lead]; rewrite upd_same; split; [apply count_of_join_ge_r|apply count_of_join_ge_l]. }
    assert (Hks2_kb : ks_bounded st2 ks2).
    { assert (Hcb : forall f, cur_bound st ks f <= cur_bound st2 ks2 f).
      { apply cur_bound_mono; [intros r0; unfold own_epoch; destruct (Nat.eq_dec r0 (prod_role rp)) as [->|Hne]; [apply W9|rewrite W8 by exact Hne; lia]
                              |intros r0; unfold ks2, aw; cbn; lia|intros m0; unfold phase_of; rewrite W5; lia]. }
      destruct Hkb as (Ha & Hm & Hr).
      split; [intros r0; unfold ks2, aw; cbn [teach set_kn kn_all kn_lead]; split; [eapply kbound_mono; [exact Hcb|apply Ha]|];
        destruct (Nat.eq_dec r0 (prod_role rp)) as [->|Hne]; [rewrite upd_same; apply kbound_join; eapply kbound_mono; [exact Hcb|apply Hm|exact Hcb|apply Ha]
                                                             |rewrite upd_other by exact Hne; eapply kbound_mono; [exact Hcb|apply Ha]]|].
      split; [intros m0; unfold ks2, aw; cbn [teach set_kn kn_now kn_done]; split; eapply kbound_mono; [exact Hcb|apply Hm|exact Hcb|apply Hm]|].
      intros x0; unfold ks2, aw; cbn [teach set_kn kn_rf]; eapply kbound_mono; [exact Hcb|apply Hr]. }
    assert (Hks2_f : count_of (kn_lead ks2 (prod_role rp)) (FPhase (m_full s)) = q).
    { pose proof (kbound_count_le _ _ (FPhase (m_full s)) (proj2 (proj1 Hks2_kb (prod_role rp)))) as Hle.
      cbn [cur_bound] in Hle; unfold phase_of in Hle; rewrite W5, Embf, Fph in Hle.
      destruct q as [|q']; [lia|].
      destruct (Hed_s ltac:(lia)) as [_ Hge]; pose proof (proj2 (Hks2_ld (FPhase (m_full s)))); lia. }
    assert (Hks2_e : count_of (kn_lead ks2 (prod_role rp)) (FPhase (m_empty rp s)) >= q).
    { destruct q as [|q']; [lia|destruct (Hed_s ltac:(lia)) as [He _]; pose proof (proj2 (Hks2_ld (FPhase (m_empty rp s)))); lia]. }
    (* Step 3: ppc_mid *)
    set (rest3 := ActMbarExpectTx (prod_role rp) m_tma (length tma_slots) true ::
                  flat_map (fun pr => fst pr ++ [ActMbarTmaIssue (prod_role rp) m_tma [snd pr]]) (ppc_tma ch) ++
                  conv_tail ++ ppc_post ch ++ prod_chunks_from rp P (S g) ++ role_tail_full rp P (prod_role rp)).
    destruct (ksched_sc_list (prod_role rp) (ppc_mid ch) st2 ks2 p2 rest3 W1 W3 Hpr_lt Hmid_sc
                ltac:(unfold p2, set_prog; rewrite Nat.eqb_refl; reflexivity)
                ltac:(intros rg _; apply reg_in_flight_nil; assumption))
      as (tr3 & st3 & p3 & Hk3 & Hp3r & Hp3o & M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & _ & M6s & Mbq3).
    assert (Hown_s_none : forall x, In x (pcr_stage_slots rp s) -> sl_owner (es_slots st x) = OwnerNone).
    { intros x Hx; apply (owner_wgmma_none_of_zero rp st x _ (proj1 (Hsl_s x Hx))); intros c Hc.
      destruct (Hcq c Hc) as (Cps & _ & Cq); unfold wgq_of; rewrite Cps, app_nil_r.
      destruct ((g <? pcp_total P) && has_prev_of (pcp_drain P) g) eqn:Ehp; [|rewrite Cq; reflexivity].
      destruct Cq as (grp & Hgrp & Hsm & _); rewrite Hgrp; cbn [map concat]; rewrite app_nil_r.
      apply occ_zero_notin; intro Hin; apply (proj1 (Forall_forall _ _) Hsm x) in Hin.
      apply andb_prop in Ehp as [_ Hhp]; unfold has_prev_of in Hhp; apply andb_prop in Hhp as [Hg0 _]; apply negb_true_iff, Nat.eqb_neq in Hg0.
      exact (pcr_Hslots_disj rp Hwf ((g - 1) mod pcr_R rp) s x (Nat.mod_upper_bound (g - 1) (pcr_R rp) ltac:(lia)) Hs (prev_stage_neq (pcr_R rp) g HR ltac:(lia)) Hin Hx). }
    destruct (M8 (prod_role rp)) as (Ev3 & Eq3_1 & Eq3_2 & Eq3_3); destruct (Mbq3 (prod_role rp)) as [Bq3_1 Bq3_2].
    assert (Hpart_s : adv_empty g s && (0 <? pcr_n_cons rp) = pcp_drain P g).
    { unfold adv_empty; fold has_p prev s; rewrite Nat.eqb_refl, (proj2 (Nat.ltb_lt 0 (pcr_n_cons rp)) ltac:(lia)), andb_true_r.
      destruct has_p eqn:Ehp; [|cbn; rewrite andb_true_r; reflexivity].
      unfold has_p, has_prev_of in Ehp; apply andb_prop in Ehp as [Hg0 _]; apply negb_true_iff, Nat.eqb_neq in Hg0.
      rewrite (proj2 (Nat.eqb_neq s prev) (Nat.neq_sym _ _ (prev_stage_neq (pcr_R rp) g HR ltac:(lia)))); cbn; rewrite andb_true_r; reflexivity. }
    assert (Hfp'_s : full_ph_at (S g) s = S q) by (rewrite full_ph_step by exact Hs; rewrite Nat.eqb_refl, Hfp_s; reflexivity).
    assert (Hep'_s : empty_ph_at (S g) s = if pcp_drain P g then S q else q).
    { rewrite empty_ph_step by exact Hs; rewrite <- Hep_s.
      assert (Eadv : adv_empty g s = pcp_drain P g) by (rewrite <- Hpart_s, (proj2 (Nat.ltb_lt 0 (pcr_n_cons rp)) ltac:(lia)), andb_true_r; reflexivity).
      rewrite Eadv, Hep_s; reflexivity. }
    (* Split on converter mode *)
    destruct (pcr_conv_mode rp) eqn:Ecm_rp.
    - (* ========== CONVERTER MODE: pcr_conv_mode rp = true ========== *)
      assert (Emtma : m_tma = m_raw rp s) by reflexivity.
      assert (Etsl : tma_slots = pcr_raw_slots rp s) by reflexivity.
      rewrite Etsl in Htma_map; unfold rest3 in Hp3r; rewrite Emtma, Etsl in Hp3r.
      destruct (pcr_Hconv_ok rp Hwf Ecm_rp) as [Hpb_bd Hraw_all].
      destruct (Hraw_all s Hs) as (Hraw_ne & Hraw_nd & Hraw_sub).
      assert (Hraw_len : 1 <= length (pcr_raw_slots rp s)) by (destruct (pcr_raw_slots rp s); [contradiction|cbn; lia]).
      destruct (Hraw_s Ecm_rp) as (mbr & Embr & Ria & Rir & Rfi & Hiv_r & Rph & Rar & Rtx & Ris & Rcm & Rps & Hrcv & Hrenv & Rka & Rkl).
      assert (Hks2_r : count_of (kn_lead ks2 (prod_role rp)) (FPhase (m_raw rp s)) = q).
      { pose proof (kbound_count_le _ _ (FPhase (m_raw rp s)) (proj2 (proj1 Hks2_kb (prod_role rp)))) as Hle;
        cbn [cur_bound] in Hle; unfold phase_of in Hle; rewrite W5, Embr, Rph in Hle;
        pose proof (proj1 (Hks2_ld (FPhase (m_raw rp s)))); lia. }
      (* Step 4c: ActMbarExpectTx prod (m_raw rp s) (length raw_slots s) true *)
      set (ae := ActMbarExpectTx (prod_role rp) (m_raw rp s) (length (pcr_raw_slots rp s)) true).
      assert (Hwf_e : act_wf st3 ae = true)
        by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, ae; rewrite M1, M3, W1, W3, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hpr_lt).
      assert (Hvis_r : mbar_visible_to (rs_vc (es_roles st3 (prod_role rp))) (prod_role rp) mbr = true).
      { unfold mbar_visible_to; rewrite Rfi, Rir; destruct (prod_role rp =? pcr_init_role rp); [reflexivity|].
        cbn [andb]; apply vc_happens_after_iff; rewrite Ev3; eapply Nat.le_trans; [apply (Hiv_r (prod_role rp) Hpr_lt)|apply W9]. }
      set (mbr_e := mk_mbar_record (mb_init_arrivals mbr) (mb_init_role mbr) (mb_init_vc mbr) (mb_fenced_init mbr)
                      (mb_phase mbr) 1 (length (pcr_raw_slots rp s)) 0 0
                      (vc_join (mb_phase_vc mbr) (rs_vc (es_roles st3 (prod_role rp)))) (mb_phase_slots mbr) (mb_completed_vcs mbr)).
      set (st4 := upd_mbar st3 (m_raw rp s) mbr_e).
      assert (Hs4 : epoch_step st3 ae = Some st4).
      { rewrite epoch_step_unfold_wf by exact Hwf_e; unfold ae; cbn [epoch_step_core]; rewrite M5, W5, Embr, Hvis_r, Rar, Ria, Rtx, Ris, Rcm; cbn [Nat.add Nat.leb Nat.eqb andb].
        unfold mbar_maybe_complete; cbv zeta.
        assert (Hcond : ((1 =? 1) && (length (pcr_raw_slots rp s) =? 0) && (0 =? 0)) = false)
          by (rewrite (proj2 (Nat.eqb_neq (length (pcr_raw_slots rp s)) 0) ltac:(lia)); reflexivity).
        cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas]; rewrite Hcond; cbv iota; unfold st4, mbr_e; rewrite Ria; reflexivity. }
      assert (Hkmr2 : knows_mbar ks2 (kn_lead ks2 (prod_role rp)) (m_raw rp s) = true)
        by (eapply knows_mbar_mono; [reflexivity|intros f; apply (proj1 (Hks2_ld f))|apply (proj2 (proj2 (proj2 (Hmik (prod_role rp) Hpr_lt) s Hs)) Ecm_rp)]).
      assert (Hnm_e : needs_met st3 ks2 ae = true)
        by (unfold ae; cbn [needs_met]; rewrite Hkmr2; unfold phase_of; rewrite M5, W5, Embr, Rph, Hks2_r, Nat.eqb_refl; reflexivity).
      set (ks4 := teach st3 st4 ks2 ae).
      set (p4 := set_prog p3 (prod_role rp) (flat_map (fun pr => fst pr ++ [ActMbarTmaIssue (prod_role rp) (m_raw rp s) [snd pr]]) (ppc_tma ch) ++
                    conv_tail ++ ppc_post ch ++ prod_chunks_from rp P (S g) ++ role_tail_full rp P (prod_role rp))).
      assert (Hk4 : ksched st3 ks2 p3 [(ae, act_phase st3 ae)] st4 ks4 p4)
        by (eapply ksched_one; [eapply ReadyRole; [exact Hp3r|reflexivity]|exact Hs4|exact Hnm_e]).
      assert (Hks4_eq : ks4 = set_kn ks2 (kn_all ks2) (kn_lead ks2) (upd (kn_now ks2) (m_raw rp s) (know_join (kn_lead ks2 (prod_role rp)) (kn_now ks2 (m_raw rp s))))).
      { unfold ks4, ae; cbn [teach]; unfold close_phase, phase_of; rewrite M5, W5, Embr; unfold st4; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; cbn [mb_phase]; rewrite Nat.eqb_refl; reflexivity. }
      (* Step 5c: TMA issues on m_raw rp s *)
      assert (Hkmr4 : knows_mbar ks4 (kn_lead ks4 (prod_role rp)) (m_raw rp s) = true) by (rewrite Hks4_eq; exact Hkmr2).
      destruct (ksched_prod_tma_list s (m_raw rp s) (ppc_tma ch) st4 ks4 p4
                  (conv_tail ++ ppc_post ch ++ prod_chunks_from rp P (S g) ++ role_tail_full rp P (prod_role rp)) mbr_e Hs
                  ltac:(unfold st4; cbn; congruence) ltac:(unfold st4; cbn; congruence) ltac:(unfold st4; cbn; congruence)
                  ltac:(unfold st4; cbn; congruence) ltac:(intros x0; unfold st4; cbn [es_slots upd_mbar]; rewrite M4, W4; apply Hpx)
                  ltac:(unfold st4; cbn; congruence) ltac:(unfold st4; cbn; congruence)
                  ltac:(unfold st4; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; reflexivity)
                  Rfi ltac:(unfold st4, mbr_e; cbn [es_roles upd_mbar mb_init_vc mb_init_role]; rewrite Ev3, Rir; eapply Nat.le_trans; [apply (Hiv_r (prod_role rp) Hpr_lt)|apply W9])
                  Hkmr4 ltac:(rewrite Hks4_eq; unfold mbr_e; cbn [set_kn kn_lead mb_phase]; rewrite Rph; exact Hks2_r)
                  ltac:(rewrite Htma_map; exact Hraw_nd)
                  ltac:(apply Forall_forall; intros pr Hpr; split; [exact (proj1 (Forall_forall _ _) Htma_sc pr Hpr)|apply (proj1 (Forall_forall _ _) Hraw_sub); rewrite <- Htma_map; apply in_map; exact Hpr]))
        as (tr5 & st5 & p5 & Hk5 & Hp5r & Hp5o & T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & (mbr5 & Em5 & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12) & Tsl & Toth & T6s & Tbq5).
      { intros x Hx; rewrite Htma_map in Hx; pose proof (proj1 (Forall_forall _ _) Hraw_sub x Hx) as Hxs.
        destruct (Hsl_s x Hxs) as (_ & _ & H0 & Hsucc & Heq_s).
        unfold st4; cbn [es_slots es_roles upd_mbar]; rewrite M4, W4, Ev3.
        split; [apply Hown_s_none; exact Hxs|].
        destruct q as [|q'] eqn:Eq.
        - destruct (H0 eq_refl) as (Sw & Sp & Sr & Srf).
          split; [unfold slot_writer_happens_before; rewrite Sw; reflexivity|].
          split; [unfold slot_readers_happen_before; rewrite Sr; reflexivity|].
          split; [unfold knows_writer, st4; cbn [es_slots upd_mbar]; rewrite M4, W4, Sw; reflexivity|].
          split; [unfold knows_readers, st4; cbn [es_slots upd_mbar]; rewrite M4, W4, Sr; reflexivity|].
          split; [unfold knows_store_fence, st4; cbn [es_slots upd_mbar]; rewrite M4, W4, Sw; reflexivity|].
          unfold knows_read_fences; rewrite Hks4_eq; unfold ks2, aw; cbn [teach set_kn kn_rf]; rewrite Srf; reflexivity.
        - destruct (Hsucc q' eq_refl) as [Spx Hsw]; unfold stage_written_know in Hsw; rewrite Ecm_rp in Hsw;
          destruct Hsw as (we & pf & cvc & Sw & Hpxx & Hcv & Hwe & _).
          destruct (Heq_s eq_refl) as (Hrd_e & Hrf_e & Hwr_e).
          specialize (Hwr_e eq_refl q' eq_refl); rewrite Sw, Hpxx in Hwr_e; destruct Hwr_e as (_ & _ & Hkn_w & Hkn_f).
          destruct (W13 q' eq_refl) as (cvce & Hcve & Hcvce_le).
          destruct (Hcv_e q' cvc ltac:(lia) Hcv) as (cvce' & Hcve' & Hcv_le).
          assert (Ecvce : cvce' = cvce) by congruence; subst cvce'.
          split; [unfold slot_writer_happens_before; rewrite Sw; apply vc_happens_after_iff; eapply Nat.le_trans; [exact Hwe|eapply Nat.le_trans; [apply Hcv_le|apply Hcvce_le]]|].
          split; [unfold slot_readers_happen_before; apply forallb_forall; intros [rr re] Hin; destruct (Hrd_e rr re Hin) as (_ & _ & _ & cvce2 & Hcve2 & Hre);
                  replace (S q' - 1) with q' in Hcve2 by lia; assert (cvce2 = cvce) by congruence; subst cvce2;
                  apply vc_happens_after_iff; eapply Nat.le_trans; [exact Hre|apply Hcvce_le]|].
          split; [unfold knows_writer, role_env, st4; cbn [es_n_roles es_slots upd_mbar]; rewrite M1, W1, M4, W4, Sw, (proj2 (Nat.eqb_neq (prod_role rp) (n_roles rp)) ltac:(unfold prod_role, n_roles; lia)), Hks4_eq; cbn [set_kn kn_lead];
                  apply knows_iff; apply knows_iff in Hkn_w; eapply Nat.le_trans; [exact Hkn_w|apply (proj2 (Hks2_ld (FAcc (prod_role rp))))]|].
          split; [unfold knows_readers, st4; cbn [es_slots upd_mbar]; rewrite M4, W4; apply forallb_forall; intros [rr re] Hin; destruct (Hrd_e rr re Hin) as (_ & _ & Hkn & _);
                  rewrite Hks4_eq; cbn [set_kn kn_lead fst snd]; apply knows_iff; apply knows_iff in Hkn; eapply Nat.le_trans; [exact Hkn|apply (proj2 (Hks2_ld (FAcc rr)))]|].
          split; [unfold knows_store_fence, role_env, st4; cbn [es_n_roles es_slots upd_mbar]; rewrite M1, W1, M4, W4, Sw, (proj2 (Nat.eqb_neq (prod_role rp) (n_roles rp)) ltac:(unfold prod_role, n_roles; lia)), Hks4_eq; cbn [set_kn kn_px kn_lead];
                  assert (Hpx2 : kn_px ks2 x = kn_px ks x) by reflexivity; rewrite Hpx2, Hpxx;
                  apply knows_iff; apply knows_iff in Hkn_f; eapply Nat.le_trans; [exact Hkn_f|apply (proj2 (Hks2_ld (FFence (prod_role rp))))]|].
          unfold knows_read_fences; rewrite Hks4_eq; cbn [set_kn kn_lead kn_rf];
          assert (Hrf2 : kn_rf ks2 = kn_rf ks) by reflexivity; rewrite Hrf2;
          apply forallb_forall; intros [f0 n0] Hin; destruct (Hrf_e f0 n0 Hin) as [_ Hkn]; cbn [fst snd];
          apply knows_iff; apply knows_iff in Hkn; eapply Nat.le_trans; [exact Hkn|apply (proj2 (Hks2_ld f0))]. }
      { unfold p4, set_prog; rewrite Nat.eqb_refl; reflexivity. }
      (* Step 6c: TMA completes on m_raw rp s *)
      unfold mbr_e in Q1, Q2, Q3, Q4, Q5, Q6, Q7, Q8, Q9, Q10, Q11, Q12;
        cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs] in Q1, Q2, Q3, Q4, Q5, Q6, Q7, Q8, Q9, Q10, Q11, Q12.
      assert (Hlen_tma : length (ppc_tma ch) = length (pcr_raw_slots rp s)) by (rewrite <- Htma_map, length_map; reflexivity).
      destruct (ksched_tma_completes (length (pcr_raw_slots rp s)) (m_raw rp s) st5 ks4 p5 mbr5 Hraw_len T1 T2 T3 Em5
                  ltac:(rewrite Q1; exact Ria) Q6 Q7 ltac:(rewrite Q8, Q9, Hlen_tma; lia))
        as (tr6 & st6 & ks6 & Hk6 & Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & Z6s).
      assert (Henv_pre : es_roles st5 (env_role rp) = es_roles st (env_role rp)).
      { rewrite T7 by (unfold env_role, prod_role, n_roles; lia); unfold st4; cbn [es_roles upd_mbar]; rewrite M9, W8 by (unfold env_role, prod_role, n_roles; lia); reflexivity. }
      set (env_e1 := S (rs_vc (es_roles st (env_role rp)) (env_role rp))).
      assert (Henv_e1 : S (rs_vc (es_roles st5 (env_role rp)) (env_role rp)) = env_e1) by (rewrite Henv_pre; reflexivity).
      assert (Hsl_r6 : forall x, In x (pcr_raw_slots rp s) -> es_slots st6 x = mk_slot_record (Some (env_role rp, env_e1)) [] VisBoth OwnerNone).
      { intros x Hx; rewrite <- Henv_e1; apply Z10; [rewrite Q12; right; rewrite Htma_map; exact Hx|rewrite Q5; apply (proj1 (Tsl x ltac:(rewrite Htma_map; exact Hx)))]. }
      assert (Hsl_nr6 : forall x, ~ In x (pcr_raw_slots rp s) -> es_slots st6 x = es_slots st x).
      { intros x Hx; rewrite Z11; [rewrite Toth by (rewrite Htma_map; exact Hx); unfold st4; cbn [es_slots upd_mbar]; rewrite M4, W4; reflexivity|intro Hin; apply Q12 in Hin; rewrite Rps, Htma_map in Hin; destruct Hin as [[]|Hin]; contradiction]. }
      (* Step 7c: ActMbarTryWait prod (m_raw rp s) (Nat.odd q) false *)
      unfold conv_tail in Hp5r; rewrite <- !app_assoc in Hp5r; cbn [app] in Hp5r.
      set (awr := ActMbarTryWait (prod_role rp) (m_raw rp s) (Nat.odd q) false).
      assert (Hwf_wr : act_wf st6 awr = true)
        by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, awr; rewrite Z1, Z3, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hpr_lt).
      destruct (T6 (prod_role rp)) as (Tv5 & Tq5_1 & Tq5_2 & Tq5_3); destruct (Tbq5 (prod_role rp)) as [Tb5_1 Tb5_2].
      assert (Hv6p : rs_vc (es_roles st6 (prod_role rp)) = rs_vc (es_roles st2 (prod_role rp)))
        by (rewrite Z7 by exact Hpr_ne_env; rewrite Tv5; unfold st4; cbn [es_roles upd_mbar]; exact Ev3).
      set (cvc_r := vc_set (env_role rp) env_e1 (mb_phase_vc mbr5)).
      set (mbr6 := mk_mbar_record (mb_init_arrivals mbr5) (mb_init_role mbr5) (mb_init_vc mbr5) (mb_fenced_init mbr5)
                     (S (mb_phase mbr5)) 0 0 0 0 vc_empty [] (fun ph => if ph =? mb_phase mbr5 then Some cvc_r else mb_completed_vcs mbr5 ph)).
      assert (Embr6 : es_mbars st6 (m_raw rp s) = Some mbr6) by (unfold mbr6, cvc_r; rewrite <- Henv_e1; exact Z8).
      assert (Hvis_r6 : mbar_visible_to (rs_vc (es_roles st6 (prod_role rp))) (prod_role rp) mbr6 = true).
      { unfold mbar_visible_to, mbr6; cbn [mb_fenced_init mb_init_role mb_init_vc]; rewrite Q4, Q2, Q3, Rfi, Rir, Hv6p;
        destruct (prod_role rp =? pcr_init_role rp); [reflexivity|cbn [andb]; apply vc_happens_after_iff; eapply Nat.le_trans; [apply (Hiv_r (prod_role rp) Hpr_lt)|apply W9]]. }
      set (st7 := upd_role st6 (prod_role rp) (set_role_vc (es_roles st6 (prod_role rp)) (vc_join (rs_vc (es_roles st6 (prod_role rp))) cvc_r))).
      assert (Hs7 : epoch_step st6 awr = Some st7).
      { rewrite epoch_step_unfold_wf by exact Hwf_wr; unfold awr; cbn [epoch_step_core];
        rewrite Embr6, Hvis_r6; unfold mbr6; cbn [mb_phase mb_completed_vcs]; rewrite Q5, Rph, odd_succ_negb;
        assert (Hp : Bool.eqb (negb (Nat.odd q)) (Nat.odd q) = false) by (destruct (Nat.odd q); reflexivity);
        rewrite Hp, Nat.eqb_refl; reflexivity. }
      assert (Hnm_wr : needs_met st6 ks6 awr = true).
      { unfold awr; cbn [needs_met].
        assert (Hkm : knows_mbar ks6 (kn_all ks6 (prod_role rp)) (m_raw rp s) = true)
          by (rewrite Z12, Hks4_eq; unfold ks2, aw; cbn [teach set_kn kn_all kn_init]; apply (proj2 (proj2 (proj1 (Hmik (prod_role rp) Hpr_lt) s Hs)) Ecm_rp)).
        rewrite Hkm; unfold phase_of; rewrite Embr6; unfold mbr6; cbn [mb_phase]; rewrite Q5, Rph, Z12, Hks4_eq; unfold ks2, aw; cbn [teach set_kn kn_all];
        apply Nat.leb_le; lia. }
      set (ks7 := teach st6 st7 ks6 awr).
      set (p7 := set_prog p5 (prod_role rp) (flat_map (conv_step_acts rp) (ppc_conv ch) ++
                   [ActFenceProxyAsync (prod_role rp) false; ActMbarArrive (prod_role rp) (m_full s) 1 false] ++
                   ppc_post ch ++ prod_chunks_from rp P (S g) ++ role_tail_full rp P (prod_role rp))).
      assert (Hk7 : ksched st6 ks6 p5 [(awr, act_phase st6 awr)] st7 ks7 p7)
        by (eapply ksched_one; [eapply ReadyRole; [exact Hp5r|reflexivity]|exact Hs7|exact Hnm_wr]).
      assert (Hdn_r6 : kn_done ks6 (m_raw rp s) = learn (FPhase (m_raw rp s)) (S q) (know_join (kn_lead ks2 (prod_role rp)) (kn_now ks (m_raw rp s)))).
      { rewrite Z12, Hks4_eq; cbn [kn_done kn_now set_kn]; rewrite !upd_same, Q5, Rph; reflexivity. }
      assert (Hks7_al : forall f, count_of (kn_all ks (prod_role rp)) f <= count_of (kn_all ks7 (prod_role rp)) f /\
                                  count_of (kn_lead ks2 (prod_role rp)) f <= count_of (kn_all ks7 (prod_role rp)) f /\
                                  count_of (kn_all ks7 (prod_role rp)) f <= count_of (kn_lead ks7 (prod_role rp)) f).
      { intros f; unfold ks7, awr; cbn [teach set_kn kn_all kn_lead]; rewrite !upd_same.
        assert (Ea6 : kn_all ks6 (prod_role rp) = kn_all ks (prod_role rp)) by (rewrite Z12, Hks4_eq; reflexivity).
        assert (El6 : kn_lead ks6 (prod_role rp) = kn_lead ks2 (prod_role rp)) by (rewrite Z12, Hks4_eq; reflexivity).
        rewrite Ea6, El6; split; [apply count_of_join_ge_r|split].
        - eapply Nat.le_trans; [|apply count_of_join_ge_l]; rewrite Hdn_r6;
          destruct (fact_eqb (FPhase (m_raw rp s)) f) eqn:Ef;
          [apply fact_eqb_eq in Ef; subst f; rewrite count_of_learn_same; rewrite Hks2_r; lia
          |rewrite count_of_learn_other by (intro H0; subst; rewrite fact_eqb_refl in Ef; discriminate); apply count_of_join_ge_l].
        - apply count_of_join_le_r; eapply Nat.le_trans; [apply Hall_le|apply (proj1 (Hks2_ld f))]. }
      assert (Hks7_kb : ks_bounded st7 ks7).
      { assert (Hcb7 : forall f, cur_bound st2 ks2 f <= cur_bound st7 ks7 f).
        { apply cur_bound_mono.
          - intros r0; unfold own_epoch, st7; cbn [es_roles upd_role]; destruct (Nat.eq_dec r0 (prod_role rp)) as [->|Hne1].
            + rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; rewrite Hv6p; apply vc_join_ge_l.
            + rewrite (proj2 (Nat.eqb_neq r0 (prod_role rp)) Hne1); destruct (Nat.eq_dec r0 (env_role rp)) as [->|Hne2].
              * rewrite Z6, Henv_pre, W8 by (unfold env_role, prod_role, n_roles; lia); cbn [rs_vc set_role_vc]; rewrite vc_inc_same; lia.
              * rewrite Z7, T7 by assumption; unfold st4; cbn [es_roles upd_mbar]; rewrite M9 by exact Hne1; lia.
          - intros r0; unfold ks7, awr; cbn [teach set_kn kn_fence]; rewrite Z12, Hks4_eq; cbn; lia.
          - intros m0; unfold phase_of, st7; cbn [es_mbars upd_role]; destruct (Nat.eq_dec m0 (m_raw rp s)) as [->|Hne].
            + rewrite Embr6, W5, Embr; unfold mbr6; cbn [mb_phase]; rewrite Q5; lia.
            + rewrite Z9, T8 by exact Hne; unfold st4; cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq m0 (m_raw rp s)) Hne), M5; lia. }
        assert (Hdn_kb : kbound (cur_bound st7 ks7) (kn_done ks6 (m_raw rp s))).
        { rewrite Hdn_r6; destruct Hks2_kb as (Ba & Bm & _); apply kbound_learn;
          [apply kbound_join; [eapply kbound_mono; [exact Hcb7|apply Ba]|eapply kbound_mono; [exact Hcb7|apply Bm]]
          |cbn [cur_bound]; unfold phase_of, st7; cbn [es_mbars upd_role]; rewrite Embr6; unfold mbr6; cbn [mb_phase]; rewrite Q5, Rph; lia]. }
        assert (Ea6 : kn_all ks6 = kn_all ks2) by (rewrite Z12, Hks4_eq; reflexivity).
        assert (El6 : kn_lead ks6 = kn_lead ks2) by (rewrite Z12, Hks4_eq; reflexivity).
        assert (Enw6 : forall m0, m0 <> m_raw rp s -> kn_now ks6 m0 = kn_now ks2 m0) by (intros m0 Hm; rewrite Z12, Hks4_eq; cbn [kn_now set_kn]; rewrite !upd_other by exact Hm; reflexivity).
        assert (Enw6_s : kn_now ks6 (m_raw rp s) = []) by (rewrite Z12, Hks4_eq; cbn [kn_now set_kn]; rewrite upd_same; reflexivity).
        assert (Edn6 : forall m0, m0 <> m_raw rp s -> kn_done ks6 m0 = kn_done ks2 m0) by (intros m0 Hm; rewrite Z12, Hks4_eq; cbn [kn_done set_kn]; rewrite upd_other by exact Hm; reflexivity).
        assert (Erf6 : kn_rf ks6 = kn_rf ks2) by (rewrite Z12, Hks4_eq; reflexivity).
        destruct Hks2_kb as (Ba & Bm & Br).
        split.
        - intros r0; change (kbound (cur_bound st7 ks7) (kn_all (teach st6 st7 ks6 awr) r0) /\ kbound (cur_bound st7 ks7) (kn_lead (teach st6 st7 ks6 awr) r0)).
          unfold awr; cbn [teach set_kn kn_all kn_lead]; rewrite Ea6, El6.
          destruct (Nat.eq_dec r0 (prod_role rp)) as [->|Hne];
            [rewrite !upd_same; split; apply kbound_join; [exact Hdn_kb|eapply kbound_mono; [exact Hcb7|apply (proj1 (Ba _))]|exact Hdn_kb|eapply kbound_mono; [exact Hcb7|apply (proj2 (Ba _))]]
            |rewrite !upd_other by exact Hne; destruct (Ba r0); split; eapply kbound_mono; [exact Hcb7|assumption|exact Hcb7|assumption]].
        - split.
          + intros m0; change (kbound (cur_bound st7 ks7) (kn_now (teach st6 st7 ks6 awr) m0) /\ kbound (cur_bound st7 ks7) (kn_done (teach st6 st7 ks6 awr) m0)).
            unfold awr; cbn [teach set_kn kn_now kn_done].
            destruct (Nat.eq_dec m0 (m_raw rp s)) as [->|Hne];
              [split; [rewrite Enw6_s; apply kbound_nil|exact Hdn_kb]
              |rewrite Enw6, Edn6 by exact Hne; destruct (Bm m0); split; eapply kbound_mono; [exact Hcb7|assumption|exact Hcb7|assumption]].
          + intros x0; change (kbound (cur_bound st7 ks7) (kn_rf (teach st6 st7 ks6 awr) x0)); unfold awr; cbn [teach set_kn kn_rf]; rewrite Erf6; eapply kbound_mono; [exact Hcb7|apply Br]. }
      assert (Hks7_mr : count_of (kn_all ks7 (prod_role rp)) (FPhase (m_raw rp s)) = S q /\
                        count_of (kn_lead ks7 (prod_role rp)) (FPhase (m_raw rp s)) = S q).
      { pose proof (kbound_count_le _ _ (FPhase (m_raw rp s)) (proj2 (proj1 Hks7_kb (prod_role rp)))) as Hle;
        cbn [cur_bound] in Hle; unfold phase_of, st7 in Hle; cbn [es_mbars upd_role] in Hle; rewrite Embr6 in Hle; unfold mbr6 in Hle; cbn [mb_phase] in Hle; rewrite Q5, Rph in Hle;
        assert (Hge : S q <= count_of (kn_all ks7 (prod_role rp)) (FPhase (m_raw rp s)))
          by (unfold ks7, awr; cbn [teach set_kn kn_all]; rewrite upd_same; eapply Nat.le_trans; [|apply count_of_join_ge_l]; rewrite Hdn_r6, count_of_learn_same; lia);
        pose proof (proj2 (proj2 (Hks7_al (FPhase (m_raw rp s))))); lia. }
      assert (Hvc7_ge : forall q0, rs_vc (es_roles st2 (prod_role rp)) q0 <= rs_vc (es_roles st7 (prod_role rp)) q0 /\
                                   cvc_r q0 <= rs_vc (es_roles st7 (prod_role rp)) q0)
        by (intros q0; unfold st7; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; rewrite Hv6p; split; [apply vc_join_ge_l|apply vc_join_ge_r]).
      (* Step 8c: ksched_conv_steps *)
      destruct (ksched_conv_steps s (pcr_raw_slots rp s) [] [] [] (ppc_conv ch) st7 ks7 p7
                  ([ActFenceProxyAsync (prod_role rp) false; ActMbarArrive (prod_role rp) (m_full s) 1 false] ++
                   ppc_post ch ++ prod_chunks_from rp P (S g) ++ role_tail_full rp P (prod_role rp))
                  Ecm_rp Hs Z1 Z2 Z3
                  ltac:(intro Ec; unfold st7; cbn [es_bars upd_role]; rewrite Z4, T4; unfold st4; cbn [es_bars upd_mbar]; rewrite M6, W6; exact (Hpbr Ec))
                  ltac:(unfold st7; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue set_role_vc]; rewrite Z7, Tq5_1 by exact Hpr_ne_env; unfold st4; cbn [es_roles upd_mbar]; congruence)
                  ltac:(unfold st7; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_pending_regs set_role_vc]; rewrite Z7, Tq5_3 by exact Hpr_ne_env; unfold st4; cbn [es_roles upd_mbar]; congruence)
                  Hconv_ok ltac:(unfold p7, set_prog; rewrite Nat.eqb_refl; reflexivity)
                  ltac:(intros r0 x0 Hin; unfold st7 in Hin; cbn [es_unfenced upd_role] in Hin; rewrite Z5, T5 in Hin; contradiction)
                  ltac:(intros f; exact (proj2 (proj2 (Hks7_al f)))) Hks7_kb)
        as (tr8 & st8 & ks8 & p8 & Hk8 & Hp8r & Hp8o & C1 & C2 & C3 & C4 & C5 & C6 & [pref8 C7] & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27).
      { assert (Henv7 : kn_env ks7 = (env_e1, (m_raw rp s, S q)) :: kn_env ks4)
          by (unfold ks7, awr; cbn [teach set_kn kn_env]; rewrite Z12; cbn [kn_env]; rewrite Q5, Rph, Henv_e1; reflexivity).
        intros x Hx; unfold st7; cbn [es_slots upd_role].
        destruct (nat_in_list x (pcr_raw_slots rp s)) eqn:Ein.
        - apply nat_in_list_true_iff in Ein; rewrite (Hsl_r6 x Ein); cbn [sl_owner sl_proxy sl_writer sl_readers].
          split; [reflexivity|].
          split.
          { intros _ _; split; [reflexivity|].
            split; [unfold slot_has_visible_writer; apply vc_happens_after_iff; eapply Nat.le_trans; [|apply (proj2 (Hvc7_ge (env_role rp)))]; unfold cvc_r, vc_set; rewrite Nat.eqb_refl; lia|].
            unfold knows_writer, role_env, st7; cbn [es_n_roles es_slots upd_role]; rewrite Z1, (Hsl_r6 x Ein); cbn [sl_writer]; rewrite Nat.eqb_refl, Henv7;
            cbn [find fst snd]; rewrite Nat.eqb_refl; apply knows_iff; rewrite (proj1 Hks7_mr); lia. }
          split.
          { intros _; split; [unfold slot_writer_happens_before; apply vc_happens_after_iff; eapply Nat.le_trans; [|apply (proj2 (Hvc7_ge (env_role rp)))]; unfold cvc_r, vc_set; rewrite Nat.eqb_refl; lia|].
            split; [unfold knows_writer, role_env, st7; cbn [es_n_roles es_slots upd_role]; rewrite Z1, (Hsl_r6 x Ein); cbn [sl_writer]; rewrite Nat.eqb_refl, Henv7;
                    cbn [find fst snd]; rewrite Nat.eqb_refl; apply knows_iff; rewrite (proj1 Hks7_mr); lia|intros _; split; [reflexivity|unfold knows_readers, st7; cbn [es_slots upd_role]; rewrite (Hsl_r6 x Ein); reflexivity]]. }
          split; [intros []|split; [intros []|intros []]].
        - assert (Hnir : ~ In x (pcr_raw_slots rp s)) by (intro H0; apply nat_in_list_true_iff in H0; congruence).
          rewrite (Hsl_nr6 x Hnir); destruct (Hsl_s x Hx) as (_ & _ & H0 & Hsucc & Heq_s).
          split; [apply Hown_s_none; exact Hx|split; [intros Hv _; contradiction|]].
          split.
          { intros _; destruct q as [|q'] eqn:Eq.
            - destruct (H0 eq_refl) as (Sw & _ & Sr & _);
              split; [unfold slot_writer_happens_before; rewrite Sw; reflexivity|split; [unfold knows_writer, st7; cbn [es_slots upd_role]; rewrite (Hsl_nr6 x Hnir), Sw; reflexivity|intros _; split; [unfold slot_readers_happen_before; rewrite Sr; reflexivity|unfold knows_readers, st7; cbn [es_slots upd_role]; rewrite (Hsl_nr6 x Hnir), Sr; reflexivity]]].
            - destruct (Hsucc q' eq_refl) as [_ Hsw]; unfold stage_written_know in Hsw; rewrite Ecm_rp in Hsw;
              destruct Hsw as (we & pf & cvc & Sw & Hpxx & Hcv & Hwe & _);
              destruct (Heq_s eq_refl) as (Hrd_e & _ & Hwr_e); specialize (Hwr_e eq_refl q' eq_refl); rewrite Sw, Hpxx in Hwr_e; destruct Hwr_e as (_ & _ & Hkn_w & _);
              destruct (W13 q' eq_refl) as (cvce & Hcve & Hcvce_le); destruct (Hcv_e q' cvc ltac:(lia) Hcv) as (cvce' & Hcve' & Hcv_le);
              assert (Ecvce : cvce' = cvce) by congruence; subst cvce'.
              split; [unfold slot_writer_happens_before; rewrite Sw; apply vc_happens_after_iff; eapply Nat.le_trans; [exact Hwe|eapply Nat.le_trans; [apply Hcv_le|eapply Nat.le_trans; [apply Hcvce_le|apply (proj1 (Hvc7_ge (prod_role rp)))]]]|].
              split; [unfold knows_writer, role_env, st7; cbn [es_n_roles es_slots upd_role]; rewrite Z1, (Hsl_nr6 x Hnir), Sw, (proj2 (Nat.eqb_neq (prod_role rp) (n_roles rp)) ltac:(unfold prod_role, n_roles; lia));
                      apply knows_iff; apply knows_iff in Hkn_w; eapply Nat.le_trans; [exact Hkn_w|eapply Nat.le_trans; [apply (proj2 (Hks2_ld (FAcc (prod_role rp))))|apply (proj1 (proj2 (Hks7_al (FAcc (prod_role rp)))))]]|].
              intros _; split.
              + unfold slot_readers_happen_before; apply forallb_forall; intros [rr re] Hin; destruct (Hrd_e rr re Hin) as (_ & _ & _ & cvce2 & Hcve2 & Hre);
                replace (S q' - 1) with q' in Hcve2 by lia; assert (cvce2 = cvce) by congruence; subst cvce2;
                apply vc_happens_after_iff; eapply Nat.le_trans; [exact Hre|eapply Nat.le_trans; [apply Hcvce_le|apply (proj1 (Hvc7_ge rr))]].
              + unfold knows_readers, st7; cbn [es_slots upd_role]; rewrite (Hsl_nr6 x Hnir); apply forallb_forall; intros [rr re] Hin; destruct (Hrd_e rr re Hin) as (_ & _ & Hkn & _);
                cbn [fst snd]; apply knows_iff; apply knows_iff in Hkn; eapply Nat.le_trans; [exact Hkn|eapply Nat.le_trans; [apply (proj2 (Hks2_ld (FAcc rr)))|apply (proj1 (proj2 (Hks7_al (FAcc rr))))]]. }
          split; [intros []|split; [intros []|intros []]]. }
      (* Step 9c: ActFenceProxyAsync (prod_role rp) false *)
      set (afp := ActFenceProxyAsync (prod_role rp) false).
      assert (Hwf_fp : act_wf st8 afp = true)
        by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, afp; rewrite C1, C3, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hpr_lt).
      assert (Huf8_clr : unfenced_clear (prod_role rp) (es_unfenced st8) = []).
      { destruct (unfenced_clear (prod_role rp) (es_unfenced st8)) as [|[r0 x0] tl] eqn:Euc; [reflexivity|].
        assert (Hin : In (r0, x0) (unfenced_clear (prod_role rp) (es_unfenced st8))) by (rewrite Euc; left; reflexivity).
        apply unfenced_clear_in in Hin as [Hin Hne]; destruct (C8 r0 x0 Hin); contradiction. }
      set (st9 := set_unfenced (fence_proxy_fold (prod_role rp) st8) []).
      destruct (fence_proxy_fold_meta (prod_role rp) st8) as (FP1 & FP2 & FP3 & FP4 & FP5 & _ & FP7 & FP8 & _).
      assert (Hs9 : epoch_step st8 afp = Some st9).
      { rewrite epoch_step_unfold_wf by exact Hwf_fp; unfold afp; cbn [epoch_step_core]; rewrite Huf8_clr; reflexivity. }
      set (ks9 := teach st8 st9 ks8 afp).
      set (p9 := set_prog p8 (prod_role rp) (ActMbarArrive (prod_role rp) (m_full s) 1 false ::
                   ppc_post ch ++ prod_chunks_from rp P (S g) ++ role_tail_full rp P (prod_role rp))).
      assert (Hk9 : ksched st8 ks8 p8 [(afp, act_phase st8 afp)] st9 ks9 p9)
        by (eapply ksched_one; [eapply ReadyRole; [exact Hp8r|reflexivity]|exact Hs9|reflexivity]).
      assert (Hsl9_s : forall x, In x (pcr_stage_slots rp s) ->
        sl_owner (es_slots st9 x) = OwnerNone /\ sl_proxy (es_slots st9 x) = VisBoth /\ sl_readers (es_slots st9 x) = [] /\
        exists we, sl_writer (es_slots st9 x) = Some (prod_role rp, we) /\ we <= own_epoch st8 (prod_role rp)).
      { intros x Hx; destruct (C17 x Hx) as (O8 & P8 & R8 & [we [Sw8 Hwe8]]);
        assert (Hxlt : x < es_n_slots st8) by (rewrite C2; exact (proj1 (Forall_forall _ _) Hs_bd x Hx));
        unfold own_epoch in Hwe8;
        unfold st9; cbn [es_slots set_unfenced]; rewrite fence_proxy_fold_slot, (proj2 (Nat.ltb_lt _ _) Hxlt); cbv zeta; rewrite P8, Sw8, Nat.eqb_refl, (proj2 (vc_happens_after_iff _ _ _) Hwe8);
        cbn [sl_owner sl_proxy sl_readers sl_writer]; repeat split; try assumption; exists we; split; [reflexivity|exact Hwe8]. }
      assert (Hsl9_oth : forall x, ~ In x (pcr_stage_slots rp s) -> es_slots st9 x = es_slots st x).
      { intros x Hni; unfold st9; cbn [es_slots set_unfenced]; rewrite fence_proxy_fold_slot; cbv zeta;
        rewrite C16 by exact Hni; unfold st7; cbn [es_slots upd_role];
        assert (Hnir : ~ In x (pcr_raw_slots rp s)) by (intro Hin; apply Hni; apply (proj1 (Forall_forall _ _) Hraw_sub); exact Hin);
        rewrite (Hsl_nr6 x Hnir); destruct (x <? es_n_slots st8); [|reflexivity];
        destruct (sl_proxy (es_slots st x)) eqn:Epx; try reflexivity; exfalso; exact (Hpx x Epx). }
      set (pf9 := S (kn_fence ks (prod_role rp))).
      assert (Hfn8 : kn_fence ks8 = kn_fence ks) by (rewrite C20; unfold ks7, awr; cbn [teach set_kn kn_fence]; rewrite Z12, Hks4_eq; reflexivity).
      assert (Hfn9_p : kn_fence ks9 (prod_role rp) = pf9) by (unfold ks9, afp, pf9; cbn [teach set_fence fence_reads kn_fence]; rewrite upd_same, Hfn8; reflexivity).
      assert (Hfn9_o : forall r0, r0 <> prod_role rp -> kn_fence ks9 r0 = kn_fence ks r0)
        by (intros r0 Hr0; unfold ks9, afp; cbn [teach set_fence fence_reads kn_fence]; rewrite upd_other by exact Hr0; rewrite Hfn8; reflexivity).
      assert (Hpx9_s : forall x, In x (pcr_stage_slots rp s) -> kn_px ks9 x = Some (prod_role rp, pf9)).
      { intros x Hx; unfold ks9, afp, pf9; cbn [teach set_fence fence_reads kn_px];
        destruct (C17 x Hx) as (_ & P8 & _); destruct (Hsl9_s x Hx) as (_ & P9 & _); rewrite P8, P9, Hfn8; reflexivity. }
      assert (Hpx9_oth : forall x, ~ In x (pcr_stage_slots rp s) -> kn_px ks9 x = kn_px ks x).
      { intros x Hni; unfold ks9, afp; cbn [teach set_fence fence_reads kn_px];
        assert (Hnir : ~ In x (pcr_raw_slots rp s)) by (intro Hin; apply Hni; apply (proj1 (Forall_forall _ _) Hraw_sub); exact Hin);
        rewrite C16 by exact Hni; unfold st7; cbn [es_slots upd_role]; rewrite (Hsl_nr6 x Hnir);
        destruct (sl_proxy (es_slots st x)) eqn:Epx; [|exfalso; exact (Hpx x Epx)| |]; rewrite C24; unfold ks7, awr; cbn [teach set_kn kn_px]; rewrite Z12, Hks4_eq; reflexivity. }
      assert (Hrf9_oth : forall x, ~ In x (pcr_stage_slots rp s) -> kn_rf ks9 x = kn_rf ks x).
      { intros x Hni; unfold ks9, afp; cbn [teach set_fence fence_reads kn_rf];
        destruct (existsb (fun e => (fst e =? prod_role rp) && (snd e =? x)) (es_unfenced st8)) eqn:Ee;
        [apply existsb_exists in Ee as [[r1 x1] [Hin Hcond]]; cbn [fst snd] in Hcond; apply andb_prop in Hcond as [_ Hx1]; apply Nat.eqb_eq in Hx1; subst x1; destruct (C8 r1 x Hin); contradiction
        |rewrite C26; unfold ks7, awr; cbn [teach set_kn kn_rf]; rewrite Z12, Hks4_eq; reflexivity]. }
      assert (Hrf9_s : forall x f0 n0, In x (pcr_stage_slots rp s) -> In (f0, n0) (kn_rf ks9 x) ->
        In (f0, n0) (kn_rf ks x) \/ (f0 = FFence (prod_role rp) /\ n0 <= pf9)).
      { intros x f0 n0 Hx Hin; unfold ks9, afp in Hin; cbn [teach set_fence fence_reads kn_rf] in Hin;
        assert (Hrf8 : kn_rf ks8 x = kn_rf ks x) by (rewrite C26; unfold ks7, awr; cbn [teach set_kn kn_rf]; rewrite Z12, Hks4_eq; reflexivity);
        rewrite Hrf8 in Hin; destruct (existsb (fun e => (fst e =? prod_role rp) && (snd e =? x)) (es_unfenced st8)) eqn:Ee; [|left; exact Hin];
        apply learn_in_iff in Hin as [[-> Hle]|Hin]; [|left; exact Hin];
        right; split; [reflexivity|pose proof (kbound_count_le _ _ (FFence (prod_role rp)) (proj2 (proj2 C27) x)) as Hbk; cbn [cur_bound] in Hbk; rewrite Hrf8, Hfn8 in Hbk; rewrite Hfn8 in Hle; unfold pf9; lia]. }
      (* Step 10c: ActMbarArrive (prod_role rp) (m_full s) 1 false — completes m_full s! *)
      set (aaf := ActMbarArrive (prod_role rp) (m_full s) 1 false).
      assert (Hwf_af : act_wf st9 aaf = true)
        by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, aaf, st9; cbn [es_n_roles es_role_threads set_unfenced]; rewrite FP1, FP3, C1, C3, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hpr_lt).
      assert (Hmb9 : es_mbars st9 = es_mbars st6) by (unfold st9; cbn [es_mbars set_unfenced]; rewrite FP5; exact C4).
      assert (Embf9 : es_mbars st9 (m_full s) = Some mbf).
      { rewrite Hmb9, Z9, T8 by (unfold m_full, m_raw; lia); unfold st4; cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq (m_full s) (m_raw rp s)) ltac:(unfold m_full, m_raw; lia)), M5, W5; exact Embf. }
      assert (Hth_p9 : es_role_threads st9 (prod_role rp) = pcr_prod_threads rp)
        by (unfold st9; cbn [es_role_threads set_unfenced]; rewrite FP3, C3; unfold pc_threads, prod_role; rewrite Nat.ltb_irrefl; reflexivity).
      assert (Hvis_f9 : mbar_visible_to (rs_vc (es_roles st9 (prod_role rp))) (prod_role rp) mbf = true).
      { unfold mbar_visible_to; rewrite Ffi, Fir; destruct (prod_role rp =? pcr_init_role rp); [reflexivity|].
        cbn [andb]; apply vc_happens_after_iff; unfold st9; cbn [es_roles set_unfenced]; rewrite FP4;
        eapply Nat.le_trans; [apply (proj1 (Hiv_s (prod_role rp) Hpr_lt))|eapply Nat.le_trans; [apply W9|eapply Nat.le_trans; [apply (proj1 (Hvc7_ge (pcr_init_role rp)))|apply C10]]]. }
      assert (Fia_p : mb_init_arrivals mbf = pcr_prod_threads rp) by (rewrite Fia; unfold m_full_arrivals; rewrite Ecm_rp; reflexivity).
      assert (Henv8 : es_roles st8 (env_role rp) = set_role_vc (es_roles st (env_role rp)) (vc_inc (env_role rp) (rs_vc (es_roles st (env_role rp))))).
      { rewrite C9 by (unfold env_role, prod_role, n_roles; lia); unfold st7; cbn [es_roles upd_role];
        rewrite (proj2 (Nat.eqb_neq (env_role rp) (prod_role rp)) (Nat.neq_sym _ _ Hpr_ne_env)), Z6, Henv_pre; reflexivity. }
      set (env_e2 := S env_e1).
      set (cvc_f := vc_set (env_role rp) env_e2 (vc_join (mb_phase_vc mbf) (rs_vc (es_roles st8 (prod_role rp))))).
      set (mbf10 := mk_mbar_record (mb_init_arrivals mbf) (mb_init_role mbf) (mb_init_vc mbf) (mb_fenced_init mbf)
                      (S q) 0 0 0 0 vc_empty [] (fun ph => if ph =? q then Some cvc_f else mb_completed_vcs mbf ph)).
      set (st10 := upd_mbar (upd_role st9 (env_role rp) (set_role_vc (es_roles st8 (env_role rp)) (vc_inc (env_role rp) (rs_vc (es_roles st8 (env_role rp)))))) (m_full s) mbf10).
      assert (Hs10 : epoch_step st9 aaf = Some st10).
      { rewrite epoch_step_unfold_wf by exact Hwf_af; unfold aaf; cbn [epoch_step_core];
        rewrite Embf9, Hth_p9, Nat.mul_1_r, (proj2 (Nat.eqb_neq (pcr_prod_threads rp) 0) ltac:(pose proof (pcr_Hprod_pos rp Hwf); lia)), Hvis_f9, Far, Fia_p, Nat.add_0_l, Nat.leb_refl; cbn [negb andb].
        unfold mbar_maybe_complete; cbv zeta; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas mb_phase_slots];
        rewrite Nat.eqb_refl, Ftx, Fcm, Fis; cbn [Nat.eqb andb]; cbv iota; rewrite Fps; cbn [fold_left].
        unfold role_env; assert (Hnr9 : es_n_roles st9 = n_roles rp) by (unfold st9; cbn [es_n_roles set_unfenced]; rewrite FP1; exact C1); rewrite Hnr9; fold (env_role rp).
        assert (Henv_r9 : es_roles st9 (env_role rp) = es_roles st8 (env_role rp)) by (unfold st9; cbn [es_roles set_unfenced]; rewrite FP4; reflexivity).
        rewrite Henv_r9; assert (Henv_e2 : S (rs_vc (es_roles st8 (env_role rp)) (env_role rp)) = env_e2)
          by (rewrite Henv8; cbn [rs_vc set_role_vc]; rewrite vc_inc_same; reflexivity).
        assert (Hro9p : es_roles st9 (prod_role rp) = es_roles st8 (prod_role rp)) by (unfold st9; cbn [es_roles set_unfenced]; rewrite FP4; reflexivity).
        unfold st10, mbf10, cvc_f, vc_inc; rewrite Fph, Fia_p, Henv_e2, Hro9p; reflexivity. }
      assert (Hks9_fa : count_of (kn_all ks9 (prod_role rp)) (FPhase (m_full s)) = q).
      { assert (Eka9 : kn_all ks9 (prod_role rp) = kn_all ks8 (prod_role rp)) by reflexivity.
        rewrite Eka9; pose proof (kbound_count_le _ _ (FPhase (m_full s)) (proj1 (proj1 C27 (prod_role rp)))) as Hle;
        cbn [cur_bound] in Hle; unfold phase_of in Hle; rewrite C4 in Hle; unfold st7 in Hle; cbn [es_mbars upd_role] in Hle; rewrite <- Hmb9, Embf9, Fph in Hle;
        pose proof (proj1 (C19 (FPhase (m_full s)))); pose proof (proj1 (proj2 (Hks7_al (FPhase (m_full s))))); lia. }
      assert (Hnm_af : needs_met st9 ks9 aaf = true).
      { unfold aaf; cbn [needs_met].
        assert (Hkm : knows_mbar ks9 (kn_all ks9 (prod_role rp)) (m_full s) = true).
        { eapply knows_mbar_mono; [|intros f; eapply Nat.le_trans; [apply (proj1 (Hks7_al f))|apply (proj1 (C19 f))]|apply (proj1 (proj1 (Hmik (prod_role rp) Hpr_lt) s Hs))];
          unfold ks9, afp; cbn [teach set_fence fence_reads kn_init]; rewrite C25; unfold ks7, awr; cbn [teach set_kn kn_init]; rewrite Z12, Hks4_eq; reflexivity. }
        rewrite Hkm; unfold phase_of; rewrite Embf9, Fph, Hks9_fa, Nat.eqb_refl; reflexivity. }
      set (ks10 := teach st9 st10 ks9 aaf).
      set (p10 := set_prog p9 (prod_role rp) (ppc_post ch ++ prod_chunks_from rp P (S g) ++ role_tail_full rp P (prod_role rp))).
      assert (Hk10 : ksched st9 ks9 p9 [(aaf, act_phase st9 aaf)] st10 ks10 p10)
        by (eapply ksched_one; [eapply ReadyRole; [unfold p9, set_prog; rewrite Nat.eqb_refl; reflexivity|reflexivity]|exact Hs10|exact Hnm_af]).
      set (rgp9 := learn (FAcc (prod_role rp)) (own_epoch st8 (prod_role rp)) (learn (FFence (prod_role rp)) pf9 (kn_lead ks8 (prod_role rp)))).
      assert (Hks10_eq : ks10 = mk_kstate (kn_all ks8) (kn_lead ks8) (kn_fence ks9)
                                  (upd (upd (kn_now ks6) (m_full s) (know_join rgp9 (kn_now ks (m_full s)))) (m_full s) [])
                                  (upd (kn_done ks6) (m_full s) (learn (FPhase (m_full s)) (S q) (know_join rgp9 (kn_now ks (m_full s)))))
                                  ((env_e2, (m_full s, S q)) :: kn_env ks6)
                                  (kn_px ks9) (kn_init ks) (kn_rf ks9)).
      { unfold ks10, aaf; cbn [teach]; unfold close_phase, phase_of; rewrite Embf9;
        assert (Embf10 : es_mbars st10 (m_full s) = Some mbf10) by (unfold st10; cbn [es_mbars upd_mbar upd_role]; rewrite Nat.eqb_refl; reflexivity);
        rewrite Embf10, Fph; unfold mbf10; cbn [mb_phase]; rewrite (proj2 (Nat.eqb_neq q (S q)) ltac:(lia));
        assert (Hnw9 : kn_now ks9 = kn_now ks6) by (unfold ks9, afp; cbn [teach set_fence fence_reads kn_now]; rewrite C21; reflexivity);
        assert (Hdn9 : kn_done ks9 = kn_done ks6) by (unfold ks9, afp; cbn [teach set_fence fence_reads kn_done]; rewrite C22; reflexivity);
        assert (Henv9 : kn_env ks9 = kn_env ks6) by (unfold ks9, afp; cbn [teach set_fence fence_reads kn_env]; rewrite C23; reflexivity);
        assert (Hki9 : kn_init ks9 = kn_init ks) by (unfold ks9, afp; cbn [teach set_fence fence_reads kn_init]; rewrite C25; unfold ks7, awr; cbn; rewrite Z12, Hks4_eq; reflexivity);
        assert (Hnw6_f : kn_now ks6 (m_full s) = kn_now ks (m_full s)) by (rewrite Z12, Hks4_eq; cbn [kn_now set_kn]; rewrite !upd_other by (unfold m_full, m_raw; lia); reflexivity);
        assert (Hrg9 : role_gives st9 ks9 (prod_role rp) = rgp9) by (unfold role_gives, rgp9, own_epoch, st9; cbn [es_roles set_unfenced]; rewrite FP4, Hfn9_p; reflexivity);
        assert (Henv10 : own_epoch st10 (role_env st10) = env_e2).
        { unfold own_epoch, role_env, st10, st9; cbn [es_n_roles es_roles upd_mbar upd_role set_unfenced]; rewrite FP1, C1; fold (env_role rp); rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc];
          rewrite Henv8; cbn [rs_vc set_role_vc]; rewrite !vc_inc_same; reflexivity. }
        cbn [set_kn kn_all kn_lead kn_fence kn_now kn_done kn_env kn_px kn_init kn_rf];
        rewrite Hnw9, Hdn9, Henv9, Hki9, Hrg9, upd_same, Hnw6_f, Henv10; reflexivity. }
      (* Step 11c: ppc_post *)
      destruct (ksched_sc_list (prod_role rp) (ppc_post ch) st10 ks10 p10 (prod_chunks_from rp P (S g) ++ role_tail_full rp P (prod_role rp))
                  ltac:(unfold st10, st9; cbn [es_n_roles upd_mbar upd_role set_unfenced]; rewrite FP1; exact C1)
                  ltac:(unfold st10, st9; cbn [es_role_threads upd_mbar upd_role set_unfenced]; rewrite FP3; exact C3)
                  Hpr_lt Hpost_sc ltac:(unfold p10, set_prog; rewrite Nat.eqb_refl; reflexivity)
                  ltac:(intros rg _; unfold st10, st9; cbn [es_roles upd_mbar upd_role set_unfenced]; rewrite (proj2 (Nat.eqb_neq (prod_role rp) (env_role rp)) Hpr_ne_env), FP4; apply reg_in_flight_nil; assumption))
        as (tr11 & st11 & p11 & Hk11 & Hp11r & Hp11o & U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & U9 & _ & U6s & Ubq11).
      exists (tr1 ++ [(aw, act_phase st1 aw)] ++ tr3 ++ [(ae, act_phase st3 ae)] ++ tr5 ++ tr6 ++ [(awr, act_phase st6 awr)] ++ tr8 ++ [(afp, act_phase st8 afp)] ++ [(aaf, act_phase st9 aaf)] ++ tr11), st11, ks10, p11.
      split; [eapply ksched_trans; [exact Hk1|eapply ksched_trans; [exact Hk2|eapply ksched_trans; [exact Hk3|eapply ksched_trans; [exact Hk4|eapply ksched_trans; [exact Hk5|eapply ksched_trans; [exact Hk6|eapply ksched_trans; [exact Hk7|eapply ksched_trans; [exact Hk8|eapply ksched_trans; [exact Hk9|eapply ksched_trans; [exact Hk10|exact Hk11]]]]]]]]]]|].
      (* Verify cons_loop_inv g 0 st11 ks10 p11 *)
      assert (Hro11 : forall r0, r0 <> prod_role rp -> r0 <> env_role rp -> es_roles st11 r0 = es_roles st r0).
      { intros r0 Hr1 Hr2; rewrite U9 by exact Hr1; unfold st10, st9; cbn [es_roles upd_mbar upd_role set_unfenced]; rewrite (proj2 (Nat.eqb_neq r0 (env_role rp)) Hr2), FP4, C9 by exact Hr1;
        unfold st7; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq r0 (prod_role rp)) Hr1), Z7, T7 by assumption;
        unfold st4; cbn [es_roles upd_mbar]; rewrite M9, W8 by exact Hr1; reflexivity. }
      assert (Henv11_e : rs_vc (es_roles st11 (env_role rp)) (env_role rp) = env_e2).
      { rewrite U9 by (unfold env_role, prod_role, n_roles; lia); unfold st10; cbn [es_roles upd_mbar upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc];
        rewrite Henv8; cbn [rs_vc set_role_vc]; rewrite !vc_inc_same; reflexivity. }
      assert (Hvc11_mono : forall r0 q0, rs_vc (es_roles st r0) q0 <= rs_vc (es_roles st11 r0) q0).
      { intros r0 q0; destruct (Nat.eq_dec r0 (env_role rp)) as [->|Hne1].
        - rewrite U9 by (unfold env_role, prod_role, n_roles; lia); unfold st10; cbn [es_roles upd_mbar upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc];
          rewrite Henv8; cbn [rs_vc set_role_vc]; destruct (Nat.eq_dec q0 (env_role rp)) as [->|Hne2]; [rewrite !vc_inc_same; lia|rewrite !vc_inc_other by exact Hne2; lia].
        - destruct (Nat.eq_dec r0 (prod_role rp)) as [->|Hne2].
          + destruct (U8 (prod_role rp)) as [V1 _]; rewrite V1; unfold st10, st9; cbn [es_roles upd_mbar upd_role set_unfenced]; rewrite (proj2 (Nat.eqb_neq (prod_role rp) (env_role rp)) Hpr_ne_env), FP4;
            eapply Nat.le_trans; [apply W9|eapply Nat.le_trans; [apply (proj1 (Hvc7_ge q0))|apply C10]].
          + rewrite Hro11 by assumption; lia. }
      assert (Hmb11_oth : forall m0, m0 <> m_full s -> m0 <> m_raw rp s -> es_mbars st11 m0 = es_mbars st m0).
      { intros m0 Hm1 Hm2; rewrite U5; unfold st10; cbn [es_mbars upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq m0 (m_full s)) Hm1), Hmb9, Z9, T8 by exact Hm2;
        unfold st4; cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq m0 (m_raw rp s)) Hm2), M5, W5; reflexivity. }
      assert (Hmb11_f : es_mbars st11 (m_full s) = Some mbf10) by (rewrite U5; unfold st10; cbn [es_mbars upd_mbar upd_role]; rewrite Nat.eqb_refl; reflexivity).
      assert (Hmb11_r : es_mbars st11 (m_raw rp s) = Some mbr6).
      { rewrite U5; unfold st10; cbn [es_mbars upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq (m_raw rp s) (m_full s)) ltac:(unfold m_raw, m_full; lia)), Hmb9; exact Embr6. }
      assert (Hcb11 : forall f, cur_bound st8 ks8 f <= cur_bound st11 ks10 f).
      { apply cur_bound_mono.
        - intros r0; unfold own_epoch; destruct (Nat.eq_dec r0 (env_role rp)) as [->|Hne1].
          + rewrite Henv11_e, Henv8; cbn [rs_vc set_role_vc]; rewrite vc_inc_same; unfold env_e2, env_e1; lia.
          + destruct (U8 r0) as [V _]; rewrite V; unfold st10, st9; cbn [es_roles upd_mbar upd_role set_unfenced]; rewrite (proj2 (Nat.eqb_neq r0 (env_role rp)) Hne1), FP4; lia.
        - intros r0; rewrite Hks10_eq; cbn [kn_fence]; destruct (Nat.eq_dec r0 (prod_role rp)) as [->|Hne]; [rewrite Hfn9_p, Hfn8; unfold pf9; lia|rewrite Hfn9_o, Hfn8 by exact Hne; lia].
        - intros m0; unfold phase_of; destruct (Nat.eq_dec m0 (m_full s)) as [->|Hne].
          + rewrite Hmb11_f, C4; unfold st7; cbn [es_mbars upd_role]; rewrite Hmb9 in Embf9; rewrite Embf9; unfold mbf10; cbn [mb_phase]; rewrite Fph; lia.
          + rewrite U5; unfold st10; cbn [es_mbars upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq m0 (m_full s)) Hne), Hmb9, C4; unfold st7; cbn [es_mbars upd_role]; lia. }
      assert (Hkb11 : ks_bounded st11 ks10).
      { destruct C27 as (Ba & Bm & Br).
        assert (Hrg_kb : kbound (cur_bound st11 ks10) rgp9).
        { unfold rgp9; apply kbound_learn; [apply kbound_learn; [eapply kbound_mono; [exact Hcb11|apply (proj2 (Ba _))]|cbn [cur_bound]; rewrite Hks10_eq; cbn [kn_fence]; rewrite Hfn9_p; lia]
          |cbn [cur_bound]; unfold own_epoch; destruct (U8 (prod_role rp)) as [V _]; rewrite V; unfold st10, st9; cbn [es_roles upd_mbar upd_role set_unfenced]; rewrite (proj2 (Nat.eqb_neq (prod_role rp) (env_role rp)) Hpr_ne_env), FP4; lia]. }
        split; [intros r0; assert (Eka : kn_all ks10 r0 = kn_all ks8 r0) by (rewrite Hks10_eq; reflexivity); assert (Ekl : kn_lead ks10 r0 = kn_lead ks8 r0) by (rewrite Hks10_eq; reflexivity); rewrite Eka, Ekl; destruct (Ba r0); split; eapply kbound_mono; [exact Hcb11|assumption|exact Hcb11|assumption]|].
        split.
        - intros m0; destruct (Nat.eq_dec m0 (m_full s)) as [->|Hne].
          + assert (Enw : kn_now ks10 (m_full s) = []) by (rewrite Hks10_eq; cbn [kn_now]; rewrite upd_same; reflexivity);
            assert (Edn : kn_done ks10 (m_full s) = learn (FPhase (m_full s)) (S q) (know_join rgp9 (kn_now ks (m_full s)))) by (rewrite Hks10_eq; cbn [kn_done]; rewrite upd_same; reflexivity);
            rewrite Enw, Edn; split; [apply kbound_nil|apply kbound_learn; [apply kbound_join; [exact Hrg_kb|eapply kbound_mono; [exact Hcb11|]; assert (Hnw8f : kn_now ks8 (m_full s) = kn_now ks (m_full s)) by (rewrite C21; unfold ks7, awr; cbn [teach set_kn kn_now]; rewrite Z12, Hks4_eq; cbn [kn_now set_kn]; rewrite !upd_other by (unfold m_full, m_raw; lia); reflexivity); rewrite <- Hnw8f; apply (proj1 (Bm _))]
              |cbn [cur_bound]; unfold phase_of; rewrite Hmb11_f; unfold mbf10; cbn [mb_phase]; lia]].
          + assert (Enw : kn_now ks10 m0 = kn_now ks8 m0) by (rewrite Hks10_eq; cbn [kn_now]; rewrite !upd_other by exact Hne; rewrite C21; unfold ks7, awr; reflexivity);
            assert (Edn : kn_done ks10 m0 = kn_done ks8 m0) by (rewrite Hks10_eq; cbn [kn_done]; rewrite upd_other by exact Hne; rewrite C22; unfold ks7, awr; reflexivity);
            rewrite Enw, Edn; destruct (Bm m0); split; eapply kbound_mono; [exact Hcb11|assumption|exact Hcb11|assumption].
        - intros x0; assert (Erf10 : kn_rf ks10 x0 = kn_rf ks9 x0) by (rewrite Hks10_eq; reflexivity); rewrite Erf10;
          destruct (nat_in_list x0 (pcr_stage_slots rp s)) eqn:Ein.
          + apply nat_in_list_true_iff in Ein; intros f0 n0 Hin; destruct (Hrf9_s x0 f0 n0 Ein Hin) as [Hold|[-> Hle]].
            * assert (Hrf8 : kn_rf ks8 x0 = kn_rf ks x0) by (rewrite C26; unfold ks7, awr; cbn [teach set_kn kn_rf]; rewrite Z12, Hks4_eq; reflexivity);
              eapply Nat.le_trans; [apply (Br x0 f0 n0 ltac:(rewrite Hrf8; exact Hold))|apply Hcb11].
            * cbn [cur_bound]; rewrite Hks10_eq; cbn [kn_fence]; rewrite Hfn9_p; exact Hle.
          + rewrite Hrf9_oth by (intro H0; apply nat_in_list_true_iff in H0; congruence);
            assert (Hrf8 : kn_rf ks8 x0 = kn_rf ks x0) by (rewrite C26; unfold ks7, awr; cbn [teach set_kn kn_rf]; rewrite Z12, Hks4_eq; reflexivity);
            rewrite <- Hrf8; eapply kbound_mono; [exact Hcb11|apply Br]. }
      assert (Hp11_oth : forall r0, r0 <> prod_role rp -> p11 r0 = p r0).
      { intros r0 Hr0; rewrite Hp11o by exact Hr0; unfold p10, p9, set_prog; rewrite !(proj2 (Nat.eqb_neq r0 (prod_role rp)) Hr0), Hp8o by exact Hr0;
        unfold p7, set_prog; rewrite (proj2 (Nat.eqb_neq r0 (prod_role rp)) Hr0), Hp5o by exact Hr0;
        unfold p4, set_prog; rewrite (proj2 (Nat.eqb_neq r0 (prod_role rp)) Hr0), Hp3o by exact Hr0;
        unfold p2, set_prog; rewrite (proj2 (Nat.eqb_neq r0 (prod_role rp)) Hr0), Hp1o by exact Hr0; reflexivity. }
      assert (Hka11_o : forall r0, r0 <> prod_role rp -> kn_all ks10 r0 = kn_all ks r0 /\ kn_lead ks10 r0 = kn_lead ks r0).
      { intros r0 Hr0; rewrite Hks10_eq; cbn [kn_all kn_lead]; destruct (C18 r0 Hr0) as [A1 A2]; rewrite A1, A2;
        unfold ks7, awr; cbn [teach set_kn kn_all kn_lead]; rewrite !upd_other by exact Hr0; rewrite Z12, Hks4_eq; unfold ks2, aw; cbn [teach set_kn kn_all kn_lead]; rewrite upd_other by exact Hr0; split; reflexivity. }
      assert (Hsy11 : exists pref, es_syncs st11 = pref ++ es_syncs st).
      { exists pref8; rewrite U6s; unfold st10, st9; cbn [es_syncs upd_mbar upd_role set_unfenced]; rewrite FP8, C7; unfold st7; cbn [es_syncs upd_role]; rewrite Z6s, T6s; unfold st4; cbn [es_syncs upd_mbar]; rewrite M6s, W6s; reflexivity. }
      assert (Hbr11_oth : forall b, b <> prod_bar rp -> es_bars st11 b = es_bars st b).
      { intros b Hb; rewrite U6; unfold st10, st9; cbn [es_bars upd_mbar upd_role set_unfenced]; rewrite FP7, C5 by exact Hb; unfold st7; cbn [es_bars upd_role]; rewrite Z4, T4; unfold st4; cbn [es_bars upd_mbar]; rewrite M6, W6; reflexivity. }
      unfold cons_loop_inv; fold s q has_p prev.
      split; [exact Hg|split; [lia|split; [rewrite U1; unfold st10, st9; cbn [es_n_roles upd_mbar upd_role set_unfenced]; rewrite FP1; exact C1|split; [rewrite U2; unfold st10, st9; cbn [es_n_slots upd_mbar upd_role set_unfenced]; rewrite FP2; exact C2|split; [rewrite U3; unfold st10, st9; cbn [es_role_threads upd_mbar upd_role set_unfenced]; rewrite FP3; exact C3|]]]]].
      split.
      { split; [rewrite Hbr11_oth by (unfold prod_bar; lia); exact Hbr0|].
        split; [intro Ec; rewrite U6; unfold st10, st9; cbn [es_bars upd_mbar upd_role set_unfenced]; rewrite FP7; exact (C6 Ec)|].
        split; [destruct (Ubq11 (prod_role rp)) as [B1 _]; rewrite B1; unfold st10, st9; cbn [es_roles upd_mbar upd_role set_unfenced]; rewrite (proj2 (Nat.eqb_neq (prod_role rp) (env_role rp)) Hpr_ne_env), FP4, C14; unfold st7; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_bulk_queue set_role_vc]; rewrite Z7, Tb5_1 by exact Hpr_ne_env; unfold st4; cbn [es_roles upd_mbar]; congruence|].
        split; [destruct (Ubq11 (prod_role rp)) as [_ B2]; rewrite B2; unfold st10, st9; cbn [es_roles upd_mbar upd_role set_unfenced]; rewrite (proj2 (Nat.eqb_neq (prod_role rp) (env_role rp)) Hpr_ne_env), FP4, C15; unfold st7; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_bulk_pending set_role_vc]; rewrite Z7, Tb5_2 by exact Hpr_ne_env; unfold st4; cbn [es_roles upd_mbar]; congruence|].
        split; [intros c Hc; lia|].
        intros c _ Hc; destruct (Henv_ne_c c Hc) as [Hne1 Hne2];
        apply (cons_priv_know_frame g g st st11 ks ks10 c ltac:(lia) (Hcpk c Hc)).
        - intros vs Ev; rewrite U4; unfold st10; cbn [es_slots upd_mbar upd_role]; apply Hsl9_oth; exact (proj1 (proj2 (pcr_Hvote_ok rp Hwf c vs Hc Ev)) s Hs).
        - intros x Hx; rewrite U4; unfold st10; cbn [es_slots upd_mbar upd_role]; apply Hsl9_oth; exact (proj1 (proj2 (proj2 (pcr_Hbulk_ok rp Hwf c Hc)) x Hx) s Hs).
        - apply Hbr11_oth; unfold cons_bar, prod_bar; lia.
        - rewrite Hro11 by assumption; reflexivity.
        - rewrite Hro11 by assumption; reflexivity.
        - rewrite Hro11 by assumption; lia.
        - rewrite (proj1 (Hka11_o c Hne2)); lia.
        - exact Hsy11. }
      split; [rewrite U7; reflexivity|].
      split; [intros x; rewrite U4; unfold st10; cbn [es_slots upd_mbar upd_role]; destruct (nat_in_list x (pcr_stage_slots rp s)) eqn:Ein; [apply nat_in_list_true_iff in Ein; destruct (Hsl9_s x Ein) as (_ & P9 & _); rewrite P9; discriminate|rewrite Hsl9_oth by (intro H0; apply nat_in_list_true_iff in H0; congruence); apply Hpx]|].
      split; [exact Hkb11|].
      split. { intros r0 f0; destruct (Nat.eq_dec r0 (prod_role rp)) as [->|Hne]; [rewrite Hks10_eq; cbn [kn_all kn_lead]; exact (proj2 (proj2 (C19 f0)))|destruct (Hka11_o r0 Hne) as [A1 A2]; rewrite A1, A2; apply Hall_le]. }
      split.
      { intros x0 f0 n0 Hin; rewrite Hks10_eq in Hin |- *; cbn [kn_rf kn_fence] in Hin |- *; rewrite Ecm_rp.
        destruct (nat_in_list x0 (pcr_stage_slots rp s)) eqn:Ein.
        - apply nat_in_list_true_iff in Ein; destruct (Hrf9_s x0 f0 n0 Ein Hin) as [Hold|[-> Hle]].
          + destruct (Hrf_gl x0 f0 n0 Hold) as (r0 & -> & Hr0 & Hle); exists r0; split; [reflexivity|split; [exact Hr0|destruct (Nat.eq_dec r0 (prod_role rp)) as [->|Hne]; [rewrite Hfn9_p; unfold pf9; lia|rewrite Hfn9_o by exact Hne; exact Hle]]].
          + exists (prod_role rp); split; [reflexivity|split; [right; split; [exact eq_refl|reflexivity]|rewrite Hfn9_p; exact Hle]].
        - rewrite Hrf9_oth in Hin by (intro H0; apply nat_in_list_true_iff in H0; congruence);
          destruct (Hrf_gl x0 f0 n0 Hin) as (r0 & -> & Hr0 & Hle); exists r0; split; [reflexivity|split; [exact Hr0|destruct (Nat.eq_dec r0 (prod_role rp)) as [->|Hne]; [rewrite Hfn9_p; unfold pf9; lia|rewrite Hfn9_o by exact Hne; exact Hle]]]. }
      split; [intros r0 Hr0; rewrite Hp11_oth by (unfold prod_role, n_roles in *; lia); apply Hphi; exact Hr0|].
      split; [exact Hp11r|split; [intros c Hc; lia|split; [intros c _ Hc; rewrite Hp11_oth by (apply (Henv_ne_c c Hc)); apply Hpcons; exact Hc|]]].
      split.
      { destruct (U8 (prod_role rp)) as (_ & A1 & A2 & A3); rewrite A1, A2, A3; unfold st10, st9; cbn [es_roles upd_mbar upd_role set_unfenced];
        rewrite (proj2 (Nat.eqb_neq (prod_role rp) (env_role rp)) Hpr_ne_env), FP4, C11, C12, C13; unfold st7; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_pending_smem set_role_vc];
        rewrite Z7, Tq5_2 by exact Hpr_ne_env; unfold st4; cbn [es_roles upd_mbar]; repeat split; congruence. }
      split; [intros c Hc; lia|].
      split; [intros c _ Hc; destruct (Henv_ne_c c Hc) as [Hne1 Hne2]; rewrite Hro11 by assumption; destruct (Hcq c Hc) as (C1c & C2c & C3c); rewrite (proj2 (Nat.ltb_lt g (pcp_total P)) Hg) in C3c; cbn [andb] in C3c; fold has_p prev in C3c; repeat split; assumption|].
      split; [intros s0 Hs0; rewrite Hks10_eq; cbn [kn_init]; rewrite Ecm_rp; apply Hkinit; exact Hs0|].
      split.
      { intros r0 Hr0; split;
          [apply (mbar_init_known_mono ks ks10 (kn_all ks r0) (kn_all ks10 r0)); [intros s0 Hs0; rewrite Hks10_eq; cbn [kn_init]; repeat split|intros f; destruct (Nat.eq_dec r0 (prod_role rp)) as [->|Hne]; [rewrite Hks10_eq; cbn [kn_all]; eapply Nat.le_trans; [apply (proj1 (Hks7_al f))|apply (proj1 (C19 f))]|rewrite (proj1 (Hka11_o r0 Hne)); lia]|apply (proj1 (Hmik r0 Hr0))]
          |apply (mbar_init_known_mono ks ks10 (kn_lead ks r0) (kn_lead ks10 r0)); [intros s0 Hs0; rewrite Hks10_eq; cbn [kn_init]; repeat split|intros f; destruct (Nat.eq_dec r0 (prod_role rp)) as [->|Hne]; [rewrite Hks10_eq; cbn [kn_lead]; eapply Nat.le_trans; [apply (proj1 (Hks2_ld f))|eapply Nat.le_trans; [apply (proj1 (proj2 (Hks7_al f)))|eapply Nat.le_trans; [apply (proj2 (proj2 (Hks7_al f)))|apply (proj1 (proj2 (C19 f)))]]]|rewrite (proj2 (Hka11_o r0 Hne)); lia]|apply (proj2 (Hmik r0 Hr0))]]. }
      split; [intros m Hm; destruct (Hm s Hs) as (A & _ & B); rewrite Hmb11_oth by (exact A || exact (B Ecm_rp)); apply Hmnon; exact Hm|].
      split.
      { rewrite Hks10_eq; cbn [kn_done]; rewrite upd_same, count_of_learn_same;
        pose proof (kbound_count_le _ _ (FPhase (m_full s)) (proj2 (proj1 (proj2 Hkb11) (m_full s)))) as Hle;
        rewrite Hks10_eq in Hle; cbn [kn_done cur_bound] in Hle; rewrite upd_same, count_of_learn_same in Hle;
        unfold phase_of in Hle; rewrite Hmb11_f in Hle; unfold mbf10 in Hle; cbn [mb_phase] in Hle; lia. }
      split.
      { rewrite Hks10_eq; cbn [kn_done]; rewrite upd_same, count_of_learn_other by (intro H0; injection H0; unfold m_full, m_empty; lia);
        eapply Nat.le_trans; [|apply count_of_join_ge_l]; unfold rgp9; rewrite count_of_learn_other by discriminate; rewrite count_of_learn_other by discriminate;
        eapply Nat.le_trans; [exact Hks2_e|eapply Nat.le_trans; [apply (proj1 (proj2 (Hks7_al _)))|eapply Nat.le_trans; [apply (proj2 (proj2 (Hks7_al _)))|apply (proj1 (proj2 (C19 _)))]]]. }
      (* Per-stage check for converter mode *)
      intros s0 Hs0; cbv zeta.
      destruct (Nat.eq_dec s0 s) as [->|Hsne].
      + (* Stage s0 = s *)
        rewrite Hfp'_s, Hep_s, Hep'_s, Hpart_s.
        eexists mbf10, mbe.
        split; [exact Hmb11_f|split; [rewrite Hmb11_oth by (unfold m_full, m_empty, m_raw; lia); exact Embe|]].
        unfold mbf10; cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_slots mb_completed_vcs].
        split; [exact Fia|split; [exact Fir|split; [exact Ffi|split; [exact Eia|split; [exact Eir|split; [exact Efi|]]]]]].
        split; [intros r0 Hr0; destruct (Hiv_s r0 Hr0) as [I1 I2]; split; eapply Nat.le_trans; [exact I1|apply Hvc11_mono|exact I2|apply Hvc11_mono]|].
        split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]]].
        split. { intros ph Hph; destruct (Nat.eqb_spec ph q) as [->|Hne]; [eexists; reflexivity|apply Hfcv; lia]. }
        split. { intros ph cvc Hcv; destruct (Nat.eqb_spec ph q) as [->|Hne]; [injection Hcv as <-; unfold cvc_f, vc_set; rewrite Nat.eqb_refl, Henv11_e; lia|eapply Nat.le_trans; [apply (Hfenv ph cvc Hcv)|apply Hvc11_mono]]. }
        split.
        { split; [rewrite Hks10_eq; cbn [kn_lead]; replace (S q - 1) with q by lia;
                  eapply Nat.le_trans; [exact Hks2_e|eapply Nat.le_trans; [apply (proj1 (proj2 (Hks7_al _)))|eapply Nat.le_trans; [apply (proj2 (proj2 (Hks7_al _)))|apply (proj1 (proj2 (C19 _)))]]]|].
          intros _; exists mbr6; split; [exact Hmb11_r|].
          unfold mbr6; cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_slots mb_completed_vcs].
          rewrite Q1, Q2, Q3, Q4, Q5, Q11, Rph.
          split; [exact Ria|split; [exact Rir|split; [exact Rfi|]]].
          split; [intros r0 Hr0; eapply Nat.le_trans; [apply (Hiv_r r0 Hr0)|apply Hvc11_mono]|].
          split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]]].
          split; [intros ph Hph; destruct (Nat.eqb_spec ph q) as [->|Hne]; [eexists; reflexivity|apply Hrcv; lia]|].
          split; [intros ph cvc Hcv; destruct (Nat.eqb_spec ph q) as [->|Hne]; [injection Hcv as <-; unfold cvc_r, vc_set; rewrite Nat.eqb_refl, Henv11_e; unfold env_e2; lia|eapply Nat.le_trans; [apply (Hrenv ph cvc Hcv)|apply Hvc11_mono]]|].
          pose proof (kbound_count_le _ _ (FPhase (m_raw rp s)) (proj2 (proj1 Hkb11 (prod_role rp)))) as Hle;
          cbn [cur_bound] in Hle; unfold phase_of in Hle; rewrite Hmb11_r in Hle; unfold mbr6 in Hle; cbn [mb_phase] in Hle; rewrite Q5, Rph in Hle;
          rewrite Hks10_eq in Hle |- *; cbn [kn_all kn_lead] in Hle |- *;
          pose proof (proj1 Hks7_mr); pose proof (proj1 (C19 (FPhase (m_raw rp s)))); pose proof (proj2 (proj2 (C19 (FPhase (m_raw rp s))))); lia. }
        split. { intros c Hc; rewrite Nat.eqb_refl; cbn [negb]; replace (c <? 0) with false by (symmetry; apply Nat.ltb_ge; lia); cbn [orb];
                 destruct (Hcl_s c Hc) as [C1c C2c]; rewrite (proj1 (Hka11_o c (proj2 (Henv_ne_c c Hc)))); split; [exact C1c|split; [exact C2c|]];
                 intros ph cvc Hph Hcv q0; rewrite (proj2 (Nat.eqb_neq ph q) ltac:(lia)) in Hcv;
                 eapply Nat.le_trans; [apply (Hcv_c c ph cvc Hc Hph Hcv q0)|apply Hvc11_mono]. }
        split; [exact Etx|split; [exact Eis|split; [exact Ecm|split; [exact Eps|]]]].
        split.
        { assert (Hdn_e : kn_done ks10 (m_empty rp s) = kn_done ks (m_empty rp s))
            by (rewrite Hks10_eq; cbn [kn_done]; rewrite upd_other by (unfold m_full, m_empty; lia); rewrite Z12, Hks4_eq; cbn [kn_done set_kn]; rewrite upd_other by (unfold m_empty, m_raw; lia); reflexivity).
          destruct (pcp_drain P g);
            [split; [exact Eph|split; [rewrite Nat.mul_0_r; exact Ear|split; [exact Hecv|split; [intros Hq0; rewrite Hdn_e; apply Hed_s; exact Hq0|split; [intros ph cvc Hph Hcv; rewrite (proj2 (Nat.eqb_neq ph q) ltac:(lia)) in Hcv; apply Hcv_e; assumption|intros; lia]]]]]|
             split; [exact Eph|split; [exact Ear|split; [exact Hecv|split; [intros Hq0; rewrite Hdn_e; apply Hed_s; exact Hq0|intros ph cvc Hph Hcv; rewrite (proj2 (Nat.eqb_neq ph q) ltac:(lia)) in Hcv; apply Hcv_e; assumption]]]]]. }
        intros x Hx; rewrite U4; unfold st10; cbn [es_slots upd_mbar upd_role]; destruct (Hsl9_s x Hx) as (O9 & P9 & R9 & [we [Sw9 Hwe9]]).
        split; [unfold owner_eq_wgmma; rewrite O9; intros c Hc; destruct (Henv_ne_c c Hc); rewrite Hro11 by assumption; destruct (Hsl_s x Hx) as [Hown _]; rewrite (Hown_s_none x Hx) in Hown; apply Hown; exact Hc|].
        split; [rewrite R9; intros rr re []|split; [discriminate|]].
        split.
        { intros ph0 Hph0; injection Hph0 as ->; unfold stage_written_know; rewrite Ecm_rp, U4; unfold st10; cbn [es_slots upd_mbar upd_role];
          split; [exact P9|exists we, pf9, cvc_f; split; [exact Sw9|split; [rewrite Hks10_eq; cbn [kn_px]; exact (Hpx9_s x Hx)|split; [unfold mbf10; cbn [mb_completed_vcs]; rewrite Nat.eqb_refl; reflexivity|]]]].
          split; [unfold cvc_f, vc_set; rewrite (proj2 (Nat.eqb_neq (prod_role rp) (env_role rp)) Hpr_ne_env); unfold own_epoch in Hwe9; eapply Nat.le_trans; [exact Hwe9|apply vc_join_ge_r]|].
          split; [rewrite Hks10_eq; cbn [kn_done]; rewrite upd_same, count_of_learn_other by discriminate; eapply Nat.le_trans; [|apply count_of_join_ge_l]; unfold rgp9; rewrite count_of_learn_same; lia|].
          split; [rewrite Hks10_eq; cbn [kn_done]; rewrite upd_same, count_of_learn_other by discriminate; eapply Nat.le_trans; [|apply count_of_join_ge_l]; unfold rgp9; rewrite count_of_learn_other by discriminate; rewrite count_of_learn_same; lia|].
          split.
          - intros n0 Hin; rewrite Hks10_eq in Hin |- *; cbn [kn_rf kn_done] in Hin |- *; rewrite upd_same, count_of_learn_other by discriminate;
            eapply Nat.le_trans; [|apply count_of_join_ge_l]; unfold rgp9; rewrite count_of_learn_other by discriminate; rewrite count_of_learn_same;
            destruct (Hrf9_s x (FFence (prod_role rp)) n0 Hx Hin) as [Hold|[_ Hle]]; [|lia];
            destruct (Hrf_gl x (FFence (prod_role rp)) n0 Hold) as (r0 & Heq & _ & Hle); injection Heq as <-; unfold pf9; lia.
          - intros c Hc Hlt; rewrite (proj1 (Hka11_o c (proj2 (Henv_ne_c c Hc)))) in Hlt; destruct (Hcl_s c Hc) as [Hcf _]; lia. }
        destruct (pcp_drain P g).
        * split; [rewrite R9; intros rr re []|split].
          -- intros f0 n0 Hin; rewrite Hks10_eq in Hin; cbn [kn_rf] in Hin; rewrite Ecm_rp;
             destruct (Hrf9_s x f0 n0 Hx Hin) as [Hold|[-> _]];
             [destruct (Hrf_gl x f0 n0 Hold) as (r0 & -> & [Hr0|[Ec ->]] & _); [exists r0; split; [reflexivity|left; split; [exact Hr0|lia]]|exists (prod_role rp); split; [reflexivity|right; split; [exact Ec|split; [reflexivity|lia]]]]
             |exists (prod_role rp); split; [reflexivity|right; split; [exact eq_refl|split; [reflexivity|lia]]]].
          -- intros _ Hgt; lia.
        * intros Hcontra; lia.
      + (* Stage s0 <> s *)
        destruct (Hstg s0 Hs0) as (mbf0 & mbe0 & Embf0 & Embe0 & Fia0 & Fir0 & Ffi0 & Eia0 & Eir0 & Efi0 & Hiv0 &
                                   Fph0 & Far0 & Ftx0 & Fis0 & Fcm0 & Fps0 &
                                   Eph0 & Ear0 & Etx0 & Eis0 & Ecm0 & Eps0 &
                                   Hfcv0 & Hfenv0 & Hecv0 & [Hpl0 Hraw0] & Hed0 & Hcl0 & Hcv_c0 & Hcv_e0 & Hsl0).
        assert (Hfp'0 : full_ph_at (S g) s0 = full_ph_at g s0) by (rewrite full_ph_step by exact Hs0; fold s; rewrite (proj2 (Nat.eqb_neq s0 s) Hsne); reflexivity).
        assert (Hpart0 : adv_empty g s0 && (0 <? pcr_n_cons rp) = adv_empty g s0) by (rewrite (proj2 (Nat.ltb_lt 0 (pcr_n_cons rp)) ltac:(lia)), andb_true_r; reflexivity).
        assert (Hdn_f0 : kn_done ks10 (m_full s0) = kn_done ks (m_full s0))
          by (rewrite Hks10_eq; cbn [kn_done]; rewrite upd_other by (unfold m_full; lia); rewrite Z12, Hks4_eq; cbn [kn_done set_kn]; rewrite upd_other by (unfold m_full, m_raw; lia); reflexivity).
        assert (Hdn_e0 : kn_done ks10 (m_empty rp s0) = kn_done ks (m_empty rp s0))
          by (rewrite Hks10_eq; cbn [kn_done]; rewrite upd_other by (unfold m_full, m_empty; lia); rewrite Z12, Hks4_eq; cbn [kn_done set_kn]; rewrite upd_other by (unfold m_empty, m_raw; lia); reflexivity).
        rewrite Hfp'0, Hpart0; eexists mbf0, mbe0.
        split; [rewrite Hmb11_oth by (unfold m_full, m_raw; lia); exact Embf0|split; [rewrite Hmb11_oth by (unfold m_full, m_empty, m_raw; lia); exact Embe0|]].
        split; [exact Fia0|split; [exact Fir0|split; [exact Ffi0|split; [exact Eia0|split; [exact Eir0|split; [exact Efi0|]]]]]].
        split; [intros r0 Hr0; destruct (Hiv0 r0 Hr0) as [Iv1 Iv2]; split; eapply Nat.le_trans; [exact Iv1|apply Hvc11_mono|exact Iv2|apply Hvc11_mono]|].
        split; [exact Fph0|split; [exact Far0|split; [exact Ftx0|split; [exact Fis0|split; [exact Fcm0|split; [exact Fps0|]]]]]].
        split; [exact Hfcv0|split; [intros ph cvc Hcv; eapply Nat.le_trans; [apply (Hfenv0 ph cvc Hcv)|apply Hvc11_mono]|]].
        split.
        { split; [rewrite Hks10_eq; cbn [kn_lead]; eapply Nat.le_trans; [exact Hpl0|eapply Nat.le_trans; [apply (proj1 (Hks2_ld _))|eapply Nat.le_trans; [apply (proj1 (proj2 (Hks7_al _)))|eapply Nat.le_trans; [apply (proj2 (proj2 (Hks7_al _)))|apply (proj1 (proj2 (C19 _)))]]]]|].
          intros _; destruct (Hraw0 Ecm_rp) as (mbr0 & Embr0 & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
          exists mbr0; split; [rewrite Hmb11_oth by (unfold m_full, m_raw; lia); exact Embr0|].
          split; [exact A1|split; [exact A2|split; [exact A3|split; [intros r0 Hr0; eapply Nat.le_trans; [apply (A4 r0 Hr0)|apply Hvc11_mono]|]]]].
          split; [exact A5|split; [exact A6|split; [exact A7|split; [exact A8|split; [exact A9|split; [exact A10|split; [exact A11|split; [intros ph cvc Hcv; eapply Nat.le_trans; [apply (A12 ph cvc Hcv)|apply Hvc11_mono]|]]]]]]]].
          pose proof (kbound_count_le _ _ (FPhase (m_raw rp s0)) (proj2 (proj1 Hkb11 (prod_role rp)))) as Hle;
          cbn [cur_bound] in Hle; unfold phase_of in Hle; rewrite Hmb11_oth, Embr0, A5 in Hle by (unfold m_full, m_raw; lia);
          rewrite Hks10_eq in Hle |- *; cbn [kn_all kn_lead] in Hle |- *;
          pose proof (proj1 (Hks7_al (FPhase (m_raw rp s0)))); pose proof (proj1 (C19 (FPhase (m_raw rp s0)))); pose proof (proj2 (proj2 (C19 (FPhase (m_raw rp s0))))); lia. }
        split. { intros c Hc; rewrite (proj2 (Nat.eqb_neq s0 s) Hsne); cbn [negb]; rewrite orb_true_r;
                 destruct (Hcl0 c Hc) as [C1c C2c]; rewrite (proj1 (Hka11_o c (proj2 (Henv_ne_c c Hc)))); split; [exact C1c|split; [exact C2c|]];
                 intros ph cvc Hph Hcv q0; eapply Nat.le_trans; [apply (Hcv_c0 c ph cvc Hc Hph Hcv q0)|apply Hvc11_mono]. }
        split; [exact Etx0|split; [exact Eis0|split; [exact Ecm0|split; [exact Eps0|]]]].
        split.
        { destruct (adv_empty g s0) eqn:Eadv;
            [split; [exact Eph0|split; [rewrite Nat.mul_0_r; exact Ear0|split; [exact Hecv0|split; [intros H0; rewrite Hdn_e0; apply Hed0; exact H0|split; [exact Hcv_e0|intros; lia]]]]]|
             rewrite empty_ph_step, Eadv by exact Hs0;
             split; [exact Eph0|split; [exact Ear0|split; [exact Hecv0|split; [intros H0; rewrite Hdn_e0; apply Hed0; exact H0|exact Hcv_e0]]]]]. }
        intros x Hx; assert (Hnin_s : ~ In x (pcr_stage_slots rp s)) by (intro Hin; exact (pcr_Hslots_disj rp Hwf s0 s x Hs0 Hs Hsne Hx Hin)).
        assert (Hsl11_x : es_slots st11 x = es_slots st x) by (rewrite U4; unfold st10; cbn [es_slots upd_mbar upd_role]; apply Hsl9_oth; exact Hnin_s).
        assert (Hrf11_x : kn_rf ks10 x = kn_rf ks x) by (rewrite Hks10_eq; cbn [kn_rf]; apply Hrf9_oth; exact Hnin_s).
        assert (Hpx11_x : kn_px ks10 x = kn_px ks x) by (rewrite Hks10_eq; cbn [kn_px]; apply Hpx9_oth; exact Hnin_s).
        rewrite Hsl11_x; destruct (Hsl0 x Hx) as (S1 & S2 & S3 & S4 & S5).
        split; [eapply owner_eq_wgmma_ext; [|exact S1]; intros c Hc; destruct (Henv_ne_c c Hc); rewrite Hro11 by assumption; reflexivity|].
        split; [intros rr re Hin; destruct (S2 rr re Hin) as [H1 H2]; split; [exact H1|eapply Nat.le_trans; [exact H2|apply Hvc11_mono]]|].
        split; [intros Hf0; rewrite Hrf11_x; apply S3; exact Hf0|].
        split.
        { intros ph0 Hph0; unfold stage_written_know in *; rewrite Ecm_rp, Hsl11_x, Hpx11_x, Hdn_f0, Hrf11_x;
          specialize (S4 ph0 Hph0); rewrite Ecm_rp in S4; destruct S4 as (P0 & we & pf & cvc & Sw & Hpxx & Hcv & Hwe & Hdfw & Hdff & Hrf0 & Hcl_w);
          split; [exact P0|exists we, pf, cvc; split; [exact Sw|split; [exact Hpxx|split; [exact Hcv|split; [exact Hwe|split; [exact Hdfw|split; [exact Hdff|split; [exact Hrf0|intros c0 Hc0 Hlt; rewrite (proj1 (Hka11_o c0 (proj2 (Henv_ne_c c0 Hc0)))) in Hlt |- *; apply Hcl_w; assumption]]]]]]]]. }
        destruct (adv_empty g s0) eqn:Eadv.
        * split; [intros rr re Hin Hlt; lia|split; [intros f0 n0 Hin; rewrite Hrf11_x in Hin; rewrite Ecm_rp; destruct (Hrf_gl x f0 n0 Hin) as (r0 & -> & [Hr0|[Ec ->]] & _); [exists r0; split; [reflexivity|left; split; [exact Hr0|lia]]|exists (prod_role rp); split; [reflexivity|right; split; [exact Ec|split; [reflexivity|lia]]]]|intros _ Hgt; lia]].
        * rewrite empty_ph_step, Eadv by exact Hs0; intros Heq; rewrite Ecm_rp, Hrf11_x, Hpx11_x, Hdn_e0; apply S5; exact Heq.
    - (* ========== DIRECT TMA MODE: pcr_conv_mode rp = false ========== *)
      assert (Emtma : m_tma = m_full s) by reflexivity.
      assert (Etsl : tma_slots = pcr_stage_slots rp s) by reflexivity.
      assert (Ect : conv_tail = []) by reflexivity.
      rewrite Etsl in Htma_map; unfold rest3 in Hp3r; rewrite Emtma, Etsl, Ect in Hp3r; cbn [app] in Hp3r.
      assert (Fia1 : mb_init_arrivals mbf = 1) by (rewrite Fia; unfold m_full_arrivals; rewrite Ecm_rp; reflexivity).
      (* Step 4: ActMbarExpectTx prod (m_full s) (length stage_slots s) true *)
      set (ae := ActMbarExpectTx (prod_role rp) (m_full s) (length (pcr_stage_slots rp s)) true).
      assert (Hwf_e : act_wf st3 ae = true)
        by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, ae; rewrite M1, M3, W1, W3, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hpr_lt).
      assert (Hvis_f : mbar_visible_to (rs_vc (es_roles st3 (prod_role rp))) (prod_role rp) mbf = true).
      { unfold mbar_visible_to; rewrite Ffi, Fir; destruct (prod_role rp =? pcr_init_role rp); [reflexivity|].
        cbn [andb]; apply vc_happens_after_iff; rewrite Ev3; eapply Nat.le_trans; [apply (proj1 (Hiv_s (prod_role rp) Hpr_lt))|apply W9]. }
      set (mbf_e := mk_mbar_record (mb_init_arrivals mbf) (mb_init_role mbf) (mb_init_vc mbf) (mb_fenced_init mbf)
                      (mb_phase mbf) 1 (length (pcr_stage_slots rp s)) 0 0
                      (vc_join (mb_phase_vc mbf) (rs_vc (es_roles st3 (prod_role rp)))) (mb_phase_slots mbf) (mb_completed_vcs mbf)).
      set (st4 := upd_mbar st3 (m_full s) mbf_e).
      assert (Hs4 : epoch_step st3 ae = Some st4).
      { rewrite epoch_step_unfold_wf by exact Hwf_e; unfold ae; cbn [epoch_step_core]; rewrite M5, W5, Embf, Hvis_f, Far, Fia1, Ftx, Fis, Fcm; cbn [Nat.add Nat.leb Nat.eqb andb].
        unfold mbar_maybe_complete; cbv zeta.
        assert (Hcond : ((1 =? 1) && (length (pcr_stage_slots rp s) =? 0) && (0 =? 0)) = false)
          by (rewrite (proj2 (Nat.eqb_neq (length (pcr_stage_slots rp s)) 0) ltac:(lia)); reflexivity).
        cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas]; rewrite Hcond; cbv iota; unfold st4, mbf_e; rewrite Fia1; reflexivity. }
      assert (Hnm_e : needs_met st3 ks2 ae = true).
      { unfold ae; cbn [needs_met];
        assert (Hkmf : knows_mbar ks2 (kn_lead ks2 (prod_role rp)) (m_full s) = true)
          by (eapply knows_mbar_mono; [reflexivity|intros f; apply (proj1 (Hks2_ld f))|apply (proj1 (proj2 (Hmik (prod_role rp) Hpr_lt) s Hs))]).
        rewrite Hkmf; unfold phase_of; rewrite M5, W5, Embf, Fph, Hks2_f, Nat.eqb_refl; reflexivity. }
      set (ks4 := teach st3 st4 ks2 ae).
      set (p4 := set_prog p3 (prod_role rp) (flat_map (fun pr => fst pr ++ [ActMbarTmaIssue (prod_role rp) (m_full s) [snd pr]]) (ppc_tma ch) ++
                    ppc_post ch ++ prod_chunks_from rp P (S g) ++ role_tail_full rp P (prod_role rp))).
      assert (Hk4 : ksched st3 ks2 p3 [(ae, act_phase st3 ae)] st4 ks4 p4)
        by (eapply ksched_one; [eapply ReadyRole; [exact Hp3r|reflexivity]|exact Hs4|exact Hnm_e]).
      assert (Hks4_eq : ks4 = set_kn ks2 (kn_all ks2) (kn_lead ks2) (upd (kn_now ks2) (m_full s) (know_join (kn_lead ks2 (prod_role rp)) (kn_now ks2 (m_full s))))).
      { unfold ks4, ae; cbn [teach]; unfold close_phase, phase_of; rewrite M5, W5, Embf; unfold st4; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; cbn [mb_phase]; rewrite Nat.eqb_refl; reflexivity. }
      (* Step 5: ppc_tma via ksched_prod_tma_list *)
      assert (Hkmf4 : knows_mbar ks4 (kn_lead ks4 (prod_role rp)) (m_full s) = true)
        by (rewrite Hks4_eq; cbn; eapply knows_mbar_mono; [reflexivity|intros f; apply (proj1 (Hks2_ld f))|apply (proj1 (proj2 (Hmik (prod_role rp) Hpr_lt) s Hs))]).
      destruct (ksched_prod_tma_list s (m_full s) (ppc_tma ch) st4 ks4 p4 (ppc_post ch ++ prod_chunks_from rp P (S g) ++ role_tail_full rp P (prod_role rp)) mbf_e Hs
                  ltac:(unfold st4; cbn; congruence) ltac:(unfold st4; cbn; congruence) ltac:(unfold st4; cbn; congruence)
                  ltac:(unfold st4; cbn; congruence) ltac:(intros x0; unfold st4; cbn [es_slots upd_mbar]; rewrite M4, W4; apply Hpx)
                  ltac:(unfold st4; cbn; congruence) ltac:(unfold st4; cbn; congruence)
                  ltac:(unfold st4; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; reflexivity)
                  Ffi ltac:(unfold st4, mbf_e; cbn [es_roles upd_mbar mb_init_vc mb_init_role]; rewrite Ev3, Fir; eapply Nat.le_trans; [apply (proj1 (Hiv_s (prod_role rp) Hpr_lt))|apply W9])
                  Hkmf4 ltac:(rewrite Hks4_eq; unfold mbf_e; cbn [set_kn kn_lead mb_phase]; rewrite Fph; exact Hks2_f)
                  ltac:(rewrite Htma_map; exact Hs_nd)
                  ltac:(apply Forall_forall; intros pr Hpr; split; [exact (proj1 (Forall_forall _ _) Htma_sc pr Hpr)|rewrite <- Htma_map; apply in_map; exact Hpr]))
        as (tr5 & st5 & p5 & Hk5 & Hp5r & Hp5o & T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & (mbf5 & Em5 & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12) & Tsl & Toth & T6s & Tbq5).
      { intros x Hx; rewrite Htma_map in Hx; destruct (Hsl_s x Hx) as (_ & _ & H0 & Hsucc & Heq_s).
        unfold st4; cbn [es_slots es_roles upd_mbar]; rewrite M4, W4, Ev3.
        split; [apply Hown_s_none; exact Hx|].
        destruct q as [|q'] eqn:Eq.
        - destruct (H0 eq_refl) as (Sw & Sp & Sr & Srf).
          split; [unfold slot_writer_happens_before; rewrite Sw; reflexivity|].
          split; [unfold slot_readers_happen_before; rewrite Sr; reflexivity|].
          split; [unfold knows_writer, st4; cbn [es_slots upd_mbar]; rewrite M4, W4, Sw; reflexivity|].
          split; [unfold knows_readers, st4; cbn [es_slots upd_mbar]; rewrite M4, W4, Sr; reflexivity|].
          split; [unfold knows_store_fence, st4; cbn [es_slots upd_mbar]; rewrite M4, W4, Sw; reflexivity|].
          unfold knows_read_fences; rewrite Hks4_eq; unfold ks2, aw; cbn [teach set_kn kn_rf]; rewrite Srf; reflexivity.
        - destruct (Hsucc q' eq_refl) as [Spx Hsw]; unfold stage_written_know in Hsw; rewrite Ecm_rp in Hsw;
          destruct Hsw as (we & cvc & Sw & Hcv & Hwe & Henv).
          destruct (Heq_s eq_refl) as (Hrd_e & Hrf_e & _).
          destruct (W13 q' eq_refl) as (cvce & Hcve & Hcvce_le).
          destruct (Hcv_e q' cvc ltac:(lia) Hcv) as (cvce' & Hcve' & Hcv_le).
          assert (Ecvce : cvce' = cvce) by congruence; subst cvce'.
          split; [unfold slot_writer_happens_before; rewrite Sw; apply vc_happens_after_iff; eapply Nat.le_trans; [exact Hwe|eapply Nat.le_trans; [apply Hcv_le|apply Hcvce_le]]|].
          split; [unfold slot_readers_happen_before; apply forallb_forall; intros [rr re] Hin; destruct (Hrd_e rr re Hin) as (_ & _ & _ & cvce2 & Hcve2 & Hre);
                  replace (S q' - 1) with q' in Hcve2 by lia; assert (cvce2 = cvce) by congruence; subst cvce2;
                  apply vc_happens_after_iff; eapply Nat.le_trans; [exact Hre|apply Hcvce_le]|].
          split; [unfold knows_writer, role_env, st4; cbn [es_n_roles es_slots upd_mbar]; rewrite M1, W1, M4, W4, Sw, Nat.eqb_refl, Hks4_eq; cbn [set_kn kn_env kn_lead];
                  assert (Henv2 : kn_env ks2 = kn_env ks) by reflexivity; rewrite Henv2, Henv; apply knows_iff; rewrite Hks2_f; lia|].
          split; [unfold knows_readers, st4; cbn [es_slots upd_mbar]; rewrite M4, W4; apply forallb_forall; intros [rr re] Hin; destruct (Hrd_e rr re Hin) as (_ & _ & Hkn & _);
                  rewrite Hks4_eq; cbn [set_kn kn_lead fst snd]; apply knows_iff; apply knows_iff in Hkn; eapply Nat.le_trans; [exact Hkn|apply (proj2 (Hks2_ld (FAcc rr)))]|].
          split; [unfold knows_store_fence, role_env, st4; cbn [es_n_roles es_slots upd_mbar]; rewrite M1, W1, M4, W4, Sw, Nat.eqb_refl; reflexivity|].
          unfold knows_read_fences; rewrite Hks4_eq; cbn [set_kn kn_lead kn_rf];
          assert (Hrf2 : kn_rf ks2 = kn_rf ks) by reflexivity; rewrite Hrf2;
          apply forallb_forall; intros [f0 n0] Hin; destruct (Hrf_e f0 n0 Hin) as [_ Hkn]; cbn [fst snd];
          apply knows_iff; apply knows_iff in Hkn; eapply Nat.le_trans; [exact Hkn|apply (proj2 (Hks2_ld f0))]. }
      { unfold p4, set_prog; rewrite Nat.eqb_refl; reflexivity. }
      (* Step 6: ppc_post *)
      destruct (ksched_sc_list (prod_role rp) (ppc_post ch) st5 ks4 p5 (prod_chunks_from rp P (S g) ++ role_tail_full rp P (prod_role rp))
                  T1 T3 Hpr_lt Hpost_sc Hp5r ltac:(intros rg _; destruct (T6 (prod_role rp)) as (_ & B1 & _ & B3); apply reg_in_flight_nil; unfold st4 in *; cbn [es_roles upd_mbar] in *; congruence))
        as (tr6 & st6 & p6 & Hk6 & Hp6r & Hp6o & U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & U9 & _ & U6s & Ubq6).
      (* Step 7: length (pcr_stage_slots rp s) steps of ActMbarTmaComplete (m_full s) *)
      unfold mbf_e in Q1, Q2, Q3, Q4, Q5, Q6, Q7, Q8, Q9, Q10, Q11, Q12;
        cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs] in Q1, Q2, Q3, Q4, Q5, Q6, Q7, Q8, Q9, Q10, Q11, Q12.
      assert (Hlen_tma : length (ppc_tma ch) = length (pcr_stage_slots rp s)) by (rewrite <- Htma_map, length_map; reflexivity).
      destruct (ksched_tma_completes (length (pcr_stage_slots rp s)) (m_full s) st6 ks4 p6 mbf5 Hs_len
                  ltac:(congruence) ltac:(congruence) ltac:(congruence) ltac:(rewrite U5; exact Em5)
                  ltac:(rewrite Q1; exact Fia1)
                  Q6 Q7 ltac:(rewrite Q8, Q9, Hlen_tma; lia))
        as (tr7 & st7 & ks7 & Hk7 & Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & Z6s).
      exists (tr1 ++ [(aw, act_phase st1 aw)] ++ tr3 ++ [(ae, act_phase st3 ae)] ++ tr5 ++ tr6 ++ tr7), st7, ks7, p6.
      split; [eapply ksched_trans; [exact Hk1|eapply ksched_trans; [exact Hk2|eapply ksched_trans; [exact Hk3|eapply ksched_trans; [exact Hk4|eapply ksched_trans; [exact Hk5|eapply ksched_trans; [exact Hk6|exact Hk7]]]]]]|].
      (* Verify cons_loop_inv g 0 st7 ks7 p6 *)
      assert (Hrole_other : forall r0, r0 <> prod_role rp -> r0 <> env_role rp -> es_roles st7 r0 = es_roles st r0).
      { intros r0 Hr1 Hr2; rewrite Z7, U9, T7 by exact Hr1 || exact Hr2; unfold st4; cbn [es_roles upd_mbar]; rewrite M9, W8 by exact Hr1; reflexivity. }
      assert (Henv_pre : es_roles st6 (env_role rp) = es_roles st (env_role rp)).
      { assert (Hne : env_role rp <> prod_role rp) by (unfold env_role, prod_role, n_roles; lia).
        rewrite U9, T7 by exact Hne; unfold st4; cbn [es_roles upd_mbar]; rewrite M9, W8 by exact Hne; reflexivity. }
      assert (Hvc_mono : forall r0 q0, rs_vc (es_roles st r0) q0 <= rs_vc (es_roles st7 r0) q0).
      { intros r0 q0; destruct (Nat.eq_dec r0 (env_role rp)) as [->|Hne1].
        - rewrite Z6, Henv_pre; cbn [rs_vc set_role_vc]; destruct (Nat.eq_dec q0 (env_role rp)) as [->|Hne2]; [rewrite vc_inc_same; lia|rewrite vc_inc_other by exact Hne2; lia].
        - destruct (Nat.eq_dec r0 (prod_role rp)) as [->|Hne2].
          + rewrite Z7 by exact Hne1; destruct (U8 (prod_role rp)) as [V1 _]; destruct (T6 (prod_role rp)) as [V2 _]; rewrite V1, V2; unfold st4; cbn [es_roles upd_mbar]; rewrite Ev3; apply W9.
          + rewrite Hrole_other by assumption; lia. }
      assert (Hown_mono : forall r0, own_epoch st r0 <= own_epoch st7 r0) by (intros r0; apply Hvc_mono).
      assert (Hks7_all : kn_all ks7 = kn_all ks) by (rewrite Z12, Hks4_eq; unfold ks2, aw; cbn; reflexivity).
      assert (Hks7_ld : kn_lead ks7 = kn_lead ks2) by (rewrite Z12, Hks4_eq; cbn; reflexivity).
      assert (Hks7_fn : kn_fence ks7 = kn_fence ks) by (rewrite Z12, Hks4_eq; unfold ks2, aw; cbn; reflexivity).
      assert (Hks7_in : kn_init ks7 = kn_init ks) by (rewrite Z12, Hks4_eq; unfold ks2, aw; cbn; reflexivity).
      assert (Hks7_rf : kn_rf ks7 = kn_rf ks) by (rewrite Z12, Hks4_eq; unfold ks2, aw; cbn; reflexivity).
      assert (Hmbar_other : forall m0, m0 <> m_full s -> es_mbars st7 m0 = es_mbars st m0).
      { intros m0 Hm0; rewrite Z9, U5, T8 by exact Hm0; unfold st4; cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq m0 (m_full s)) Hm0), M5, W5; reflexivity. }
      assert (Hph_mono : forall m0, phase_of st m0 <= phase_of st7 m0).
      { intros m0; unfold phase_of; destruct (Nat.eq_dec m0 (m_full s)) as [->|Hne]; [rewrite Embf, Z8; cbn [mb_phase]; rewrite Q5; lia|rewrite Hmbar_other by exact Hne; lia]. }
      assert (Hcb7 : forall f, cur_bound st2 ks2 f <= cur_bound st7 ks7 f).
      { apply cur_bound_mono.
        - intros r0; unfold own_epoch; destruct (Nat.eq_dec r0 (env_role rp)) as [->|Hne1].
          + rewrite Z6, Henv_pre; cbn [rs_vc set_role_vc]; rewrite vc_inc_same; rewrite W8 by (unfold env_role, prod_role, n_roles; lia); lia.
          + destruct (Nat.eq_dec r0 (prod_role rp)) as [->|Hne2].
            * rewrite Z7 by exact Hne1; destruct (U8 (prod_role rp)) as [V1 _]; destruct (T6 (prod_role rp)) as [V2 _]; rewrite V1, V2; unfold st4; cbn [es_roles upd_mbar]; rewrite Ev3; lia.
            * rewrite Hrole_other, W8 by assumption; lia.
        - intros r0; rewrite Hks7_fn; unfold ks2, aw; cbn; lia.
        - intros m0; unfold phase_of; rewrite W5; apply Hph_mono. }
      assert (Hks7_kb : ks_bounded st7 ks7).
      { destruct Hks2_kb as (Ba & Bm & Br).
        assert (Hnw : kn_now ks7 = upd (upd (kn_now ks2) (m_full s) (know_join (kn_lead ks2 (prod_role rp)) (kn_now ks2 (m_full s)))) (m_full s) [])
          by (rewrite Z12, Hks4_eq; reflexivity).
        assert (Hdn : kn_done ks7 = upd (kn_done ks2) (m_full s) (learn (FPhase (m_full s)) (S (mb_phase mbf5)) (know_join (kn_lead ks2 (prod_role rp)) (kn_now ks2 (m_full s)))))
          by (rewrite Z12, Hks4_eq; cbn [kn_done kn_now set_kn]; rewrite upd_same; reflexivity).
        split; [intros r0; rewrite Hks7_all, Hks7_ld; assert (Ea2 : kn_all ks = kn_all ks2) by reflexivity; rewrite Ea2; destruct (Ba r0); split; eapply kbound_mono; [exact Hcb7|assumption|exact Hcb7|assumption]|].
        split; [intros m0; rewrite Hnw, Hdn; split; [destruct (Nat.eq_dec m0 (m_full s)) as [->|Hne]; [rewrite upd_same; apply kbound_nil|rewrite !upd_other by exact Hne; eapply kbound_mono; [exact Hcb7|apply Bm]]
                                                    |destruct (Nat.eq_dec m0 (m_full s)) as [->|Hne]; [rewrite upd_same; apply kbound_learn; [apply kbound_join; eapply kbound_mono; [exact Hcb7|apply Ba|exact Hcb7|apply Bm]|cbn [cur_bound]; unfold phase_of; rewrite Z8; cbn [mb_phase]; lia]
                                                                                                      |rewrite upd_other by exact Hne; eapply kbound_mono; [exact Hcb7|apply Bm]]]|].
        intros x0; rewrite Hks7_rf; assert (Erf2 : kn_rf ks = kn_rf ks2) by reflexivity; rewrite Erf2; eapply kbound_mono; [exact Hcb7|apply Br]. }
      assert (Henv_e : S (rs_vc (es_roles st6 (env_role rp)) (env_role rp)) = S (rs_vc (es_roles st (env_role rp)) (env_role rp))) by (rewrite Henv_pre; reflexivity).
      assert (Henv_st7 : rs_vc (es_roles st7 (env_role rp)) (env_role rp) = S (rs_vc (es_roles st (env_role rp)) (env_role rp)))
        by (rewrite Z6, Henv_pre; cbn [rs_vc set_role_vc]; rewrite vc_inc_same; reflexivity).
      assert (Hsl_s7 : forall x, In x (pcr_stage_slots rp s) ->
        es_slots st7 x = mk_slot_record (Some (env_role rp, S (rs_vc (es_roles st (env_role rp)) (env_role rp)))) [] VisBoth OwnerNone).
      { intros x Hx; rewrite <- Henv_e; apply Z10; [rewrite Q12; right; rewrite Htma_map; exact Hx|rewrite U4, Q5; apply (proj1 (Tsl x ltac:(rewrite Htma_map; exact Hx)))]. }
      assert (Hsl_oth7 : forall x, ~ In x (pcr_stage_slots rp s) -> es_slots st7 x = es_slots st x).
      { intros x Hx; rewrite Z11; [rewrite U4, Toth by (rewrite Htma_map; exact Hx); unfold st4; cbn [es_slots upd_mbar]; rewrite M4, W4; reflexivity|].
        intro Hin; apply Q12 in Hin; rewrite Fps, Htma_map in Hin; destruct Hin as [[]|Hin]; contradiction. }
      assert (Hp6_oth : forall r0, r0 <> prod_role rp -> p6 r0 = p r0).
      { intros r0 Hr0; rewrite Hp6o, Hp5o by exact Hr0; unfold p4, set_prog; rewrite (proj2 (Nat.eqb_neq r0 (prod_role rp)) Hr0), Hp3o by exact Hr0;
        unfold p2, set_prog; rewrite (proj2 (Nat.eqb_neq r0 (prod_role rp)) Hr0), Hp1o by exact Hr0; reflexivity. }
      assert (Hbr7_eq : es_bars st7 = es_bars st) by (rewrite Z4, U6, T4; unfold st4; cbn [es_bars upd_mbar]; rewrite M6, W6; reflexivity).
      assert (Hsy7_eq : es_syncs st7 = es_syncs st) by (rewrite Z6s, U6s, T6s; unfold st4; cbn [es_syncs upd_mbar]; rewrite M6s, W6s; reflexivity).
      unfold cons_loop_inv; fold s q has_p prev.
      split; [exact Hg|split; [lia|split; [exact Z1|split; [exact Z2|split; [exact Z3|]]]]].
      split.
      { split; [rewrite Hbr7_eq; exact Hbr0|split; [intro Ec; rewrite Ecm_rp in Ec; discriminate|]].
        split; [rewrite Z7 by exact Hpr_ne_env; destruct (Ubq6 (prod_role rp)) as [B1 _]; destruct (Tbq5 (prod_role rp)) as [B2 _]; unfold st4 in B2; cbn [es_roles upd_mbar] in B2; congruence|].
        split; [rewrite Z7 by exact Hpr_ne_env; destruct (Ubq6 (prod_role rp)) as [_ B1]; destruct (Tbq5 (prod_role rp)) as [_ B2]; unfold st4 in B2; cbn [es_roles upd_mbar] in B2; congruence|].
        split; [intros c Hc; lia|].
        intros c _ Hc; destruct (Henv_ne_c c Hc) as [Hne1 Hne2];
        apply (cons_priv_know_frame g g st st7 ks ks7 c ltac:(lia) (Hcpk c Hc)).
        - intros vs Ev; apply Hsl_oth7; exact (proj1 (proj2 (pcr_Hvote_ok rp Hwf c vs Hc Ev)) s Hs).
        - intros x Hx; apply Hsl_oth7; exact (proj1 (proj2 (proj2 (pcr_Hbulk_ok rp Hwf c Hc)) x Hx) s Hs).
        - rewrite Hbr7_eq; reflexivity.
        - rewrite Hrole_other by assumption; reflexivity.
        - rewrite Hrole_other by assumption; reflexivity.
        - rewrite Hrole_other by assumption; lia.
        - rewrite Hks7_all; lia.
        - exists []; exact Hsy7_eq. }
      split; [rewrite Z5, U7, T5; reflexivity|].
      split; [intros x; destruct (nat_in_list x (pcr_stage_slots rp s)) eqn:Ein; [apply nat_in_list_true_iff in Ein; rewrite (Hsl_s7 x Ein); cbn; discriminate|rewrite Hsl_oth7 by (intro H0; apply nat_in_list_true_iff in H0; congruence); apply Hpx]|].
      split; [exact Hks7_kb|].
      split. { intros r0 f0; rewrite Hks7_all, Hks7_ld; unfold ks2, aw; cbn [teach set_kn kn_lead]; destruct (Nat.eq_dec r0 (prod_role rp)) as [->|Hne]; [rewrite upd_same; eapply Nat.le_trans; [apply Hall_le|apply count_of_join_ge_r]|rewrite upd_other by exact Hne; apply Hall_le]. }
      split; [intros x0 f0 n0 Hin; rewrite Hks7_rf in Hin; rewrite Hks7_fn, Ecm_rp; apply (Hrf_gl x0 f0 n0 Hin)|].
      split; [intros r0 Hr0; rewrite Hp6_oth by (unfold prod_role, n_roles in *; lia); apply Hphi; exact Hr0|].
      split; [exact Hp6r|split; [intros c Hc; lia|split; [intros c _ Hc; rewrite Hp6_oth by (apply (Henv_ne_c c Hc)); apply Hpcons; exact Hc|]]].
      split.
      { rewrite Z7 by exact Hpr_ne_env; destruct (U8 (prod_role rp)) as (_ & A1 & A2 & A3); destruct (T6 (prod_role rp)) as (_ & B1 & B2 & B3);
        unfold st4 in B1, B2, B3; cbn [es_roles upd_mbar] in B1, B2, B3; repeat split; congruence. }
      split; [intros c Hc; lia|].
      split.
      { intros c _ Hc; destruct (Henv_ne_c c Hc) as [Hne1 Hne2]; rewrite Hrole_other by assumption;
        destruct (Hcq c Hc) as (C1 & C2 & C3); rewrite (proj2 (Nat.ltb_lt g (pcp_total P)) Hg) in C3; cbn [andb] in C3; fold has_p prev in C3; repeat split; assumption. }
      split; [intros s0 Hs0; rewrite Hks7_in, Ecm_rp; apply Hkinit; exact Hs0|].
      split.
      { intros r0 Hr0; split; [apply (mbar_init_known_mono ks ks7 (kn_all ks r0) (kn_all ks7 r0)); [intros s0 Hs0; rewrite Hks7_in; repeat split|intros f; rewrite Hks7_all; lia|apply (proj1 (Hmik r0 Hr0))]
                             |apply (mbar_init_known_mono ks ks7 (kn_lead ks r0) (kn_lead ks7 r0)); [intros s0 Hs0; rewrite Hks7_in; repeat split|intros f; rewrite Hks7_ld; unfold ks2, aw; cbn [teach set_kn kn_lead]; destruct (Nat.eq_dec r0 (prod_role rp)) as [->|Hne]; [rewrite upd_same; apply count_of_join_ge_r|rewrite upd_other by exact Hne; lia]|apply (proj2 (Hmik r0 Hr0))]]. }
      split; [intros m Hm; rewrite Hmbar_other by (destruct (Hm s Hs) as [A _]; exact A); apply Hmnon; exact Hm|].
      split.
      { rewrite Z12, Hks4_eq; cbn [kn_done kn_now set_kn]; rewrite upd_same, count_of_learn_same; rewrite Q5, Fph;
        pose proof (kbound_count_le _ _ (FPhase (m_full s)) (proj2 (proj1 (proj2 Hks7_kb) (m_full s)))) as Hle;
        rewrite Z12, Hks4_eq in Hle; cbn [kn_done kn_now set_kn cur_bound] in Hle; rewrite upd_same, count_of_learn_same in Hle;
        unfold phase_of in Hle; rewrite Z8 in Hle; cbn [mb_phase] in Hle; rewrite Q5, Fph in Hle; lia. }
      split.
      { rewrite Z12, Hks4_eq; cbn [kn_done kn_now set_kn]; rewrite upd_same, count_of_learn_other by (intro H0; injection H0; unfold m_full, m_empty; lia);
        rewrite upd_same; eapply Nat.le_trans; [|apply count_of_join_ge_l]; exact Hks2_e. }
      (* Per-stage check for direct TMA mode *)
      intros s0 Hs0; cbv zeta.
      destruct (Nat.eq_dec s0 s) as [->|Hsne].
      + (* Stage s0 = s *)
        rewrite Hfp'_s, Hep_s, Hep'_s, Hpart_s.
        eexists _, mbe.
        split; [exact Z8|split; [rewrite Hmbar_other by (unfold m_full, m_empty; lia); exact Embe|]].
        cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_slots mb_completed_vcs].
        rewrite Q1, Q2, Q3, Q4, Q5, Q11, Fph.
        split; [exact Fia|split; [exact Fir|split; [exact Ffi|split; [exact Eia|split; [exact Eir|split; [exact Efi|]]]]]].
        split; [intros r0 Hr0; destruct (Hiv_s r0 Hr0) as [I1 I2]; split; eapply Nat.le_trans; [exact I1|apply Hvc_mono|exact I2|apply Hvc_mono]|].
        split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]]].
        split. { intros ph Hph; destruct (Nat.eqb_spec ph q) as [->|Hne]; [eexists; reflexivity|apply Hfcv; lia]. }
        split. { intros ph cvc Hcv; destruct (Nat.eqb_spec ph q) as [->|Hne]; [injection Hcv as <-; unfold vc_set; rewrite Nat.eqb_refl, Henv_st7, Henv_e; lia
                                                                            |eapply Nat.le_trans; [apply (Hfenv ph cvc Hcv)|apply Hvc_mono]]. }
        split; [split; [rewrite Hks7_ld; replace (S q - 1) with q by lia; exact Hks2_e|intro Ec; rewrite Ecm_rp in Ec; discriminate]|].
        split. { intros c Hc; rewrite Nat.eqb_refl; cbn [negb]; replace (c <? 0) with false by (symmetry; apply Nat.ltb_ge; lia); cbn [orb];
                 destruct (Hcl_s c Hc) as [C1 C2]; rewrite Hks7_all; split; [exact C1|split; [exact C2|]];
                 intros ph cvc Hph Hcv q0; rewrite (proj2 (Nat.eqb_neq ph q) ltac:(lia)) in Hcv;
                 eapply Nat.le_trans; [apply (Hcv_c c ph cvc Hc Hph Hcv q0)|apply Hvc_mono]. }
        split; [exact Etx|split; [exact Eis|split; [exact Ecm|split; [exact Eps|]]]].
        split.
        { destruct (pcp_drain P g);
            [split; [exact Eph|split; [rewrite Nat.mul_0_r; exact Ear|split; [exact Hecv|split; [intros Hq0; rewrite Z12, Hks4_eq; cbn [kn_done set_kn]; rewrite upd_other by (unfold m_full, m_empty; lia); unfold ks2, aw; cbn; apply Hed_s; exact Hq0|split; [intros ph cvc Hph Hcv; rewrite (proj2 (Nat.eqb_neq ph q) ltac:(lia)) in Hcv; apply Hcv_e; assumption|intros; lia]]]]]|
             split; [exact Eph|split; [exact Ear|split; [exact Hecv|split; [intros Hq0; rewrite Z12, Hks4_eq; cbn [kn_done set_kn]; rewrite upd_other by (unfold m_full, m_empty; lia); unfold ks2, aw; cbn; apply Hed_s; exact Hq0|intros ph cvc Hph Hcv; rewrite (proj2 (Nat.eqb_neq ph q) ltac:(lia)) in Hcv; apply Hcv_e; assumption]]]]]. }
        intros x Hx; rewrite (Hsl_s7 x Hx); cbn [sl_owner sl_writer sl_proxy sl_readers].
        split.
        { unfold owner_eq_wgmma; intros c Hc; destruct (Henv_ne_c c Hc) as [Hne1 Hne2]; rewrite Hrole_other by assumption;
          destruct (Hsl_s x Hx) as [Hown _]; rewrite (Hown_s_none x Hx) in Hown; apply Hown; exact Hc. }
        split; [intros rr re []|split; [discriminate|]].
        split.
        { intros ph0 Hph0; injection Hph0 as ->; unfold stage_written_know; rewrite Ecm_rp, (Hsl_s7 x Hx); cbn [sl_proxy sl_writer];
          split; [reflexivity|]; eexists _, _; split; [reflexivity|];
          cbn [mb_completed_vcs]; rewrite Nat.eqb_refl; split; [reflexivity|split; [unfold vc_set; rewrite Nat.eqb_refl, Henv_e; lia|]];
          rewrite Z12; cbn [kn_env find fst snd]; rewrite Q5, Fph, Henv_e, Nat.eqb_refl; reflexivity. }
        destruct (pcp_drain P g).
        * split; [intros rr re []|split; [intros f0 n0 Hin; rewrite Hks7_rf in Hin; destruct (Hrf_gl x f0 n0 Hin) as (r0 & -> & [Hr0|[Ec _]] & _); [exists r0; split; [reflexivity|left; split; [exact Hr0|lia]]|discriminate]|intro Ec; rewrite Ecm_rp in Ec; discriminate]].
        * intros Hcontra; lia.
      + (* Stage s0 <> s *)
        destruct (Hstg s0 Hs0) as (mbf0 & mbe0 & Embf0 & Embe0 & Fia0 & Fir0 & Ffi0 & Eia0 & Eir0 & Efi0 & Hiv0 &
                                   Fph0 & Far0 & Ftx0 & Fis0 & Fcm0 & Fps0 &
                                   Eph0 & Ear0 & Etx0 & Eis0 & Ecm0 & Eps0 &
                                   Hfcv0 & Hfenv0 & Hecv0 & [Hpl0 _] & Hed0 & Hcl0 & Hcv_c0 & Hcv_e0 & Hsl0).
        assert (Hfp'0 : full_ph_at (S g) s0 = full_ph_at g s0) by (rewrite full_ph_step by exact Hs0; fold s; rewrite (proj2 (Nat.eqb_neq s0 s) Hsne); reflexivity).
        assert (Hpart0 : adv_empty g s0 && (0 <? pcr_n_cons rp) = adv_empty g s0) by (rewrite (proj2 (Nat.ltb_lt 0 (pcr_n_cons rp)) ltac:(lia)), andb_true_r; reflexivity).
        assert (Hne_f : m_full s0 <> m_full s) by (unfold m_full; lia).
        assert (Hne_e : m_empty rp s0 <> m_full s) by (unfold m_full, m_empty; lia).
        rewrite Hfp'0, Hpart0.
        eexists mbf0, mbe0.
        split; [rewrite Hmbar_other by exact Hne_f; exact Embf0|split; [rewrite Hmbar_other by exact Hne_e; exact Embe0|]].
        split; [exact Fia0|split; [exact Fir0|split; [exact Ffi0|split; [exact Eia0|split; [exact Eir0|split; [exact Efi0|]]]]]].
        split; [intros r0 Hr0; destruct (Hiv0 r0 Hr0) as [Iv1 Iv2]; split; eapply Nat.le_trans; [exact Iv1|apply Hvc_mono|exact Iv2|apply Hvc_mono]|].
        split; [exact Fph0|split; [exact Far0|split; [exact Ftx0|split; [exact Fis0|split; [exact Fcm0|split; [exact Fps0|]]]]]].
        split; [exact Hfcv0|split; [intros ph cvc Hcv; eapply Nat.le_trans; [apply (Hfenv0 ph cvc Hcv)|apply Hvc_mono]|]].
        split; [split; [rewrite Hks7_ld; eapply Nat.le_trans; [exact Hpl0|apply (proj1 (Hks2_ld _))]|intro Ec; rewrite Ecm_rp in Ec; discriminate]|].
        split. { intros c Hc; rewrite (proj2 (Nat.eqb_neq s0 s) Hsne); cbn [negb]; rewrite orb_true_r;
                 destruct (Hcl0 c Hc) as [C1 C2]; rewrite Hks7_all; split; [exact C1|split; [exact C2|]];
                 intros ph cvc Hph Hcv q0; eapply Nat.le_trans; [apply (Hcv_c0 c ph cvc Hc Hph Hcv q0)|apply Hvc_mono]. }
        split; [exact Etx0|split; [exact Eis0|split; [exact Ecm0|split; [exact Eps0|]]]].
        split.
        { destruct (adv_empty g s0) eqn:Eadv;
            [split; [exact Eph0|split; [rewrite Nat.mul_0_r; exact Ear0|split; [exact Hecv0|split; [intros H0; rewrite Z12, Hks4_eq; cbn [kn_done set_kn]; rewrite upd_other by exact Hne_e; unfold ks2, aw; cbn; apply Hed0; exact H0|split; [exact Hcv_e0|intros; lia]]]]]|
             rewrite empty_ph_step, Eadv by exact Hs0;
             split; [exact Eph0|split; [exact Ear0|split; [exact Hecv0|split; [intros H0; rewrite Z12, Hks4_eq; cbn [kn_done set_kn]; rewrite upd_other by exact Hne_e; unfold ks2, aw; cbn; apply Hed0; exact H0|exact Hcv_e0]]]]]. }
        intros x Hx; assert (Hnin_s : ~ In x (pcr_stage_slots rp s)) by (intro Hin; exact (pcr_Hslots_disj rp Hwf s0 s x Hs0 Hs Hsne Hx Hin)).
        rewrite (Hsl_oth7 x Hnin_s). destruct (Hsl0 x Hx) as (S1 & S2 & S3 & S4 & S5).
        split; [eapply owner_eq_wgmma_ext; [|exact S1]; intros c Hc; destruct (Henv_ne_c c Hc); rewrite Hrole_other by assumption; reflexivity|].
        split; [intros rr re Hin; destruct (S2 rr re Hin) as [H1 H2]; split; [exact H1|eapply Nat.le_trans; [exact H2|apply Hown_mono]]|].
        split; [intros Hf0; rewrite Hks7_rf; apply S3; exact Hf0|].
        split.
        { intros ph0 Hph0; unfold stage_written_know in *; rewrite Ecm_rp, (Hsl_oth7 x Hnin_s);
          specialize (S4 ph0 Hph0); rewrite Ecm_rp in S4; destruct S4 as (Spx & we & cvc & Sw & Hcv & Hwe & Henv);
          split; [exact Spx|exists we, cvc; split; [exact Sw|split; [exact Hcv|split; [exact Hwe|]]]];
          rewrite Z12, Hks4_eq; unfold ks2, aw; cbn [kn_env find fst snd teach set_kn];
          pose proof (Hfenv0 ph0 cvc Hcv) as Hle_env; rewrite Henv_e, (proj2 (Nat.eqb_neq (S (rs_vc (es_roles st (env_role rp)) (env_role rp))) we) ltac:(lia)); exact Henv. }
        destruct (adv_empty g s0) eqn:Eadv.
        * split; [intros rr re Hin Hlt; lia|split; [intros f0 n0 Hin; rewrite Hks7_rf in Hin; destruct (Hrf_gl x f0 n0 Hin) as (r0 & -> & [Hr0|[Ec _]] & _); [exists r0; split; [reflexivity|left; split; [exact Hr0|lia]]|discriminate]|intro Ec; rewrite Ecm_rp in Ec; discriminate]].
        * rewrite empty_ph_step, Eadv by exact Hs0; intros Heq; destruct (S5 Heq) as (R1 & R2 & R3);
          split; [intros rr re Hin; destruct (R1 rr re Hin) as (A1 & A2 & A3 & A4); split; [exact A1|split; [exact A2|split; [rewrite Z12, Hks4_eq; cbn [kn_done set_kn]; rewrite upd_other by exact Hne_e; unfold ks2, aw; cbn; exact A3|exact A4]]]|
                  split; [intros f0 n0 Hin; rewrite Hks7_rf in Hin; destruct (R2 f0 n0 Hin) as [A1 A2]; split; [exact A1|rewrite Z12, Hks4_eq; cbn [kn_done set_kn]; rewrite upd_other by exact Hne_e; unfold ks2, aw; cbn; exact A2]|intro Ec; rewrite Ecm_rp in Ec; discriminate]].
  Qed.

  Lemma cons_loop_done : forall g st ks p,
    cons_loop_inv g (pcr_n_cons rp) st ks p ->
    lock_inv (S g) st ks p.
  Proof.
    intros g st ks p Hinv.
    destruct Hinv as (Hg & _ & Hnr & Hns & Hth & (Hbr0 & Hpbr & Hpbq & Hpbp & Hcpk & _) & Huf & Hpx & Hkb & Hall_le & Hrf_gl &
                      Hphi & Hpprod & Hpcons & _ & Hpq & Hcq & _ & Hkinit & Hmik & Hmnon & _ & _ & Hstg).
    unfold lock_inv.
    split; [lia|split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [split; [exact Hbr0|split; [exact Hpbr|split; [exact Hpbq|split; [exact Hpbp|exact Hcpk]]]]|split; [exact Huf|split; [exact Hpx|]]]]]]].
    split; [exact Hkb|split; [exact Hall_le|split; [exact Hrf_gl|split; [exact Hphi|split; [exact Hpprod|split; [exact Hpcons|split; [exact Hpq|]]]]]]].
    split.
    { intros c Hc; destruct (Hcq c Hc) as (C1 & C2 & C3); split; [exact C1|split; [exact C2|]].
      unfold has_prev_of; replace (S g - 1) with g by lia; cbn [Nat.eqb negb andb].
      destruct (S g <? pcp_total P) eqn:Elt; [exact C3|].
      assert (Hlast : g = pcp_total P - 1) by (apply Nat.ltb_ge in Elt; lia).
      assert (Hdr : pcp_drain P g = true) by (rewrite Hlast; apply (proj1 Hpok); lia).
      rewrite Hdr in C3; exact C3. }
    split; [exact Hkinit|split; [exact Hmik|split; [exact Hmnon|]]].
    intros s0 Hs0; destruct (Hstg s0 Hs0) as (mbf & mbe & Embf & Embe & Fia & Fir & Ffi & Eia & Eir & Efi & Hiv &
                                              Fph & Far & Ftx & Fis & Fcm & Fps & Hfcv & Hfenv & Hpl & Hcl &
                                              Etx & Eis & Ecm & Eps & Hme & Hsl).
    rewrite Nat.ltb_irrefl, andb_false_r in Hme, Hsl.
    destruct Hme as (Eph & Ear & Hecv & Hed & Hcv_e).
    exists mbf, mbe.
    split; [exact Embf|split; [exact Embe|split; [exact Fia|split; [exact Fir|split; [exact Ffi|split; [exact Eia|split; [exact Eir|split; [exact Efi|]]]]]]]].
    split; [exact Hiv|split; [exact Fph|split; [exact Far|split; [exact Ftx|split; [exact Fis|split; [exact Fcm|split; [exact Fps|]]]]]]].
    split; [exact Eph|split; [exact Ear|split; [exact Etx|split; [exact Eis|split; [exact Ecm|split; [exact Eps|]]]]]].
    split; [exact Hfcv|split; [exact Hfenv|split; [exact Hecv|split; [exact Hpl|split; [exact Hed|]]]]].
    split; [intros c Hc; destruct (Hcl c Hc) as [C1 [C2 _]]; rewrite (proj2 (Nat.ltb_lt c (pcr_n_cons rp)) Hc) in C1, C2; cbn [orb] in C1, C2; split; assumption|].
    split; [intros c ph cvc Hc Hph Hcv q0; destruct (Hcl c Hc) as [_ [_ C3]]; rewrite (proj2 (Nat.ltb_lt c (pcr_n_cons rp)) Hc) in C3; cbn [orb] in C3; apply (C3 ph cvc Hph Hcv q0)|].
    split; [exact Hcv_e|exact Hsl].
  Qed.

  (** Shared helper: consumer [c] executes [ActWgmmaWait c (length kept)] then [ActMbarArrive c (m_empty rp ts) 1 false] *)
  Lemma ksched_wait_and_arrive : forall c ts grp kept st ks p tail mbe,
    c < pcr_n_cons rp -> ts < pcr_R rp ->
    es_n_roles st = n_roles rp -> es_n_slots st = pcr_n_slots rp -> es_role_threads st = pc_threads rp ->
    rs_wgmma_queue (es_roles st c) = grp :: kept ->
    rs_wgmma_pending_smem (es_roles st c) = [] ->
    rs_wgmma_pending_regs (es_roles st c) = [] ->
    Forall (fun x => In x (pcr_stage_slots rp ts)) (wg_smem_slots grp) ->
    es_mbars st (m_empty rp ts) = Some mbe ->
    mb_init_arrivals mbe = 128 * pcr_n_cons rp ->
    mb_init_role mbe = pcr_init_role rp ->
    mb_fenced_init mbe = true ->
    mb_init_vc mbe (pcr_init_role rp) <= rs_vc (es_roles st c) (pcr_init_role rp) ->
    mb_arrived mbe = 128 * c ->
    mb_pending_tx mbe = 0 -> mb_issued_tmas mbe = 0 -> mb_completed_tmas mbe = 0 -> mb_phase_slots mbe = [] ->
    knows_mbar ks (kn_all ks c) (m_empty rp ts) = true ->
    count_of (kn_all ks c) (FPhase (m_empty rp ts)) = mb_phase mbe ->
    p c = ActWgmmaWait c (length kept) :: ActMbarArrive c (m_empty rp ts) 1 false :: tail ->
    exists tr st2 ks2 p2,
      ksched st ks p tr st2 ks2 p2 /\
      let vc' := vc_inc c (rs_vc (es_roles st c)) in
      let mvc' := vc_join (mb_phase_vc mbe) vc' in
      let rgc := learn (FAcc c) (vc' c) (learn (FFence c) (kn_fence ks c) (kn_lead ks c)) in
      let now' := know_join rgc (kn_now ks (m_empty rp ts)) in
      p2 c = tail /\ (forall q, q <> c -> p2 q = p q) /\
      es_n_roles st2 = n_roles rp /\ es_n_slots st2 = pcr_n_slots rp /\ es_role_threads st2 = pc_threads rp /\
      es_bars st2 = es_bars st /\ es_unfenced st2 = es_unfenced st /\
      (forall q, q <> c -> q <> env_role rp -> es_roles st2 q = es_roles st q) /\
      rs_vc (es_roles st2 c) = vc' /\
      rs_wgmma_queue (es_roles st2 c) = kept /\
      rs_wgmma_pending_smem (es_roles st2 c) = [] /\
      rs_wgmma_pending_regs (es_roles st2 c) = [] /\
      (forall m, m <> m_empty rp ts -> es_mbars st2 m = es_mbars st m) /\
      (forall x, owner_eq_wgmma rp st x (sl_owner (es_slots st x)) -> owner_eq_wgmma rp st2 x (sl_owner (es_slots st2 x))) /\
      (forall x, ~ In x (pcr_stage_slots rp ts) -> es_slots st2 x = es_slots st x) /\
      (forall x, sl_writer (es_slots st2 x) = sl_writer (es_slots st x) /\
                 sl_proxy (es_slots st2 x) = sl_proxy (es_slots st x) /\
                 (forall rr re, In (rr, re) (sl_readers (es_slots st2 x)) ->
                   (In x (pcr_stage_slots rp ts) /\ rr = c /\ re = vc' c) \/ In (rr, re) (sl_readers (es_slots st x)))) /\
      (if S c <? pcr_n_cons rp then
         es_roles st2 (env_role rp) = es_roles st (env_role rp) /\
         es_mbars st2 (m_empty rp ts) = Some (mk_mbar_record (mb_init_arrivals mbe) (mb_init_role mbe) (mb_init_vc mbe) (mb_fenced_init mbe)
           (mb_phase mbe) (128 * S c) 0 0 0 mvc' [] (mb_completed_vcs mbe)) /\
         ks2 = set_kn ks (kn_all ks) (kn_lead ks) (upd (kn_now ks) (m_empty rp ts) now')
       else
         let env_e := S (rs_vc (es_roles st (env_role rp)) (env_role rp)) in
         let cvce := vc_set (env_role rp) env_e mvc' in
         es_roles st2 (env_role rp) = set_role_vc (es_roles st (env_role rp)) (vc_inc (env_role rp) (rs_vc (es_roles st (env_role rp)))) /\
         es_mbars st2 (m_empty rp ts) = Some (mk_mbar_record (mb_init_arrivals mbe) (mb_init_role mbe) (mb_init_vc mbe) (mb_fenced_init mbe)
           (S (mb_phase mbe)) 0 0 0 0 vc_empty [] (fun ph => if ph =? mb_phase mbe then Some cvce else mb_completed_vcs mbe ph)) /\
         ks2 = mk_kstate (kn_all ks) (kn_lead ks) (kn_fence ks)
                 (upd (upd (kn_now ks) (m_empty rp ts) now') (m_empty rp ts) [])
                 (upd (kn_done ks) (m_empty rp ts) (learn (FPhase (m_empty rp ts)) (S (mb_phase mbe)) now'))
                 ((env_e, (m_empty rp ts, S (mb_phase mbe))) :: kn_env ks)
                 (kn_px ks) (kn_init ks) (kn_rf ks)) /\
      es_syncs st2 = es_syncs st /\
      (forall q, rs_bulk_queue (es_roles st2 q) = rs_bulk_queue (es_roles st q) /\
                 rs_bulk_pending (es_roles st2 q) = rs_bulk_pending (es_roles st q)).
  Proof.
    intros c ts grp kept st ks p tail mbe Hc Hts Hnr Hns Hth Hq Hps Hpr Hsm Embe Eia Eir Efi Hiv Ear Etx Eis Ecm Eps Hkm Hph Hpc.
    assert (Hc_lt : c < n_roles rp) by (unfold n_roles; lia).
    assert (Hc_ne_env : c <> env_role rp) by (unfold env_role, n_roles; lia).
    (* Step 1: ActWgmmaWait c (length kept) *)
    set (aw := ActWgmmaWait c (length kept)).
    assert (Hwf_w : act_wf st aw = true)
      by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, aw; rewrite Hnr, Hth, layout_ok_pc by exact Hwf;
          rewrite (proj2 (Nat.ltb_lt c (n_roles rp)) Hc_lt), (role_wg_ok_cons rp st c Hnr Hth Hc); reflexivity).
    set (rs := es_roles st c).
    set (vc' := vc_inc c (rs_vc rs)).
    set (rs' := mk_role_state vc' (rs_cp_queue rs) (rs_cp_pending rs) kept [] [] (rs_wgmma_touched_regs rs) (rs_bulk_queue rs) (rs_bulk_pending rs)).
    set (st1_pre := upd_role st c rs').
    set (fdec := fun (acc : epoch_state) (s0 : slot_id) =>
                   let sl := es_slots acc s0 in
                   upd_slot acc s0 (mk_slot_record (sl_writer sl) (epoch_pair_add c (vc' c) (sl_readers sl)) (sl_proxy sl) (release_wgmma_owner c (sl_owner sl)))).
    set (st1 := fold_left fdec (wg_smem_slots grp) st1_pre).
    assert (Hret : length (grp :: kept) - length kept = 1) by (cbn [length]; lia).
    assert (Hs1 : epoch_step st aw = Some st1).
    { rewrite epoch_step_unfold_wf by exact Hwf_w; unfold aw; cbn [epoch_step_core].
      rewrite Hq, Hps, Hpr, Hret; cbn [firstn skipn map concat]; rewrite app_nil_r; reflexivity. }
    set (p1 := set_prog p c (ActMbarArrive c (m_empty rp ts) 1 false :: tail)).
    assert (Hk1 : ksched st ks p [(aw, act_phase st aw)] st1 ks p1)
      by (eapply ksched_one; [eapply ReadyRole; [exact Hpc|reflexivity]|exact Hs1|reflexivity]).
    assert (Hmeta1 : es_n_roles st1 = es_n_roles st1_pre /\ es_n_slots st1 = es_n_slots st1_pre /\ es_role_threads st1 = es_role_threads st1_pre /\
                     es_roles st1 = es_roles st1_pre /\ es_mbars st1 = es_mbars st1_pre /\ es_bars st1 = es_bars st1_pre /\
                     es_unfenced st1 = es_unfenced st1_pre /\ es_syncs st1 = es_syncs st1_pre /\
                     (forall x, ~ In x (wg_smem_slots grp) -> es_slots st1 x = es_slots st1_pre x)).
    { unfold st1; generalize (wg_smem_slots grp) st1_pre; intros l0; induction l0 as [|y ys IHy]; intros stx; [repeat split|].
      cbn [fold_left]; destruct (IHy (fdec stx y)) as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M7s & M8).
      split; [exact M1|split; [exact M2|split; [exact M3|split; [exact M4|split; [exact M5|split; [exact M6|split; [exact M7|split; [exact M7s|]]]]]]]].
      intros x Hni; cbn [In] in Hni; rewrite M8 by tauto; unfold fdec; cbn [es_slots upd_slot];
      rewrite (proj2 (Nat.eqb_neq x y) ltac:(intro; apply Hni; left; congruence)); reflexivity. }
    destruct Hmeta1 as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M7s & M8).
    unfold st1_pre in M1, M2, M3, M5, M6, M7, M7s, M8; cbn [es_n_roles es_n_slots es_role_threads es_mbars es_bars es_unfenced es_syncs es_slots upd_role] in M1, M2, M3, M5, M6, M7, M7s, M8;
    rewrite Hnr in M1; rewrite Hns in M2; rewrite Hth in M3.
    destruct (fold_wgmma_dec rp (wg_smem_slots grp) c vc' st st1_pre Hc
                ltac:(intros x Hx; unfold wgq_of; rewrite Hq, Hps; cbn [map concat]; rewrite app_nil_r, occ_app; lia)
                ltac:(intros q Hq0; unfold st1_pre; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq q c) Hq0); reflexivity)
                ltac:(intros x; unfold wgq_of, st1_pre; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue rs_wgmma_pending_smem rs']; rewrite Hq, Hps; cbn [map concat]; rewrite !app_nil_r, occ_app; reflexivity)
                eq_refl) as [Hown1 Hsl1].
    (* Step 2: ActMbarArrive c (m_empty rp ts) 1 false *)
    set (aa := ActMbarArrive c (m_empty rp ts) 1 false).
    assert (Hwf_a : act_wf st1 aa = true)
      by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, aa; rewrite M1, M3, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hc_lt).
    assert (Hth_c : es_role_threads st1 c = 128) by (rewrite M3; unfold pc_threads; rewrite (proj2 (Nat.ltb_lt c (pcr_n_cons rp)) Hc); reflexivity).
    assert (Hvc1_c : rs_vc (es_roles st1 c) = vc') by (rewrite M4; unfold st1_pre; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity).
    assert (Hvc1_ge : forall q0, rs_vc (es_roles st c) q0 <= vc' q0)
      by (intros q0; unfold vc', rs; destruct (Nat.eq_dec q0 c) as [->|Hne]; [rewrite vc_inc_same; lia|rewrite vc_inc_other by exact Hne; lia]).
    assert (Hvis_a : mbar_visible_to (rs_vc (es_roles st1 c)) c mbe = true).
    { unfold mbar_visible_to; rewrite Efi, Eir, Hvc1_c; destruct (c =? pcr_init_role rp); [reflexivity|].
      cbn [andb]; apply vc_happens_after_iff; eapply Nat.le_trans; [exact Hiv|apply Hvc1_ge]. }
    set (mbe_a := mk_mbar_record (mb_init_arrivals mbe) (mb_init_role mbe) (mb_init_vc mbe) (mb_fenced_init mbe)
                    (mb_phase mbe) (128 * S c) 0 0 0 (vc_join (mb_phase_vc mbe) vc') [] (mb_completed_vcs mbe)).
    assert (Hs2_raw : epoch_step st1 aa = Some (mbar_maybe_complete st1 (m_empty rp ts) mbe_a)).
    { rewrite epoch_step_unfold_wf by exact Hwf_a; unfold aa; cbn [epoch_step_core]; rewrite M5, Embe, Hth_c, Nat.mul_1_r, Hvis_a, Ear, Eia, Etx, Eis, Ecm, Eps, Hvc1_c.
      rewrite (proj2 (Nat.leb_le (128 * c + 128) (128 * pcr_n_cons rp)) ltac:(lia)); cbn [andb];
      replace (128 * c + 128) with (128 * S c) by lia; unfold mbe_a; rewrite Eia; reflexivity. }
    assert (Hnm_a : needs_met st1 ks aa = true)
      by (unfold aa; cbn [needs_met]; rewrite Hkm; unfold phase_of; rewrite M5, Embe, Hph, Nat.eqb_refl; reflexivity).
    set (p2 := set_prog p1 c tail).
    assert (Hrg1 : role_gives st1 ks c = learn (FAcc c) (vc' c) (learn (FFence c) (kn_fence ks c) (kn_lead ks c)))
      by (unfold role_gives, own_epoch; rewrite Hvc1_c; reflexivity).
    destruct (Nat.ltb_spec (S c) (pcr_n_cons rp)) as [Hlt|Hge].
    - (* Non-final arrival: S c < pcr_n_cons rp *)
      unfold mbar_maybe_complete in Hs2_raw; cbv zeta in Hs2_raw.
      assert (Hcond : ((mb_arrived mbe_a =? mb_init_arrivals mbe_a) && (mb_pending_tx mbe_a =? 0) && (mb_completed_tmas mbe_a =? mb_issued_tmas mbe_a)) = false)
        by (unfold mbe_a; cbn [mb_arrived mb_init_arrivals]; rewrite Eia, (proj2 (Nat.eqb_neq (128 * S c) (128 * pcr_n_cons rp)) ltac:(lia)); reflexivity).
      rewrite Hcond in Hs2_raw; cbv iota in Hs2_raw.
      set (st2 := upd_mbar st1 (m_empty rp ts) mbe_a). fold st2 in Hs2_raw.
      set (ks2 := teach st1 st2 ks aa).
      assert (Hks2_eq : ks2 = set_kn ks (kn_all ks) (kn_lead ks) (upd (kn_now ks) (m_empty rp ts) (know_join (learn (FAcc c) (vc' c) (learn (FFence c) (kn_fence ks c) (kn_lead ks c))) (kn_now ks (m_empty rp ts))))).
      { unfold ks2, aa; cbn [teach]; unfold close_phase, phase_of; rewrite M5, Embe; unfold st2; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; unfold mbe_a; cbn [mb_phase]; rewrite Nat.eqb_refl, Hrg1; reflexivity. }
      exists [(aw, act_phase st aw); (aa, act_phase st1 aa)], st2, ks2, p2.
      split; [econstructor; [eapply ReadyRole; [exact Hpc|reflexivity]|exact Hs1|reflexivity|cbn [teach]; eapply ksched_one; [eapply ReadyRole; [unfold p1, set_prog; rewrite Nat.eqb_refl; reflexivity|reflexivity]|exact Hs2_raw|exact Hnm_a]]|].
      split; [unfold p2, set_prog; rewrite Nat.eqb_refl; reflexivity|split; [intros q Hq0; unfold p2, p1, set_prog; rewrite !(proj2 (Nat.eqb_neq q c) Hq0); reflexivity|]].
      split; [exact M1|split; [exact M2|split; [exact M3|split; [exact M6|split; [exact M7|]]]]].
      split; [intros q Hq1 _; unfold st2; cbn [es_roles upd_mbar]; rewrite M4; unfold st1_pre; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq q c) Hq1); reflexivity|].
      split; [exact Hvc1_c|split; [unfold st2; cbn [es_roles upd_mbar]; rewrite M4; unfold st1_pre; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity|]].
      split; [unfold st2; cbn [es_roles upd_mbar]; rewrite M4; unfold st1_pre; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity|].
      split; [unfold st2; cbn [es_roles upd_mbar]; rewrite M4; unfold st1_pre; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity|].
      split; [intros m Hm; unfold st2; cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq m (m_empty rp ts)) Hm), M5; reflexivity|].
      split; [intros x Hown; unfold st2; cbn [es_slots upd_mbar]; eapply owner_eq_wgmma_ext; [intros q _; reflexivity|apply Hown1; exact Hown]|].
      split; [intros x Hni; unfold st2; cbn [es_slots upd_mbar]; apply M8; intro Hin; apply Hni; apply (proj1 (Forall_forall _ _) Hsm); exact Hin|].
      split; [intros x; unfold st2; cbn [es_slots upd_mbar]; destruct (Hsl1 x) as (W & P0 & R); split; [exact W|split; [exact P0|intros rr re Hin; destruct (R rr re Hin) as [(H1 & H2 & H3)|H4]; [left; split; [apply (proj1 (Forall_forall _ _) Hsm); exact H1|split; assumption]|right; exact H4]]]|].
      split; [split; [unfold st2; cbn [es_roles upd_mbar]; rewrite M4; unfold st1_pre; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq (env_role rp) c) ltac:(lia)); reflexivity|split; [unfold st2; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; reflexivity|exact Hks2_eq]]|].
      split; [exact M7s|intros q; unfold st2; cbn [es_roles upd_mbar]; rewrite M4; unfold st1_pre; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q c) as [->|]; split; reflexivity].
    - (* Final arrival: S c = pcr_n_cons rp, phase completes! *)
      assert (Hsc_eq : S c = pcr_n_cons rp) by lia.
      unfold mbar_maybe_complete in Hs2_raw; cbv zeta in Hs2_raw.
      assert (Hcond : ((mb_arrived mbe_a =? mb_init_arrivals mbe_a) && (mb_pending_tx mbe_a =? 0) && (mb_completed_tmas mbe_a =? mb_issued_tmas mbe_a)) = true)
        by (unfold mbe_a; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas]; rewrite Eia, Hsc_eq, Nat.eqb_refl; reflexivity).
      rewrite Hcond in Hs2_raw; cbv iota in Hs2_raw; unfold mbe_a in Hs2_raw; cbn [mb_phase_slots fold_left] in Hs2_raw.
      unfold role_env in Hs2_raw; rewrite M1 in Hs2_raw; fold (env_role rp) in Hs2_raw.
      assert (Henv1 : es_roles st1 (env_role rp) = es_roles st (env_role rp))
        by (rewrite M4; unfold st1_pre; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq (env_role rp) c) ltac:(lia)); reflexivity).
      rewrite Henv1 in Hs2_raw.
      set (env_e := S (rs_vc (es_roles st (env_role rp)) (env_role rp))).
      set (cvce := vc_set (env_role rp) env_e (vc_join (mb_phase_vc mbe) vc')).
      set (mbe_done := mk_mbar_record (mb_init_arrivals mbe) (mb_init_role mbe) (mb_init_vc mbe) (mb_fenced_init mbe)
                         (S (mb_phase mbe)) 0 0 0 0 vc_empty [] (fun ph => if ph =? mb_phase mbe then Some cvce else mb_completed_vcs mbe ph)).
      set (st2 := upd_mbar (upd_role st1 (env_role rp) (set_role_vc (es_roles st (env_role rp)) (vc_inc (env_role rp) (rs_vc (es_roles st (env_role rp)))))) (m_empty rp ts) mbe_done).
      assert (Hs2 : epoch_step st1 aa = Some st2) by exact Hs2_raw.
      set (ks2 := teach st1 st2 ks aa).
      assert (Hks2_eq : ks2 = mk_kstate (kn_all ks) (kn_lead ks) (kn_fence ks)
                 (upd (upd (kn_now ks) (m_empty rp ts) (know_join (learn (FAcc c) (vc' c) (learn (FFence c) (kn_fence ks c) (kn_lead ks c))) (kn_now ks (m_empty rp ts)))) (m_empty rp ts) [])
                 (upd (kn_done ks) (m_empty rp ts) (learn (FPhase (m_empty rp ts)) (S (mb_phase mbe)) (know_join (learn (FAcc c) (vc' c) (learn (FFence c) (kn_fence ks c) (kn_lead ks c))) (kn_now ks (m_empty rp ts)))))
                 ((env_e, (m_empty rp ts, S (mb_phase mbe))) :: kn_env ks)
                 (kn_px ks) (kn_init ks) (kn_rf ks)).
      { unfold ks2, aa; cbn [teach]; unfold close_phase, phase_of; rewrite M5, Embe;
        assert (Hph2 : es_mbars st2 (m_empty rp ts) = Some mbe_done) by (unfold st2; cbn [es_mbars upd_mbar upd_role]; rewrite Nat.eqb_refl; reflexivity);
        rewrite Hph2; unfold mbe_done; cbn [mb_phase]; rewrite (proj2 (Nat.eqb_neq (mb_phase mbe) (S (mb_phase mbe))) ltac:(lia));
        cbn [set_kn kn_all kn_lead kn_fence kn_now kn_done kn_env kn_px kn_init kn_rf]; rewrite Hrg1, upd_same;
        assert (Henv2 : own_epoch st2 (role_env st2) = env_e)
          by (unfold own_epoch, role_env, st2; cbn [es_n_roles es_roles upd_mbar upd_role]; rewrite M1; fold (env_role rp); rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; rewrite vc_inc_same; reflexivity);
        rewrite Henv2; reflexivity. }
      exists [(aw, act_phase st aw); (aa, act_phase st1 aa)], st2, ks2, p2.
      split; [econstructor; [eapply ReadyRole; [exact Hpc|reflexivity]|exact Hs1|reflexivity|cbn [teach]; eapply ksched_one; [eapply ReadyRole; [unfold p1, set_prog; rewrite Nat.eqb_refl; reflexivity|reflexivity]|exact Hs2|exact Hnm_a]]|].
      split; [unfold p2, set_prog; rewrite Nat.eqb_refl; reflexivity|split; [intros q Hq0; unfold p2, p1, set_prog; rewrite !(proj2 (Nat.eqb_neq q c) Hq0); reflexivity|]].
      split; [exact M1|split; [exact M2|split; [exact M3|split; [exact M6|split; [exact M7|]]]]].
      split; [intros q Hq1 Hq2; unfold st2; cbn [es_roles upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq q (env_role rp)) Hq2), M4; unfold st1_pre; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq q c) Hq1); reflexivity|].
      split; [unfold st2; cbn [es_roles upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq c (env_role rp)) Hc_ne_env); exact Hvc1_c|].
      split; [unfold st2; cbn [es_roles upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq c (env_role rp)) Hc_ne_env), M4; unfold st1_pre; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity|].
      split; [unfold st2; cbn [es_roles upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq c (env_role rp)) Hc_ne_env), M4; unfold st1_pre; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity|].
      split; [unfold st2; cbn [es_roles upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq c (env_role rp)) Hc_ne_env), M4; unfold st1_pre; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity|].
      split; [intros m Hm; unfold st2; cbn [es_mbars upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq m (m_empty rp ts)) Hm), M5; reflexivity|].
      split; [intros x Hown; unfold st2; cbn [es_slots upd_mbar upd_role]; eapply owner_eq_wgmma_ext; [intros q Hq0; unfold wgq_of; cbn [es_roles upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq q (env_role rp)) ltac:(unfold env_role, n_roles; lia)); reflexivity|apply Hown1; exact Hown]|].
      split; [intros x Hni; unfold st2; cbn [es_slots upd_mbar upd_role]; apply M8; intro Hin; apply Hni; apply (proj1 (Forall_forall _ _) Hsm); exact Hin|].
      split; [intros x; unfold st2; cbn [es_slots upd_mbar upd_role]; destruct (Hsl1 x) as (W & P0 & R); split; [exact W|split; [exact P0|intros rr re Hin; destruct (R rr re Hin) as [(H1 & H2 & H3)|H4]; [left; split; [apply (proj1 (Forall_forall _ _) Hsm); exact H1|split; assumption]|right; exact H4]]]|].
      split; [split; [unfold st2; cbn [es_roles upd_mbar upd_role]; rewrite Nat.eqb_refl; reflexivity|split; [unfold st2; cbn [es_mbars upd_mbar upd_role]; rewrite Nat.eqb_refl; reflexivity|exact Hks2_eq]]|].
      split; [exact M7s|intros q; unfold st2; cbn [es_roles upd_mbar upd_role]; destruct (Nat.eqb_spec q (env_role rp)) as [->|Hne]; [cbn [rs_bulk_queue rs_bulk_pending set_role_vc]; split; reflexivity|rewrite M4; unfold st1_pre; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q c) as [->|]; split; reflexivity]].
  Qed.

  (** Execute consumer [c]'s private bulk-store generic writes *)
  Lemma ksched_epi_bulk_writes : forall c writes st ks p tail,
    c < pcr_n_cons rp ->
    es_n_roles st = n_roles rp -> es_n_slots st = pcr_n_slots rp -> es_role_threads st = pc_threads rp ->
    rs_wgmma_queue (es_roles st c) = [] -> rs_wgmma_pending_regs (es_roles st c) = [] ->
    NoDup (map snd writes) ->
    Forall (fun pr => forallb (is_sc_r c) (fst pr) = true /\ In (snd pr) (pcr_bulk_slots rp c)) writes ->
    (forall x, In x (map snd writes) ->
      bulk_slot_idle st c x /\
      (match sl_writer (es_slots st x) with None => True | Some (wr, we) => wr = c /\ we <= count_of (kn_all ks c) (FAcc c) end) /\
      (forall rr re, In (rr, re) (sl_readers (es_slots st x)) -> rr = c /\ re <= count_of (kn_all ks c) (FAcc c))) ->
    p c = flat_map (fun pr => fst pr ++ [ActGenericWrite c (snd pr)]) writes ++ tail ->
    exists tr st1 p1,
      ksched st ks p tr st1 ks p1 /\
      p1 c = tail /\ (forall q, q <> c -> p1 q = p q) /\
      es_n_roles st1 = n_roles rp /\ es_n_slots st1 = pcr_n_slots rp /\ es_role_threads st1 = pc_threads rp /\
      es_mbars st1 = es_mbars st /\ es_bars st1 = es_bars st /\ es_unfenced st1 = es_unfenced st /\ es_syncs st1 = es_syncs st /\
      (forall q, q <> c -> es_roles st1 q = es_roles st q) /\
      (forall q0, rs_vc (es_roles st c) q0 <= rs_vc (es_roles st1 c) q0) /\
      rs_wgmma_queue (es_roles st1 c) = [] /\
      rs_wgmma_pending_smem (es_roles st1 c) = rs_wgmma_pending_smem (es_roles st c) /\
      rs_wgmma_pending_regs (es_roles st1 c) = [] /\
      rs_bulk_queue (es_roles st1 c) = rs_bulk_queue (es_roles st c) /\
      rs_bulk_pending (es_roles st1 c) = rs_bulk_pending (es_roles st c) /\
      (forall x, ~ In x (map snd writes) -> es_slots st1 x = es_slots st x) /\
      (forall x, In x (map snd writes) ->
        bulk_slot_written st1 c x VisGeneric OwnerNone /\
        exists we, sl_writer (es_slots st1 x) = Some (c, we) /\ we <= own_epoch st1 c).
  Proof.
    intros c writes; induction writes as [|[sc x] rest IH]; intros st ks p tail Hc Hnr Hns Hth Hwq Hpr Hnd Hfl Hsl Hprog.
    - cbn [flat_map app] in Hprog; exists [], st, p; split; [apply KSNil|split; [exact Hprog|split; [intros; reflexivity|]]].
      split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]]]].
      split; [intros; reflexivity|split; [intros; lia|split; [exact Hwq|split; [reflexivity|split; [exact Hpr|split; [reflexivity|split; [reflexivity|]]]]]]].
      split; [intros; reflexivity|intros x0 []].
    - assert (Hc_lt : c < n_roles rp) by (unfold n_roles; lia).
      assert (Hc_ne_env : c <> env_role rp) by (unfold env_role, n_roles; lia).
      cbn [flat_map map fst snd] in Hnd, Hprog; inversion Hnd as [|? ? Hnx Hndl]; subst;
      inversion Hfl as [|? ? [Hsc Hxin] Hfl']; subst; cbn [fst snd] in Hsc, Hxin; rewrite <- !app_assoc in Hprog; cbn [app] in Hprog.
      destruct (ksched_sc_list c sc st ks p (ActGenericWrite c x :: flat_map (fun pr => fst pr ++ [ActGenericWrite c (snd pr)]) rest ++ tail)
                  Hnr Hth Hc_lt Hsc Hprog ltac:(intros rg _; apply reg_in_flight_nil; assumption))
        as (tr1 & st1 & p1 & Hk1 & Hp1c & Hp1o & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & _ & E6s & Ebq1).
      destruct (E8 c) as (Ev1 & Eq1 & Eps1 & Epr1); destruct (Ebq1 c) as [Ebq1_1 Ebq1_2].
      assert (Hx_lt : x < pcr_n_slots rp) by (apply (proj1 (Forall_forall _ _) (proj1 (proj2 (pcr_Hbulk_ok rp Hwf c Hc)))); exact Hxin).
      assert (Hwf_g : act_wf st1 (ActGenericWrite c x) = true)
        by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, slot_ok; rewrite E1, E2, E3, Hnr, Hns, Hth, layout_ok_pc by exact Hwf;
            rewrite (proj2 (Nat.ltb_lt _ _) Hc_lt), (proj2 (Nat.ltb_lt _ _) Hx_lt); reflexivity).
      destruct (Hsl x (or_introl eq_refl)) as ((O_x & _ & W1_x & R1_x) & W2_x & R2_x).
      set (vc2 := vc_inc c (rs_vc (es_roles st1 c))).
      set (sl2 := mk_slot_record (Some (c, vc2 c)) [] VisGeneric OwnerNone).
      set (st2 := upd_slot (upd_role st1 c (set_role_vc (es_roles st1 c) vc2)) x sl2).
      assert (Hs2 : epoch_step st1 (ActGenericWrite c x) = Some st2).
      { rewrite epoch_step_unfold_wf by exact Hwf_g; cbn [epoch_step_core].
        assert (Hsw : slot_writable_by (rs_vc (es_roles st1 c)) (es_slots st1 x) = true).
        { unfold slot_writable_by, slot_writer_happens_before, slot_readers_happen_before; rewrite E4, O_x, Ev1; cbn [andb].
          apply andb_true_intro; split.
          - destruct (sl_writer (es_slots st x)) as [[wr we]|]; [destruct W1_x as [-> Hle]; apply vc_happens_after_iff; exact Hle|reflexivity].
          - apply forallb_forall; intros [rr re] Hin; destruct (R1_x rr re Hin) as [-> Hle]; apply vc_happens_after_iff; exact Hle. }
        rewrite Hsw; unfold st2, sl2, vc2; reflexivity. }
      assert (Hnm2 : needs_met st1 ks (ActGenericWrite c x) = true).
      { cbn [needs_met]; apply andb_true_intro; split.
        - unfold knows_writer, role_env; rewrite E1, Hnr, E4; destruct (sl_writer (es_slots st x)) as [[wr we]|]; [|reflexivity];
          destruct W2_x as [-> Hle]; rewrite (proj2 (Nat.eqb_neq c (n_roles rp)) ltac:(unfold n_roles; lia)); apply knows_iff; exact Hle.
        - unfold knows_readers; rewrite E4; apply forallb_forall; intros [rr re] Hin; destruct (R2_x rr re Hin) as [-> Hle]; apply knows_iff; exact Hle. }
      set (p2 := set_prog p1 c (flat_map (fun pr => fst pr ++ [ActGenericWrite c (snd pr)]) rest ++ tail)).
      assert (Hk2 : ksched st1 ks p1 [(ActGenericWrite c x, act_phase st1 (ActGenericWrite c x))] st2 ks p2)
        by (eapply ksched_one; [eapply ReadyRole; [exact Hp1c|reflexivity]|exact Hs2|exact Hnm2]).
      assert (Hvc2_ge : forall q0, rs_vc (es_roles st c) q0 <= rs_vc (es_roles st2 c) q0)
        by (intros q0; unfold st2; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; unfold vc2; rewrite Ev1; apply vc_inc_ge).
      destruct (IH st2 ks p2 tail Hc ltac:(unfold st2; cbn; congruence) ltac:(unfold st2; cbn; congruence) ltac:(unfold st2; cbn; congruence)
                  ltac:(unfold st2; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue set_role_vc]; congruence)
                  ltac:(unfold st2; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_pending_regs set_role_vc]; congruence)
                  Hndl Hfl')
        as (tr3 & st3 & p3 & Hk3 & Hp3c & Hp3o & F1 & F2 & F3 & F4 & F5 & F6 & F6s & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15).
      + intros x0 Hx0; assert (Hne : x0 <> x) by (intro; subst; contradiction);
        assert (Esx : es_slots st2 x0 = es_slots st x0) by (unfold st2; cbn [es_slots upd_slot upd_role]; rewrite (proj2 (Nat.eqb_neq x0 x) Hne), E4; reflexivity);
        destruct (Hsl x0 (or_intror Hx0)) as ((O0 & P0 & W10 & R10) & W20 & R20);
        split; [unfold bulk_slot_idle; rewrite Esx; split; [exact O0|split; [exact P0|split; [destruct (sl_writer (es_slots st x0)) as [[wr we]|]; [destruct W10 as [-> Hle]; split; [reflexivity|eapply Nat.le_trans; [exact Hle|apply Hvc2_ge]]|exact I]|intros rr re Hin; destruct (R10 rr re Hin) as [-> Hle]; split; [reflexivity|eapply Nat.le_trans; [exact Hle|apply Hvc2_ge]]]]]|rewrite Esx; split; assumption].
      + unfold p2, set_prog; rewrite Nat.eqb_refl; reflexivity.
      + exists (tr1 ++ [(ActGenericWrite c x, act_phase st1 (ActGenericWrite c x))] ++ tr3), st3, p3.
        split; [eapply ksched_trans; [exact Hk1|eapply ksched_trans; [exact Hk2|exact Hk3]]|].
        split; [exact Hp3c|split; [intros q Hq; rewrite Hp3o by exact Hq; unfold p2, set_prog; rewrite (proj2 (Nat.eqb_neq q c) Hq), Hp1o by exact Hq; reflexivity|]].
        split; [exact F1|split; [exact F2|split; [exact F3|split; [rewrite F4; unfold st2; cbn [es_mbars upd_slot upd_role]; exact E5|split; [rewrite F5; unfold st2; cbn [es_bars upd_slot upd_role]; exact E6|split; [rewrite F6; unfold st2; cbn [es_unfenced upd_slot upd_role]; exact E7|split; [rewrite F6s; unfold st2; cbn [es_syncs upd_slot upd_role]; exact E6s|]]]]]]].
        split; [intros q Hq; rewrite F7 by exact Hq; unfold st2; cbn [es_roles upd_slot upd_role]; rewrite (proj2 (Nat.eqb_neq q c) Hq), E9 by exact Hq; reflexivity|].
        split; [intros q0; eapply Nat.le_trans; [apply Hvc2_ge|apply F8]|].
        split; [exact F9|split; [rewrite F10; unfold st2; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_pending_smem set_role_vc]; exact Eps1|split; [exact F11|split; [rewrite F12; unfold st2; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; cbn [rs_bulk_queue set_role_vc]; exact Ebq1_1|split; [rewrite F13; unfold st2; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; cbn [rs_bulk_pending set_role_vc]; exact Ebq1_2|]]]]].
        split; [intros x0 Hni; cbn [map snd In] in Hni; rewrite F14 by tauto; unfold st2; cbn [es_slots upd_slot upd_role]; rewrite (proj2 (Nat.eqb_neq x0 x) ltac:(intro; apply Hni; left; congruence)), E4; reflexivity|].
        intros x0 Hx0; cbn [map snd In] in Hx0; destruct Hx0 as [<-|Hin]; [|apply F15; exact Hin];
        unfold bulk_slot_written; rewrite F14 by exact Hnx; unfold st2; cbn [es_slots upd_slot upd_role]; rewrite Nat.eqb_refl; unfold sl2;
        assert (Hv_le : vc2 c <= rs_vc (es_roles st3 c) c) by (eapply Nat.le_trans; [|apply F8]; unfold st2; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; lia);
        split; [split; [reflexivity|split; [reflexivity|split; [exists (vc2 c); split; [reflexivity|exact Hv_le]|reflexivity]]]|exists (vc2 c); split; [reflexivity|exact Hv_le]].
  Qed.

  (** Helper: consumer [c]'s sequence of scratch reads on private slot [sb] *)
  Lemma ksched_epi_scr_rds : forall c sb we rds st ks p tail,
    c < pcr_n_cons rp -> In sb (pcr_bulk_slots rp c) ->
    es_n_roles st = n_roles rp -> es_n_slots st = pcr_n_slots rp -> es_role_threads st = pc_threads rp ->
    rs_wgmma_queue (es_roles st c) = [] -> rs_wgmma_pending_regs (es_roles st c) = [] ->
    Forall (fun sc => forallb (is_sc_r c) sc = true) rds ->
    sl_owner (es_slots st sb) = OwnerNone ->
    sl_proxy (es_slots st sb) = VisGeneric ->
    sl_writer (es_slots st sb) = Some (c, we) ->
    we <= rs_vc (es_roles st c) c ->
    we <= count_of (kn_all ks c) (FAcc c) ->
    (forall rr re, In (rr, re) (sl_readers (es_slots st sb)) -> rr = c /\ re <= rs_vc (es_roles st c) c) ->
    (forall r0 x0, In (r0, x0) (es_unfenced st) -> r0 = c /\ x0 = sb) ->
    p c = flat_map (fun sc => sc ++ [ActGenericRead c sb]) rds ++ tail ->
    exists tr st1 p1,
      ksched st ks p tr st1 ks p1 /\
      p1 c = tail /\ (forall q, q <> c -> p1 q = p q) /\
      es_n_roles st1 = n_roles rp /\ es_n_slots st1 = pcr_n_slots rp /\ es_role_threads st1 = pc_threads rp /\
      es_mbars st1 = es_mbars st /\ es_bars st1 = es_bars st /\ es_syncs st1 = es_syncs st /\
      (forall r0 x0, In (r0, x0) (es_unfenced st1) -> r0 = c /\ x0 = sb) /\
      (forall q, q <> c -> es_roles st1 q = es_roles st q) /\
      (forall q0, rs_vc (es_roles st c) q0 <= rs_vc (es_roles st1 c) q0) /\
      rs_wgmma_queue (es_roles st1 c) = [] /\
      rs_wgmma_pending_smem (es_roles st1 c) = rs_wgmma_pending_smem (es_roles st c) /\
      rs_wgmma_pending_regs (es_roles st1 c) = [] /\
      rs_bulk_queue (es_roles st1 c) = rs_bulk_queue (es_roles st c) /\
      rs_bulk_pending (es_roles st1 c) = rs_bulk_pending (es_roles st c) /\
      (forall x, x <> sb -> es_slots st1 x = es_slots st x) /\
      sl_owner (es_slots st1 sb) = OwnerNone /\
      sl_proxy (es_slots st1 sb) = VisGeneric /\
      sl_writer (es_slots st1 sb) = Some (c, we) /\
      (forall rr re, In (rr, re) (sl_readers (es_slots st1 sb)) -> rr = c /\ re <= rs_vc (es_roles st1 c) c).
  Proof.
    intros c sb we rds; induction rds as [|sc rest IH]; intros st ks p tail Hc Hsb Hnr Hns Hth Hwq Hpr Hfl Ho Hp Hw Hwe Hkw Hrd Huf Hprog.
    - cbn [flat_map app] in Hprog; exists [], st, p; split; [apply KSNil|split; [exact Hprog|split; [intros; reflexivity|]]].
      split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]]].
      split; [exact Huf|split; [intros; reflexivity|split; [intros; lia|split; [exact Hwq|split; [reflexivity|split; [exact Hpr|split; [reflexivity|split; [reflexivity|]]]]]]]].
      split; [intros; reflexivity|split; [exact Ho|split; [exact Hp|split; [exact Hw|exact Hrd]]]].
    - inversion Hfl as [|? ? Hsc Hfl']; subst; cbn [flat_map] in Hprog; rewrite <- !app_assoc in Hprog; cbn [app] in Hprog.
      assert (Hc_lt : c < n_roles rp) by (unfold n_roles; lia).
      assert (Hsb_lt : sb < pcr_n_slots rp) by (exact (proj1 (Forall_forall _ _) (proj1 (proj2 (pcr_Hbulk_ok rp Hwf c Hc))) sb Hsb)).
      destruct (ksched_sc_list c sc st ks p (ActGenericRead c sb :: flat_map (fun sc0 => sc0 ++ [ActGenericRead c sb]) rest ++ tail)
                  Hnr Hth Hc_lt Hsc Hprog ltac:(intros rg _; apply reg_in_flight_nil; assumption))
        as (tr1 & st1 & p1 & Hk1 & Hp1c & Hp1o & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & _ & E6s & Ebq1).
      destruct (E8 c) as (Ev1 & Eq1 & Eps1 & Epr1); destruct (Ebq1 c) as [Ebq1_1 Ebq1_2].
      assert (Hwf_r : act_wf st1 (ActGenericRead c sb) = true)
        by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, slot_ok; rewrite E1, E2, E3, Hnr, Hns, Hth, layout_ok_pc by exact Hwf;
            rewrite (proj2 (Nat.ltb_lt _ _) Hc_lt), (proj2 (Nat.ltb_lt _ _) Hsb_lt); reflexivity).
      set (vc2 := vc_inc c (rs_vc (es_roles st1 c))).
      set (sl2 := mk_slot_record (sl_writer (es_slots st1 sb)) (epoch_pair_add c (vc2 c) (sl_readers (es_slots st1 sb))) (sl_proxy (es_slots st1 sb)) (sl_owner (es_slots st1 sb))).
      set (st2 := upd_slot (upd_role (set_unfenced st1 (unfenced_add c sb (es_unfenced st1))) c (set_role_vc (es_roles st1 c) vc2)) sb sl2).
      assert (Hs2 : epoch_step st1 (ActGenericRead c sb) = Some st2).
      { rewrite epoch_step_unfold_wf by exact Hwf_r; cbn [epoch_step_core]; rewrite E4, Hp, Ho; cbn [proxy_generic_ok slot_owner_allows_generic_read andb].
        unfold slot_has_visible_writer; rewrite Hw, Ev1; rewrite (proj2 (vc_happens_after_iff _ _ _) Hwe); unfold st2, sl2, vc2; rewrite E4, Ev1, Hw, Hp, Ho; reflexivity. }
      assert (Hnm2 : needs_met st1 ks (ActGenericRead c sb) = true).
      { cbn [needs_met]; unfold knows_writer, role_env; rewrite E1, Hnr, E4, Hw, (proj2 (Nat.eqb_neq c (n_roles rp)) ltac:(lia)); apply knows_iff; exact Hkw. }
      set (p2 := set_prog p1 c (flat_map (fun sc0 => sc0 ++ [ActGenericRead c sb]) rest ++ tail)).
      assert (Hk2 : ksched st1 ks p1 [(ActGenericRead c sb, act_phase st1 (ActGenericRead c sb))] st2 ks p2)
        by (eapply ksched_one; [eapply ReadyRole; [exact Hp1c|reflexivity]|exact Hs2|exact Hnm2]).
      assert (Hvc2_ge : forall q0, rs_vc (es_roles st c) q0 <= rs_vc (es_roles st2 c) q0)
        by (intros q0; unfold st2; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; unfold vc2; rewrite Ev1; apply vc_inc_ge).
      destruct (IH st2 ks p2 tail Hc Hsb ltac:(unfold st2; cbn; congruence) ltac:(unfold st2; cbn; congruence) ltac:(unfold st2; cbn; congruence)
                  ltac:(unfold st2; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue set_role_vc]; congruence)
                  ltac:(unfold st2; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; cbn [rs_wgmma_pending_regs set_role_vc]; congruence) Hfl'
                  ltac:(unfold st2; cbn [es_slots upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; unfold sl2; cbn [sl_owner]; rewrite E4; exact Ho)
                  ltac:(unfold st2; cbn [es_slots upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; unfold sl2; cbn [sl_proxy]; rewrite E4; exact Hp)
                  ltac:(unfold st2; cbn [es_slots upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; unfold sl2; cbn [sl_writer]; rewrite E4; exact Hw)
                  ltac:(eapply Nat.le_trans; [exact Hwe|apply Hvc2_ge]) Hkw)
        as (tr3 & st3 & p3 & Hk3 & Hp3c & Hp3o & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18 & F19).
      + intros rr re Hin; unfold st2 in Hin; cbn [es_slots upd_slot upd_role set_unfenced] in Hin; rewrite Nat.eqb_refl in Hin; unfold sl2 in Hin; cbn [sl_readers] in Hin; rewrite E4 in Hin.
        apply epoch_pair_add_in in Hin as [[-> ->]|Hin];
          [split; [reflexivity|unfold st2; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; lia]
          |destruct (Hrd rr re Hin) as [-> Hre]; split; [reflexivity|eapply Nat.le_trans; [exact Hre|apply Hvc2_ge]]].
      + intros r0 x0 Hin; unfold st2 in Hin; cbn [es_unfenced upd_slot upd_role set_unfenced] in Hin; rewrite E7 in Hin;
        apply unfenced_add_in in Hin as [[-> ->]|Hin]; [split; reflexivity|exact (Huf r0 x0 Hin)].
      + unfold p2, set_prog; rewrite Nat.eqb_refl; reflexivity.
      + exists (tr1 ++ [(ActGenericRead c sb, act_phase st1 (ActGenericRead c sb))] ++ tr3), st3, p3.
        split; [eapply ksched_trans; [exact Hk1|eapply ksched_trans; [exact Hk2|exact Hk3]]|].
        split; [exact Hp3c|split; [intros q Hq; rewrite Hp3o by exact Hq; unfold p2, set_prog; rewrite (proj2 (Nat.eqb_neq q c) Hq), Hp1o by exact Hq; reflexivity|]].
        split; [exact F1|split; [exact F2|split; [exact F3|split; [rewrite F4; unfold st2; cbn; exact E5|split; [rewrite F5; unfold st2; cbn; exact E6|split; [rewrite F6; unfold st2; cbn; exact E6s|]]]]]].
        split; [exact F7|split; [intros q Hq; rewrite F8 by exact Hq; unfold st2; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite (proj2 (Nat.eqb_neq q c) Hq), E9 by exact Hq; reflexivity|]].
        split; [intros q0; eapply Nat.le_trans; [apply Hvc2_ge|apply F9]|].
        split; [exact F10|split; [rewrite F11; unfold st2; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; cbn [rs_wgmma_pending_smem set_role_vc]; exact Eps1|split; [exact F12|split; [rewrite F13; unfold st2; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; cbn [rs_bulk_queue set_role_vc]; exact Ebq1_1|split; [rewrite F14; unfold st2; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; cbn [rs_bulk_pending set_role_vc]; exact Ebq1_2|]]]]].
        split; [intros x Hx; rewrite F15 by exact Hx; unfold st2; cbn [es_slots upd_slot upd_role set_unfenced]; rewrite (proj2 (Nat.eqb_neq x sb) Hx), E4; reflexivity|].
        split; [exact F16|split; [exact F17|split; [exact F18|exact F19]]].
  Qed.

  (** Execute consumer [c]'s private epilogue items [items] (EpiSc / EpiVote / EpiBulk / EpiScratch) *)
  Lemma ksched_epi_items : forall g c items g_cur st ks p tail,
    g < pcp_total P -> c < pcr_n_cons rp ->
    g_cur <= S g -> (epi_vote_count items > 0 -> g_cur <= g) ->
    epi_vote_count items <= 1 ->
    Forall (epi_item_ok rp c) items ->
    (forall vs gen, In (EpiVote vs gen) items -> In (EpiVote vs gen) (pcc_epi (pcp_cons P c g))) ->
    es_n_roles st = n_roles rp -> es_n_slots st = pcr_n_slots rp -> es_role_threads st = pc_threads rp ->
    es_unfenced st = [] -> (forall x, sl_proxy (es_slots st x) <> VisGeneric) ->
    rs_wgmma_queue (es_roles st c) = [] -> rs_wgmma_pending_regs (es_roles st c) = [] ->
    cons_priv_know g_cur st ks c ->
    (forall f, count_of (kn_all ks c) f <= count_of (kn_lead ks c) f) ->
    ks_bounded st ks ->
    p c = flat_map (epi_item_acts c) items ++ tail ->
    exists tr st1 ks1 p1,
      ksched st ks p tr st1 ks1 p1 /\
      p1 c = tail /\ (forall q, q <> c -> p1 q = p q) /\
      es_n_roles st1 = n_roles rp /\ es_n_slots st1 = pcr_n_slots rp /\ es_role_threads st1 = pc_threads rp /\
      es_mbars st1 = es_mbars st /\ es_unfenced st1 = [] /\
      (forall b, b <> cons_bar c -> es_bars st1 b = es_bars st b) /\
      (exists pref, es_syncs st1 = pref ++ es_syncs st) /\
      (forall x, sl_proxy (es_slots st1 x) <> VisGeneric) /\
      (forall x, pcr_vote_slot rp c <> Some x -> ~ In x (pcr_bulk_slots rp c) -> es_slots st1 x = es_slots st x) /\
      (forall q, q <> c -> es_roles st1 q = es_roles st q) /\
      (forall q0, rs_vc (es_roles st c) q0 <= rs_vc (es_roles st1 c) q0) /\
      rs_wgmma_queue (es_roles st1 c) = [] /\
      rs_wgmma_pending_smem (es_roles st1 c) = rs_wgmma_pending_smem (es_roles st c) /\
      rs_wgmma_pending_regs (es_roles st1 c) = [] /\
      cons_priv_know (S g) st1 ks1 c /\
      (forall q, q <> c -> kn_all ks1 q = kn_all ks q /\ kn_lead ks1 q = kn_lead ks q /\ kn_fence ks1 q = kn_fence ks q) /\
      (forall f, count_of (kn_all ks c) f <= count_of (kn_all ks1 c) f /\
                 count_of (kn_lead ks c) f <= count_of (kn_lead ks1 c) f /\
                 count_of (kn_all ks1 c) f <= count_of (kn_lead ks1 c) f) /\
      kn_fence ks c <= kn_fence ks1 c /\
      kn_now ks1 = kn_now ks /\ kn_done ks1 = kn_done ks /\
      kn_env ks1 = kn_env ks /\ kn_init ks1 = kn_init ks /\
      (forall x, ~ In x (pcr_bulk_slots rp c) -> kn_rf ks1 x = kn_rf ks x) /\
      (forall x f0 n0, In (f0, n0) (kn_rf ks1 x) ->
         In (f0, n0) (kn_rf ks x) \/ (In x (pcr_bulk_slots rp c) /\ f0 = FFence c /\ n0 <= kn_fence ks1 c)) /\
      (forall x, ~ In x (pcr_bulk_slots rp c) -> kn_px ks1 x = kn_px ks x) /\
      ks_bounded st1 ks1.
  Proof.
    intros g c items; induction items as [|it rest IH]; intros g_cur st ks p tail Hg Hc Hgc Hgc_v Hvcnt Hfl Hin_epi Hnr Hns Hth Huf Hpx Hwq Hpr Hcpk Hall_le Hkb Hprog.
    - cbn [flat_map app] in Hprog; exists [], st, ks, p; split; [apply KSNil|split; [exact Hprog|split; [intros; reflexivity|]]].
      split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [reflexivity|split; [exact Huf|split; [intros; reflexivity|split; [exists []; reflexivity|]]]]]]].
      split; [exact Hpx|split; [intros; reflexivity|split; [intros; reflexivity|split; [intros; lia|split; [exact Hwq|split; [reflexivity|split; [exact Hpr|]]]]]]].
      split; [eapply cons_priv_know_frame; [exact Hgc|exact Hcpk|intros; reflexivity|intros; reflexivity|reflexivity|reflexivity|reflexivity|lia|lia|exists []; reflexivity]|].
      split; [intros; repeat split|split; [intros f; split; [lia|split; [lia|apply Hall_le]]|split; [lia|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [intros; reflexivity|split; [intros x f0 n0 H0; left; exact H0|split; [intros; reflexivity|exact Hkb]]]]]]]]]].
    - assert (Hc_lt : c < n_roles rp) by (unfold n_roles; lia).
      assert (Hc_ne_env : c <> env_role rp) by (unfold env_role, n_roles; lia).
      inversion Hfl as [|? ? Hit Hfl']; subst; cbn [flat_map] in Hprog; rewrite <- !app_assoc in Hprog.
      destruct it as [acts|vs gen|writes post_sc|sb pre_sc rds mid_sc post_sc].
      + (* EpiSc acts *)
        cbn [epi_item_acts epi_item_ok] in Hit, Hprog; cbn [epi_vote_count filter length] in Hvcnt, Hgc_v.
        destruct (ksched_sc_list c acts st ks p (flat_map (epi_item_acts c) rest ++ tail)
                    Hnr Hth Hc_lt Hit Hprog ltac:(intros rg _; apply reg_in_flight_nil; assumption))
          as (tr1 & st1 & p1 & Hk1 & Hp1c & Hp1o & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & _ & E6s & Ebq1).
        destruct (E8 c) as (Ev1 & Eq1 & Eps1 & Epr1); destruct (Ebq1 c) as [Eb1 Eb2].
        assert (Hcb1 : forall f, cur_bound st ks f = cur_bound st1 ks f)
          by (intros [r0|r0|m0]; cbn [cur_bound]; [unfold own_epoch; destruct (E8 r0) as [V _]; congruence|reflexivity|unfold phase_of; rewrite E5; reflexivity]).
        assert (Hkb1 : ks_bounded st1 ks) by (eapply ks_bounded_cur_mono; [intros f; rewrite Hcb1; lia|exact Hkb]).
        assert (Hcpk1 : cons_priv_know g_cur st1 ks c)
          by (apply (cons_priv_know_frame g_cur g_cur st st1 ks ks c ltac:(lia) Hcpk); [intros; exact (f_equal (fun f => f _) E4)|intros; exact (f_equal (fun f => f _) E4)|rewrite E6; reflexivity|exact Eb1|exact Eb2|rewrite Ev1; lia|lia|exists []; exact E6s]).
        destruct (IH g_cur st1 ks p1 tail Hg Hc Hgc Hgc_v Hvcnt Hfl'
                    ltac:(intros vs0 gen0 Hin; apply Hin_epi; right; exact Hin)
                    ltac:(congruence) ltac:(congruence) ltac:(congruence) ltac:(congruence)
                    ltac:(intros x; rewrite E4; apply Hpx) ltac:(congruence) ltac:(congruence) Hcpk1 Hall_le Hkb1 Hp1c)
          as (tr2 & st2 & ks2 & p2 & Hk2 & P2c & P2o & F1 & F2 & F3 & F4 & F5 & F6 & [pref F7] & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18 & F19 & F20 & F21 & F22 & F23 & F23b & F24 & F25).
        exists (tr1 ++ tr2), st2, ks2, p2.
        split; [eapply ksched_trans; [exact Hk1|exact Hk2]|split; [exact P2c|split; [intros q Hq; rewrite P2o, Hp1o by exact Hq; reflexivity|]]].
        split; [exact F1|split; [exact F2|split; [exact F3|split; [congruence|split; [exact F5|split; [intros b Hb; rewrite F6, E6 by exact Hb; reflexivity|split; [exists pref; rewrite F7, E6s; reflexivity|]]]]]]].
        split; [exact F8|split; [intros x H1 H2; rewrite F9, E4 by assumption; reflexivity|split; [intros q Hq; rewrite F10, E9 by exact Hq; reflexivity|split; [intros q0; rewrite <- Ev1; apply F11|]]]].
        split; [exact F12|split; [congruence|split; [exact F14|split; [exact F15|split; [exact F16|split; [exact F17|split; [exact F18|split; [exact F19|split; [exact F20|split; [exact F21|split; [exact F22|split; [exact F23|split; [exact F23b|split; [exact F24|exact F25]]]]]]]]]]]]]].
      + (* EpiVote vs gen *)
        cbn [epi_item_acts epi_item_ok app] in Hit, Hprog; cbn [epi_vote_count filter length] in Hvcnt, Hgc_v.
        assert (Hvcnt_r : epi_vote_count rest = 0) by (unfold epi_vote_count; lia).
        assert (Hgc_g : g_cur <= g) by (apply Hgc_v; lia).
        assert (Hvs_lt : vs < pcr_n_slots rp) by (exact (proj1 (pcr_Hvote_ok rp Hwf c vs Hc Hit))).
        assert (Hbar_lt : cons_bar c < 16)
          by (pose proof (pcr_Hpriv_bars rp Hwf ltac:(exists c; split; [exact Hc|left; rewrite Hit; discriminate])); unfold cons_bar; lia).
        assert (Hth_c : es_role_threads st c = 128) by (rewrite Hth; unfold pc_threads; rewrite (proj2 (Nat.ltb_lt c (pcr_n_cons rp)) Hc); reflexivity).
        destruct Hcpk as (Hv_idle & Hqb1 & Hqb2 & Hbi & Hbr).
        pose proof (cons_vote_idle_mono rp P Hwf st c vs g_cur g Hgc_g (Hv_idle vs Hit)) as (Vw & Vr & Vpx & Vown).
        assert (Hbr_c : es_bars st (cons_bar c) = None \/ es_bars st (cons_bar c) = Some ([c], 128))
          by (apply Hbr; left; rewrite Hit; discriminate).
        assert (Hgen_lt : forall g' gen', S g <= g' -> g' < pcp_total P -> In (EpiVote vs gen') (pcc_epi (pcp_cons P c g')) -> gen < gen').
        { intros g' gen' Hgg Hlt Hin'; destruct Hpok as (_ & _ & _ & _ & Hvm & _ & _);
          exact (Hvm c g g' vs gen gen' Hc ltac:(lia) Hlt (Hin_epi vs gen (or_introl eq_refl)) Hin'). }
        (* Step v1: ActVoteStore c vs 4 gen false *)
        set (av1 := ActVoteStore c vs 4 gen false).
        assert (Hwf_v1 : act_wf st av1 = true)
          by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, slot_ok, av1; rewrite Hnr, Hns, Hth, layout_ok_pc by exact Hwf;
              unfold pc_threads; rewrite (proj2 (Nat.ltb_lt _ _) Hc_lt), (proj2 (Nat.ltb_lt _ _) Hvs_lt), (proj2 (Nat.ltb_lt _ _) Hc); reflexivity).
        assert (Hvso : exists rds, vote_store_ok (es_syncs st) c gen (es_slots st vs) = Some rds /\
                                   forallb (fun '(rr, k) => (rr =? c) && (k <=? length (es_syncs st))) rds = true).
        { unfold vote_store_ok; rewrite Vw, Vr; destruct (sl_owner (es_slots st vs)) as [|?|? ?|?|?|fb]; try contradiction.
          - exists []; split; reflexivity.
          - destruct Vown as (Fr & Fg & Frd).
            assert (Hfg : fb_gen fb < gen) by (apply (Fg g gen ltac:(lia) Hg); apply Hin_epi; left; reflexivity).
            rewrite Fr, Nat.eqb_refl, (proj2 (Nat.ltb_lt _ _) Hfg); cbn [andb].
            assert (Hall_s : forallb (fun '(rr, k) => synced_since (es_syncs st) k rr c) (fb_readers fb) = true).
            { rewrite forallb_forall in Frd |- *; intros [rr k] Hin; specialize (Frd (rr, k) Hin); repeat rewrite andb_true_iff in Frd; tauto. }
            rewrite Hall_s; exists (fb_readers fb); split; [reflexivity|].
            rewrite forallb_forall in Frd |- *; intros [rr k] Hin; specialize (Frd (rr, k) Hin); repeat rewrite andb_true_iff in Frd; repeat rewrite andb_true_iff; tauto. }
        destruct Hvso as (rds & Hvso & Hrds_ok).
        set (fb1 := mk_flag_bank c gen (length (es_syncs st)) rds).
        set (st1 := upd_slot st vs (flag_slot fb1)).
        assert (Hs1 : epoch_step st av1 = Some st1)
          by (rewrite epoch_step_unfold_wf by exact Hwf_v1; unfold av1; cbn [epoch_step_core]; rewrite Hvso; reflexivity).
        assert (Hnm1 : needs_met st ks av1 = true)
          by (unfold av1; cbn [needs_met]; unfold knows_writer, knows_readers; rewrite Vw, Vr; reflexivity).
        (* Step v2: ActBarSync (cons_bar c) [c] 128 *)
        set (ab := ActBarSync (cons_bar c) [c] 128).
        assert (Hwf_b1 : act_wf st1 ab = true).
        { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, role_threads_sum, ab; unfold st1; cbn [es_n_roles es_role_threads upd_slot];
          rewrite Hnr, Hth, layout_ok_pc by exact Hwf; cbn [forallb nodupb nat_in_list fold_right negb]; unfold pc_threads;
          rewrite (proj2 (Nat.ltb_lt _ _) Hbar_lt), (proj2 (Nat.ltb_lt _ _) Hc_lt), (proj2 (Nat.ltb_lt _ _) Hc); reflexivity. }
        set (st2 := bar_sync_apply (bar_bind st1 (cons_bar c) [c] 128) [c]).
        assert (Hs2 : epoch_step st1 ab = Some st2).
        { rewrite epoch_step_unfold_wf by exact Hwf_b1; unfold ab; cbn [epoch_step_core].
          destruct Hbr_c as [E|E]; [rewrite (bar_ok_fresh st1 _ _ _ E)|rewrite (bar_ok_bound_same st1 _ _ _ E)]; reflexivity. }
        set (ks2 := teach st1 st2 ks ab).
        (* Step v3: ActVoteRead c vs 4 gen *)
        set (av3 := ActVoteRead c vs 4 gen).
        assert (Hwf_v3 : act_wf st2 av3 = true).
        { pose proof (bar_sync_keeps_queues (bar_bind st1 (cons_bar c) [c] 128) [c]) as Hbk; destruct (Hbk 0) as (_ & _ & _ & _ & _ & _ & _ & _ & Bnr & Bns & Bth).
          unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, slot_ok, av3; unfold st2; rewrite Bnr, Bns, Bth;
          unfold bar_bind; destruct (es_bars st1 (cons_bar c)); unfold st1; cbn [es_n_roles es_n_slots es_role_threads upd_bar upd_slot];
          rewrite Hnr, Hns, Hth, layout_ok_pc by exact Hwf;
          rewrite (proj2 (Nat.ltb_lt _ _) Hc_lt), (proj2 (Nat.ltb_lt _ _) Hvs_lt); reflexivity. }
        assert (Hst2_meta : es_n_roles st2 = n_roles rp /\ es_n_slots st2 = pcr_n_slots rp /\ es_role_threads st2 = pc_threads rp /\
                            es_slots st2 = es_slots st1 /\ es_mbars st2 = es_mbars st /\ es_unfenced st2 = [] /\
                            es_syncs st2 = [c] :: es_syncs st /\
                            (forall b, b <> cons_bar c -> es_bars st2 b = es_bars st b) /\
                            es_bars st2 (cons_bar c) = Some ([c], 128) /\
                            (forall q, q <> c -> es_roles st2 q = es_roles st q) /\
                            (forall q0, rs_vc (es_roles st c) q0 <= rs_vc (es_roles st2 c) q0) /\
                            rs_wgmma_queue (es_roles st2 c) = [] /\ rs_wgmma_pending_smem (es_roles st2 c) = rs_wgmma_pending_smem (es_roles st c) /\
                            rs_wgmma_pending_regs (es_roles st2 c) = [] /\ rs_bulk_queue (es_roles st2 c) = [] /\ rs_bulk_pending (es_roles st2 c) = []).
        { pose proof (bar_sync_keeps_queues (bar_bind st1 (cons_bar c) [c] 128) [c]) as Hbk.
          destruct (Hbk c) as (Bq1 & Bq2 & Bq3 & Bsl & Bmb & _ & Bbr & Buf & Bnr & Bns & Bth); pose proof (bar_sync_apply_syncs (bar_bind st1 (cons_bar c) [c] 128) [c]) as Bsy.
          assert (Hbb : es_n_roles (bar_bind st1 (cons_bar c) [c] 128) = n_roles rp /\
                        es_n_slots (bar_bind st1 (cons_bar c) [c] 128) = pcr_n_slots rp /\
                        es_role_threads (bar_bind st1 (cons_bar c) [c] 128) = pc_threads rp /\
                        es_slots (bar_bind st1 (cons_bar c) [c] 128) = es_slots st1 /\
                        es_mbars (bar_bind st1 (cons_bar c) [c] 128) = es_mbars st /\
                        es_unfenced (bar_bind st1 (cons_bar c) [c] 128) = [] /\
                        es_syncs (bar_bind st1 (cons_bar c) [c] 128) = es_syncs st /\
                        es_roles (bar_bind st1 (cons_bar c) [c] 128) = es_roles st /\
                        (forall b, b <> cons_bar c -> es_bars (bar_bind st1 (cons_bar c) [c] 128) b = es_bars st b) /\
                        es_bars (bar_bind st1 (cons_bar c) [c] 128) (cons_bar c) = Some ([c], 128)).
          { unfold bar_bind; destruct Hbr_c as [E|E]; unfold st1; cbn [es_bars upd_slot]; rewrite E;
            [repeat split; try assumption; [intros b Hb; cbn [es_bars upd_bar]; rewrite (proj2 (Nat.eqb_neq b (cons_bar c)) Hb); reflexivity|cbn [es_bars upd_bar]; rewrite Nat.eqb_refl; reflexivity]
            |repeat split; try assumption; intros; reflexivity]. }
          destruct Hbb as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10); unfold st2.
          split; [congruence|split; [congruence|split; [congruence|split; [congruence|split; [congruence|split; [congruence|split; [rewrite Bsy, A7; reflexivity|]]]]]]].
          split; [intros b Hb; rewrite Bbr, A9 by exact Hb; reflexivity|split; [rewrite Bbr, A10; reflexivity|]].
          split; [intros q Hq; unfold bar_sync_apply; cbn [fold_left es_roles upd_role set_role_vc log_sync]; rewrite !(proj2 (Nat.eqb_neq q c) Hq), A8; reflexivity|].
          split; [intros q0; pose proof (bar_sync_vc_ge_any (bar_bind st1 (cons_bar c) [c] 128) [c] c c q0 (or_introl eq_refl) (or_introl eq_refl)); rewrite A8 in *; exact H|].
          split; [rewrite Bq1, A8; exact Hwq|split; [rewrite Bq2, A8; reflexivity|split; [rewrite Bq3, A8; exact Hpr|]]].
          unfold bar_sync_apply; cbn [fold_left es_roles upd_role set_role_vc log_sync]; rewrite Nat.eqb_refl; cbn [rs_bulk_queue rs_bulk_pending]; rewrite A8; split; assumption. }
        destruct Hst2_meta as (V2_1 & V2_2 & V2_3 & V2_4 & V2_5 & V2_6 & V2_7 & V2_8 & V2_9 & V2_10 & V2_11 & V2_12 & V2_13 & V2_14 & V2_15 & V2_16).
        set (fb2 := mk_flag_bank c gen (length (es_syncs st)) ((c, length (es_syncs st2)) :: rds)).
        set (st3 := upd_slot st2 vs (flag_slot fb2)).
        assert (Hs3 : epoch_step st2 av3 = Some st3).
        { rewrite epoch_step_unfold_wf by exact Hwf_v3; unfold av3; cbn [epoch_step_core]; rewrite V2_4; unfold st1; cbn [es_slots upd_slot]; rewrite Nat.eqb_refl;
          cbn [sl_owner sl_writer sl_readers sl_proxy flag_slot fb_role fb_gen fb_stamp fb_readers fb1];
          rewrite V2_3; unfold pc_threads; rewrite (proj2 (Nat.ltb_lt _ _) Hc), !Nat.eqb_refl, V2_7, synced_since_cons_here by (try lia; left; reflexivity); cbn [andb];
          unfold st3, fb2; rewrite V2_7; reflexivity. }
        assert (Hnm3 : needs_met st2 ks2 av3 = true)
          by (unfold av3; cbn [needs_met]; unfold knows_writer; rewrite V2_4; unfold st1; cbn [es_slots upd_slot]; rewrite Nat.eqb_refl; reflexivity).
        (* Step v4: ActBarSync (cons_bar c) [c] 128 *)
        set (st4 := bar_sync_apply (bar_bind st3 (cons_bar c) [c] 128) [c]).
        assert (Hwf_b4 : act_wf st3 ab = true)
          by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, role_threads_sum, ab, st3; cbn [es_n_roles es_role_threads upd_slot]; rewrite V2_1, V2_3, layout_ok_pc by exact Hwf; cbn [forallb nodupb nat_in_list fold_right negb]; unfold pc_threads; rewrite (proj2 (Nat.ltb_lt _ _) Hbar_lt), (proj2 (Nat.ltb_lt _ _) Hc_lt), (proj2 (Nat.ltb_lt _ _) Hc); reflexivity).
        assert (Hs4 : epoch_step st3 ab = Some st4)
          by (rewrite epoch_step_unfold_wf by exact Hwf_b4; unfold ab; cbn [epoch_step_core]; rewrite (bar_ok_bound_same st3 _ _ _ V2_9); reflexivity).
        set (ks4 := teach st3 st4 ks2 ab).
        assert (Hst4_meta : es_n_roles st4 = n_roles rp /\ es_n_slots st4 = pcr_n_slots rp /\ es_role_threads st4 = pc_threads rp /\
                            es_slots st4 = es_slots st3 /\ es_mbars st4 = es_mbars st /\ es_unfenced st4 = [] /\
                            es_syncs st4 = [c] :: [c] :: es_syncs st /\
                            (forall b, b <> cons_bar c -> es_bars st4 b = es_bars st b) /\
                            es_bars st4 (cons_bar c) = Some ([c], 128) /\
                            (forall q, q <> c -> es_roles st4 q = es_roles st q) /\
                            (forall q0, rs_vc (es_roles st2 c) q0 <= rs_vc (es_roles st4 c) q0) /\
                            rs_wgmma_queue (es_roles st4 c) = [] /\ rs_wgmma_pending_smem (es_roles st4 c) = rs_wgmma_pending_smem (es_roles st c) /\
                            rs_wgmma_pending_regs (es_roles st4 c) = [] /\ rs_bulk_queue (es_roles st4 c) = [] /\ rs_bulk_pending (es_roles st4 c) = []).
        { pose proof (bar_sync_keeps_queues (bar_bind st3 (cons_bar c) [c] 128) [c]) as Hbk.
          destruct (Hbk c) as (Bq1 & Bq2 & Bq3 & Bsl & Bmb & _ & Bbr & Buf & Bnr & Bns & Bth); pose proof (bar_sync_apply_syncs (bar_bind st3 (cons_bar c) [c] 128) [c]) as Bsy.
          assert (Ebb3 : bar_bind st3 (cons_bar c) [c] 128 = st3) by (unfold bar_bind, st3; cbn [es_bars upd_slot]; rewrite V2_9; reflexivity).
          rewrite Ebb3 in *; unfold st4; rewrite Ebb3.
          split; [rewrite Bnr; exact V2_1|split; [rewrite Bns; exact V2_2|split; [rewrite Bth; exact V2_3|split; [exact Bsl|split; [rewrite Bmb; exact V2_5|split; [rewrite Buf; exact V2_6|split; [rewrite Bsy; unfold st3; cbn [es_syncs upd_slot]; rewrite V2_7; reflexivity|]]]]]]].
          split; [intros b Hb; rewrite Bbr; unfold st3; cbn [es_bars upd_slot]; apply V2_8; exact Hb|split; [rewrite Bbr; exact V2_9|]].
          split; [intros q Hq; unfold bar_sync_apply; cbn [fold_left es_roles upd_role set_role_vc log_sync]; rewrite !(proj2 (Nat.eqb_neq q c) Hq); apply V2_10; exact Hq|].
          split; [intros q0; pose proof (bar_sync_vc_ge_any st3 [c] c c q0 (or_introl eq_refl) (or_introl eq_refl)); exact H|].
          split; [rewrite Bq1; exact V2_12|split; [rewrite Bq2; exact V2_13|split; [rewrite Bq3; exact V2_14|]]].
          unfold bar_sync_apply; cbn [fold_left es_roles upd_role set_role_vc log_sync]; rewrite Nat.eqb_refl; cbn [rs_bulk_queue rs_bulk_pending set_role_vc]; split; assumption. }
        destruct Hst4_meta as (V4_1 & V4_2 & V4_3 & V4_4 & V4_5 & V4_6 & V4_7 & V4_8 & V4_9 & V4_10 & V4_11 & V4_12 & V4_13 & V4_14 & V4_15 & V4_16).
        (* Knowledge analysis for ks -> ks2 -> ks4 *)
        assert (Hks4_o : forall q, q <> c -> kn_all ks4 q = kn_all ks q /\ kn_lead ks4 q = kn_lead ks q).
        { intros q Hq; unfold ks4, ks2, ab; cbn [teach set_kn kn_all kn_lead]; rewrite (proj2 (nat_in_list_false_iff q [c]) ltac:(cbn [In]; intuition congruence)); split; reflexivity. }
        assert (Hks4_c : forall f, count_of (kn_all ks c) f <= count_of (kn_all ks4 c) f /\
                                   count_of (kn_lead ks c) f <= count_of (kn_lead ks4 c) f /\
                                   count_of (kn_all ks4 c) f = count_of (kn_lead ks4 c) f /\
                                   own_epoch st2 c <= count_of (kn_all ks4 c) (FAcc c)).
        { intros f; unfold ks4, ks2, ab; cbn [teach set_kn kn_all kn_lead fold_left];
          rewrite (proj2 (nat_in_list_true_iff c [c]) (or_introl eq_refl)).
          assert (Hge2 : count_of (kn_lead ks c) f <= count_of (role_gives st1 ks c) f)
            by (unfold role_gives; eapply Nat.le_trans; [apply count_of_learn_ge|apply count_of_learn_ge]).
          assert (Hge4 : count_of (role_gives st1 ks c) f <= count_of (role_gives st3 (set_kn ks (fun r => if nat_in_list r [c] then know_join (role_gives st1 ks c) [] else kn_all ks r) (fun r => if nat_in_list r [c] then know_join (role_gives st1 ks c) [] else kn_lead ks r) (kn_now ks)) c) f).
          { eapply Nat.le_trans; [apply (count_of_join_ge_l (role_gives st1 ks c) [] f)|].
            unfold role_gives; cbn [kn_lead set_kn]; rewrite (proj2 (nat_in_list_true_iff c [c]) (or_introl eq_refl));
            eapply Nat.le_trans; [apply count_of_learn_ge|apply count_of_learn_ge]. }
          split; [eapply Nat.le_trans; [apply Hall_le|eapply Nat.le_trans; [exact Hge2|eapply Nat.le_trans; [exact Hge4|apply count_of_join_ge_l]]]|].
          split; [eapply Nat.le_trans; [exact Hge2|eapply Nat.le_trans; [exact Hge4|apply count_of_join_ge_l]]|].
          split; [reflexivity|].
          eapply Nat.le_trans; [|apply count_of_join_ge_l]; unfold role_gives; rewrite count_of_learn_same; unfold own_epoch, st3; cbn [es_roles upd_slot]; lia. }
        assert (Hcb4 : forall f, cur_bound st ks f <= cur_bound st4 ks4 f).
        { apply cur_bound_mono; [intros r0; unfold own_epoch; destruct (Nat.eq_dec r0 c) as [->|Hne]; [eapply Nat.le_trans; [apply V2_11|apply V4_11]|rewrite V4_10 by exact Hne; lia]
                                |intros r0; unfold ks4, ks2, ab; cbn; lia|intros m0; unfold phase_of; rewrite V4_5; lia]. }
        assert (Hkb4 : ks_bounded st4 ks4).
        { assert (Hrg1 : kbound (cur_bound st4 ks4) (role_gives st1 ks c)).
          { unfold role_gives; apply kbound_learn; [apply kbound_learn; [eapply kbound_mono; [exact Hcb4|apply (proj2 (proj1 Hkb c))]|cbn [cur_bound]; unfold ks4, ks2, ab; cbn; lia]|cbn [cur_bound]; unfold own_epoch, st1; cbn [es_roles upd_slot]; eapply Nat.le_trans; [apply V2_11|apply V4_11]]. }
          assert (Hrg3 : kbound (cur_bound st4 ks4) (role_gives st3 ks2 c)).
          { unfold role_gives; apply kbound_learn; [apply kbound_learn; [unfold ks2, ab; cbn [teach set_kn kn_lead fold_left]; rewrite (proj2 (nat_in_list_true_iff c [c]) (or_introl eq_refl)); apply kbound_join; [exact Hrg1|apply kbound_nil]|cbn [cur_bound]; unfold ks4, ks2, ab; cbn; lia]|cbn [cur_bound]; unfold own_epoch, st3; cbn [es_roles upd_slot]; apply V4_11]. }
          destruct Hkb as (Ba & Bm & Br); split.
          - intros r0; destruct (Nat.eq_dec r0 c) as [->|Hne];
              [unfold ks4, ab; cbn [teach set_kn kn_all kn_lead fold_left]; rewrite (proj2 (nat_in_list_true_iff c [c]) (or_introl eq_refl)); split; apply kbound_join; [exact Hrg3|apply kbound_nil|exact Hrg3|apply kbound_nil]
              |destruct (Hks4_o r0 Hne) as [A1 A2]; rewrite A1, A2; destruct (Ba r0); split; eapply kbound_mono; [exact Hcb4|assumption|exact Hcb4|assumption]].
          - split; [intros m0; unfold ks4, ks2, ab; cbn [teach set_kn kn_now kn_done]; destruct (Bm m0); split; eapply kbound_mono; [exact Hcb4|assumption|exact Hcb4|assumption]
                   |intros x0; unfold ks4, ks2, ab; cbn [teach set_kn kn_rf]; eapply kbound_mono; [exact Hcb4|apply Br]]. }
        assert (Hcpk4 : cons_priv_know (S g) st4 ks4 c).
        { split.
          - intros vs0 Evs0; assert (vs0 = vs) by congruence; subst vs0; unfold cons_vote_idle; rewrite V4_4; unfold st3; cbn [es_slots upd_slot]; rewrite Nat.eqb_refl;
            cbn [sl_writer sl_readers sl_proxy sl_owner flag_slot fb_role fb_gen fb_readers fb2];
            split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [exact Hgen_lt|]]]]].
            cbn [forallb]; rewrite Nat.eqb_refl, V4_7, V2_7; cbn [length];
            rewrite (proj2 (Nat.leb_le (S (length (es_syncs st))) (S (S (length (es_syncs st))))) ltac:(lia)), synced_since_cons_here by (cbn [length]; try lia; left; reflexivity); cbn [andb].
            rewrite forallb_forall in Hrds_ok |- *; intros [rr k0] Hin; specialize (Hrds_ok (rr, k0) Hin); apply andb_prop in Hrds_ok as [H1 H2]; apply Nat.eqb_eq in H1; subst rr; apply Nat.leb_le in H2;
            rewrite Nat.eqb_refl, (proj2 (Nat.leb_le k0 (S (S (length (es_syncs st))))) ltac:(lia)), synced_since_cons_here by (cbn [length]; try lia; left; reflexivity); reflexivity.
          - split; [exact V4_15|split; [exact V4_16|split; [|intro; right; exact V4_9]]].
            intros x Hx; assert (Hne : x <> vs) by (intro; subst; exact (proj2 (proj2 (proj2 (pcr_Hvote_ok rp Hwf c vs Hc Hit))) c Hc Hx)).
            assert (Esx : es_slots st4 x = es_slots st x) by (rewrite V4_4; unfold st3; cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq x vs) Hne), V2_4; unfold st1; cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq x vs) Hne); reflexivity).
            destruct (Hbi x Hx) as ((O0 & P0 & W10 & R10) & W20 & R20); rewrite Esx; split.
            + unfold bulk_slot_idle; rewrite Esx; split; [exact O0|split; [exact P0|split; [destruct (sl_writer (es_slots st x)) as [[wr we]|]; [destruct W10 as [-> Hle]; split; [reflexivity|eapply Nat.le_trans; [exact Hle|eapply Nat.le_trans; [apply V2_11|apply V4_11]]]|exact I]|intros rr re Hin; destruct (R10 rr re Hin) as [-> Hle]; split; [reflexivity|eapply Nat.le_trans; [exact Hle|eapply Nat.le_trans; [apply V2_11|apply V4_11]]]]]].
            + split; [destruct (sl_writer (es_slots st x)) as [[wr we]|]; [destruct W20 as [-> Hle]; split; [reflexivity|eapply Nat.le_trans; [exact Hle|apply (proj1 (Hks4_c (FAcc c)))]]|exact I]
                     |intros rr re Hin; destruct (R20 rr re Hin) as [-> Hle]; split; [reflexivity|eapply Nat.le_trans; [exact Hle|apply (proj1 (Hks4_c (FAcc c)))]]]. }
        set (p4 := pass_barrier (set_prog (pass_barrier (set_prog p c (ab :: av3 :: ab :: flat_map (epi_item_acts c) rest ++ tail)) [c]) c (ab :: flat_map (epi_item_acts c) rest ++ tail)) [c]).
        assert (Hp4_c : p4 c = flat_map (epi_item_acts c) rest ++ tail)
          by (unfold p4, pass_barrier, set_prog; rewrite (proj2 (nat_in_list_true_iff c [c]) (or_introl eq_refl)), Nat.eqb_refl; reflexivity).
        assert (Hp4_o : forall q, q <> c -> p4 q = p q)
          by (intros q Hq; unfold p4, pass_barrier, set_prog; rewrite (proj2 (nat_in_list_false_iff q [c]) ltac:(cbn [In]; intuition congruence)), (proj2 (Nat.eqb_neq q c) Hq); reflexivity).
        assert (Hk14 : ksched st ks p [(av1, act_phase st av1); (ab, act_phase st1 ab); (av3, act_phase st2 av3); (ab, act_phase st3 ab)] st4 ks4 p4).
        { econstructor; [eapply ReadyRole; [exact Hprog|reflexivity]|exact Hs1|exact Hnm1|].
          assert (Ht1 : teach st st1 ks av1 = ks) by reflexivity; rewrite Ht1.
          econstructor; [eapply ReadyBar; [discriminate|intros r [<-|[]]; eexists; unfold set_prog; rewrite Nat.eqb_refl; reflexivity]|exact Hs2|reflexivity|].
          fold ks2.
          econstructor; [eapply ReadyRole; [unfold pass_barrier; rewrite (proj2 (nat_in_list_true_iff c [c]) (or_introl eq_refl)); unfold set_prog; rewrite Nat.eqb_refl; reflexivity|reflexivity]|exact Hs3|exact Hnm3|].
          assert (Ht3 : teach st2 st3 ks2 av3 = ks2) by reflexivity; rewrite Ht3.
          eapply ksched_one; [eapply ReadyBar; [discriminate|intros r [<-|[]]; eexists; unfold set_prog; rewrite Nat.eqb_refl; reflexivity]|exact Hs4|reflexivity]. }
        destruct (IH (S g) st4 ks4 p4 tail Hg Hc ltac:(lia) ltac:(lia) ltac:(lia) Hfl'
                    ltac:(intros vs0 gen0 Hin; apply Hin_epi; right; exact Hin)
                    V4_1 V4_2 V4_3 V4_6
                    ltac:(intros x; rewrite V4_4; unfold st3; cbn [es_slots upd_slot]; destruct (Nat.eqb_spec x vs) as [->|Hne]; [cbn; discriminate|rewrite V2_4; unfold st1; cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq x vs) Hne); apply Hpx])
                    V4_12 V4_14 Hcpk4 ltac:(intros f; destruct (Hks4_c f) as (_ & _ & Heq & _); lia) Hkb4 Hp4_c)
          as (tr5 & st5 & ks5 & p5 & Hk5 & P5c & P5o & F1 & F2 & F3 & F4 & F5 & F6 & [pref F7] & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18 & F19 & F20 & F21 & F22 & F23 & F23b & F24 & F25).
        exists ([(av1, act_phase st av1); (ab, act_phase st1 ab); (av3, act_phase st2 av3); (ab, act_phase st3 ab)] ++ tr5), st5, ks5, p5.
        split; [eapply ksched_trans; [exact Hk14|exact Hk5]|split; [exact P5c|split; [intros q Hq; rewrite P5o, Hp4_o by exact Hq; reflexivity|]]].
        split; [exact F1|split; [exact F2|split; [exact F3|split; [congruence|split; [exact F5|split; [intros b Hb; rewrite F6, V4_8 by exact Hb; reflexivity|split; [exists (pref ++ [[c]; [c]]); rewrite F7, V4_7, <- app_assoc; reflexivity|]]]]]]].
        split; [exact F8|].
        split; [intros x Hnv Hnb; rewrite F9 by assumption; rewrite V4_4; unfold st3; cbn [es_slots upd_slot]; assert (Hnx : x <> vs) by (intro; subst; exact (Hnv Hit)); rewrite (proj2 (Nat.eqb_neq x vs) Hnx), V2_4; unfold st1; cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq x vs) Hnx); reflexivity|].
        split; [intros q Hq; rewrite F10, V4_10 by exact Hq; reflexivity|split; [intros q0; eapply Nat.le_trans; [apply V2_11|eapply Nat.le_trans; [apply V4_11|apply F11]]|]].
        split; [exact F12|split; [congruence|split; [exact F14|split; [exact F15|]]]].
        split; [intros q Hq; destruct (F16 q Hq) as (A1 & A2 & A3); destruct (Hks4_o q Hq) as [B1 B2]; split; [congruence|split; [congruence|exact A3]]|].
        split; [intros f; destruct (F17 f) as (A1 & A2 & A3); destruct (Hks4_c f) as (B1 & B2 & _); split; [lia|split; [lia|exact A3]]|].
        split; [exact F18|split; [exact F19|split; [exact F20|split; [exact F21|split; [exact F22|split; [exact F23|split; [exact F23b|split; [exact F24|exact F25]]]]]]]].
      + (* EpiBulk writes post_sc *)
        cbn [epi_item_acts epi_item_ok] in Hit, Hprog; cbn [epi_vote_count filter length] in Hvcnt, Hgc_v.
        destruct Hit as (Hw_ne & Hw_nd & Hw_fl & Hpost_sc).
        set (sls := map snd writes).
        assert (Hsls_ne : sls <> []) by (unfold sls; destruct writes; [contradiction|discriminate]).
        assert (Hsls_sub : forall x, In x sls -> In x (pcr_bulk_slots rp c)).
        { intros x Hx; unfold sls in Hx; apply in_map_iff in Hx as [pr [<- Hpr0]]; exact (proj2 (proj1 (Forall_forall _ _) Hw_fl pr Hpr0)). }
        assert (Hbar_lt : cons_bar c < 16)
          by (pose proof (pcr_Hpriv_bars rp Hwf ltac:(exists c; split; [exact Hc|right; destruct sls as [|x0 ?] eqn:Es; [contradiction|intro H0; pose proof (Hsls_sub x0 (or_introl eq_refl)) as Hx0; rewrite H0 in Hx0; contradiction]])); unfold cons_bar; lia).
        assert (Hth_c : es_role_threads st c = 128) by (rewrite Hth; unfold pc_threads; rewrite (proj2 (Nat.ltb_lt c (pcr_n_cons rp)) Hc); reflexivity).
        destruct Hcpk as (Hv_idle & Hqb1 & Hqb2 & Hbi & Hbr).
        assert (Hbr_c : es_bars st (cons_bar c) = None \/ es_bars st (cons_bar c) = Some ([c], 128)).
        { apply Hbr; right; destruct sls as [|x0 ?] eqn:Es; [contradiction|intro H0; pose proof (Hsls_sub x0 (or_introl eq_refl)) as Hx0; rewrite H0 in Hx0; contradiction]. }
        (* Step b1: generic writes via ksched_epi_bulk_writes *)
        rewrite <- !app_assoc in Hprog; cbn [app] in Hprog.
        set (tail_b1 := ActFenceProxyAsync c false :: ActBarSync (cons_bar c) [c] 128 ::
                        ActBulkStoreIssue c sls :: ActBulkCommit c :: ActBulkWait c 0 ::
                        ActBarSync (cons_bar c) [c] 128 :: post_sc ++ flat_map (epi_item_acts c) rest ++ tail).
        destruct (ksched_epi_bulk_writes c writes st ks p tail_b1 Hc Hnr Hns Hth Hwq Hpr Hw_nd Hw_fl
                    ltac:(intros x Hx; apply Hbi; apply Hsls_sub; exact Hx) Hprog)
          as (tr1 & st1 & p1 & Hk1 & Hp1c & Hp1o & B1 & B2 & B3 & B4 & B5 & B6 & B6s & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15).
        (* Step b2: ActFenceProxyAsync c false *)
        set (afp := ActFenceProxyAsync c false).
        assert (Hwf_fp : act_wf st1 afp = true)
          by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, afp; rewrite B1, B3, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hc_lt).
        set (st2 := set_unfenced (fence_proxy_fold c st1) []).
        destruct (fence_proxy_fold_meta c st1) as (FP1 & FP2 & FP3 & FP4 & FP5 & _ & FP7 & FP8 & _).
        assert (Hs2 : epoch_step st1 afp = Some st2)
          by (rewrite epoch_step_unfold_wf by exact Hwf_fp; unfold afp; cbn [epoch_step_core]; rewrite B6, Huf; reflexivity).
        set (ks2 := teach st1 st2 ks afp).
        set (pf2 := S (kn_fence ks c)).
        assert (Hsl2_in : forall x, In x sls ->
          bulk_slot_written st2 c x VisBoth OwnerNone /\
          exists we, sl_writer (es_slots st2 x) = Some (c, we) /\ we <= own_epoch st1 c /\ kn_px ks2 x = Some (c, pf2)).
        { intros x Hx; destruct (B15 x Hx) as [(O1 & P1 & [we [Sw1 Hwe1]] & R1) _];
          assert (Hxlt : x < es_n_slots st1) by (rewrite B2; exact (proj1 (Forall_forall _ _) (proj1 (proj2 (pcr_Hbulk_ok rp Hwf c Hc))) x (Hsls_sub x Hx)));
          unfold own_epoch in Hwe1;
          assert (Es2 : es_slots st2 x = mk_slot_record (Some (c, we)) [] VisBoth OwnerNone)
            by (unfold st2; cbn [es_slots set_unfenced]; rewrite fence_proxy_fold_slot, (proj2 (Nat.ltb_lt _ _) Hxlt); cbv zeta; rewrite P1, Sw1, Nat.eqb_refl, (proj2 (vc_happens_after_iff _ _ _) Hwe1), R1, O1; reflexivity);
          split; [unfold bulk_slot_written; rewrite Es2; cbn; repeat split; exists we; split; [reflexivity|rewrite FP4; exact Hwe1]
                 |exists we; split; [rewrite Es2; reflexivity|split; [exact Hwe1|unfold ks2, afp, pf2; cbn [teach set_fence fence_reads kn_px]; rewrite P1, Es2; reflexivity]]]. }
        assert (Hsl2_out : forall x, ~ In x sls -> es_slots st2 x = es_slots st x /\ kn_px ks2 x = kn_px ks x).
        { intros x Hni; unfold st2; cbn [es_slots set_unfenced]; rewrite fence_proxy_fold_slot; cbv zeta; rewrite B14 by exact Hni;
          assert (Epx_nd : sl_proxy (es_slots st x) <> VisGeneric) by (apply Hpx);
          split; [destruct (x <? es_n_slots st1); [destruct (sl_proxy (es_slots st x)) eqn:Epx; try reflexivity; contradiction|reflexivity]
                 |unfold ks2, afp; cbn [teach set_fence fence_reads kn_px]; rewrite B14 by exact Hni; destruct (sl_proxy (es_slots st x)) eqn:Epx; try reflexivity; contradiction]. }
        assert (Hrf2 : forall x0, kn_rf ks2 x0 = kn_rf ks x0)
          by (intros x0; unfold ks2, afp; cbn [teach set_fence fence_reads kn_rf]; rewrite B6, Huf; reflexivity).
        (* Step b3: ActBarSync (cons_bar c) [c] 128 *)
        set (ab := ActBarSync (cons_bar c) [c] 128).
        assert (Hwf_b3 : act_wf st2 ab = true)
          by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, role_threads_sum, ab, st2; cbn [es_n_roles es_role_threads set_unfenced]; rewrite FP1, FP3, B1, B3, layout_ok_pc by exact Hwf; cbn [forallb nodupb nat_in_list fold_right negb]; unfold pc_threads; rewrite (proj2 (Nat.ltb_lt _ _) Hbar_lt), (proj2 (Nat.ltb_lt _ _) Hc_lt), (proj2 (Nat.ltb_lt _ _) Hc); reflexivity).
        set (st3 := bar_sync_apply (bar_bind st2 (cons_bar c) [c] 128) [c]).
        assert (Hs3 : epoch_step st2 ab = Some st3).
        { rewrite epoch_step_unfold_wf by exact Hwf_b3; unfold ab; cbn [epoch_step_core];
          destruct Hbr_c as [E|E]; [rewrite (bar_ok_fresh st2 _ _ _ ltac:(unfold st2; cbn [es_bars set_unfenced]; rewrite FP7, B5; exact E))|rewrite (bar_ok_bound_same st2 _ _ _ ltac:(unfold st2; cbn [es_bars set_unfenced]; rewrite FP7, B5; exact E))]; reflexivity. }
        set (ks3 := teach st2 st3 ks2 ab).
        assert (Hst3_meta : es_n_roles st3 = n_roles rp /\ es_n_slots st3 = pcr_n_slots rp /\ es_role_threads st3 = pc_threads rp /\
                            es_slots st3 = es_slots st2 /\ es_mbars st3 = es_mbars st /\ es_unfenced st3 = [] /\
                            es_syncs st3 = [c] :: es_syncs st /\
                            (forall b, b <> cons_bar c -> es_bars st3 b = es_bars st b) /\
                            es_bars st3 (cons_bar c) = Some ([c], 128) /\
                            (forall q, q <> c -> es_roles st3 q = es_roles st q) /\
                            (forall q0, rs_vc (es_roles st1 c) q0 <= rs_vc (es_roles st3 c) q0) /\
                            rs_wgmma_queue (es_roles st3 c) = [] /\ rs_wgmma_pending_smem (es_roles st3 c) = rs_wgmma_pending_smem (es_roles st c) /\
                            rs_wgmma_pending_regs (es_roles st3 c) = [] /\ rs_bulk_queue (es_roles st3 c) = [] /\ rs_bulk_pending (es_roles st3 c) = []).
        { pose proof (bar_sync_keeps_queues (bar_bind st2 (cons_bar c) [c] 128) [c]) as Hbk.
          destruct (Hbk c) as (Bq1 & Bq2 & Bq3 & Bsl & Bmb & _ & Bbr & Buf & Bnr & Bns & Bth); pose proof (bar_sync_apply_syncs (bar_bind st2 (cons_bar c) [c] 128) [c]) as Bsy.
          assert (Hbb : es_n_roles (bar_bind st2 (cons_bar c) [c] 128) = n_roles rp /\
                        es_n_slots (bar_bind st2 (cons_bar c) [c] 128) = pcr_n_slots rp /\
                        es_role_threads (bar_bind st2 (cons_bar c) [c] 128) = pc_threads rp /\
                        es_slots (bar_bind st2 (cons_bar c) [c] 128) = es_slots st2 /\
                        es_mbars (bar_bind st2 (cons_bar c) [c] 128) = es_mbars st /\
                        es_unfenced (bar_bind st2 (cons_bar c) [c] 128) = [] /\
                        es_syncs (bar_bind st2 (cons_bar c) [c] 128) = es_syncs st /\
                        es_roles (bar_bind st2 (cons_bar c) [c] 128) = es_roles st1 /\
                        (forall b, b <> cons_bar c -> es_bars (bar_bind st2 (cons_bar c) [c] 128) b = es_bars st b) /\
                        es_bars (bar_bind st2 (cons_bar c) [c] 128) (cons_bar c) = Some ([c], 128)).
          { unfold bar_bind; destruct Hbr_c as [E|E]; unfold st2; cbn [es_bars set_unfenced]; rewrite FP7, B5, E;
            [cbn [es_n_roles es_n_slots es_role_threads es_slots es_mbars es_unfenced es_syncs es_roles es_bars upd_bar set_unfenced];
             rewrite FP1, FP2, FP3, FP4, FP5, FP7, FP8; repeat split; try congruence; [intros b Hb; destruct (Nat.eqb_spec b (cons_bar c)); [lia|exact (f_equal (fun f => f b) B5)]|rewrite Nat.eqb_refl; reflexivity]
            |cbn [es_n_roles es_n_slots es_role_threads es_slots es_mbars es_unfenced es_syncs es_roles es_bars set_unfenced];
             rewrite FP1, FP2, FP3, FP4, FP5, FP7, FP8; repeat split; try congruence]. }
          destruct Hbb as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10); unfold st3.
          split; [congruence|split; [congruence|split; [congruence|split; [congruence|split; [congruence|split; [congruence|split; [rewrite Bsy, A7; reflexivity|]]]]]]].
          split; [intros b Hb; rewrite Bbr, A9 by exact Hb; reflexivity|split; [rewrite Bbr, A10; reflexivity|]].
          split; [intros q Hq; unfold bar_sync_apply; cbn [fold_left es_roles upd_role set_role_vc log_sync]; rewrite !(proj2 (Nat.eqb_neq q c) Hq), A8; apply B7; exact Hq|].
          split; [intros q0; pose proof (bar_sync_vc_ge_any (bar_bind st2 (cons_bar c) [c] 128) [c] c c q0 (or_introl eq_refl) (or_introl eq_refl)); rewrite A8 in *; exact H|].
          split; [rewrite Bq1, A8; exact B9|split; [rewrite Bq2, A8; exact B10|split; [rewrite Bq3, A8; exact B11|]]].
          unfold bar_sync_apply; cbn [fold_left es_roles upd_role set_role_vc log_sync]; rewrite Nat.eqb_refl; cbn [rs_bulk_queue rs_bulk_pending set_role_vc]; rewrite A8; split; congruence. }
        destruct Hst3_meta as (B3_1 & B3_2 & B3_3 & B3_4 & B3_5 & B3_6 & B3_7 & B3_8 & B3_9 & B3_10 & B3_11 & B3_12 & B3_13 & B3_14 & B3_15 & B3_16).
        (* Step b4: ActBulkStoreIssue c sls *)
        set (abi := ActBulkStoreIssue c sls).
        assert (Hwf_bi : act_wf st3 abi = true).
        { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, slot_ok, abi; rewrite B3_1, B3_2, B3_3, layout_ok_pc by exact Hwf;
          rewrite (proj2 (Nat.ltb_lt _ _) Hc_lt); cbn [andb];
          apply forallb_forall; intros x Hx; apply Nat.ltb_lt; apply (proj1 (Forall_forall _ _) (proj1 (proj2 (pcr_Hbulk_ok rp Hwf c Hc)))); apply Hsls_sub; exact Hx. }
        set (fiss := fun (acc : epoch_state) (s0 : slot_id) =>
                       let sl := es_slots acc s0 in
                       upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (OwnerBulkStore c))).
        set (rs3c := es_roles st3 c).
        set (st4_pre := upd_role st3 c (mk_role_state (rs_vc rs3c) (rs_cp_queue rs3c) (rs_cp_pending rs3c)
                                          (rs_wgmma_queue rs3c) (rs_wgmma_pending_smem rs3c) (rs_wgmma_pending_regs rs3c)
                                          (rs_wgmma_touched_regs rs3c) (rs_bulk_queue rs3c) (sls ++ rs_bulk_pending rs3c))).
        set (st4 := fold_left fiss sls st4_pre).
        assert (Hs4 : epoch_step st3 abi = Some st4).
        { rewrite epoch_step_unfold_wf by exact Hwf_bi; unfold abi; cbn [epoch_step_core].
          assert (Hall : forallb (fun s0 =>
            proxy_async_ok (sl_proxy (es_slots st3 s0)) &&
            slot_owner_allows_bulk_store c (sl_owner (es_slots st3 s0)) &&
            slot_has_visible_writer (rs_vc (es_roles st3 c)) (es_slots st3 s0)) sls = true).
          { apply forallb_forall; intros x Hx; rewrite B3_4; destruct (Hsl2_in x Hx) as [(O2 & P2 & [we [Sw2 Hwe2]] & _) _];
            rewrite O2, P2; unfold proxy_async_ok, slot_owner_allows_bulk_store, slot_has_visible_writer; rewrite Sw2;
            apply vc_happens_after_iff; unfold own_epoch, st2 in Hwe2; cbn [es_roles set_unfenced] in Hwe2; rewrite FP4 in Hwe2; eapply Nat.le_trans; [exact Hwe2|apply B3_11]. }
          cbv zeta; rewrite Hall; reflexivity. }
        assert (Hnm4 : needs_met st3 ks3 abi = true).
        { unfold abi; cbn [needs_met]; apply forallb_forall; intros x Hx;
          destruct (Hsl2_in x Hx) as [_ [we [Sw2 [Hwe2 Hpx2]]]]; apply andb_true_intro; split.
          - unfold knows_writer, role_env; rewrite B3_1, B3_4, Sw2, (proj2 (Nat.eqb_neq c (n_roles rp)) ltac:(unfold n_roles; lia));
            apply knows_iff; unfold ks3, ab; cbn [teach set_kn kn_all fold_left]; rewrite (proj2 (nat_in_list_true_iff c [c]) (or_introl eq_refl));
            eapply Nat.le_trans; [|apply count_of_join_ge_l]; unfold role_gives; rewrite count_of_learn_same; unfold own_epoch, st2 in Hwe2 |- *; cbn [es_roles set_unfenced]; rewrite FP4; lia.
          - unfold knows_fence, role_env; rewrite B3_1, B3_4, Sw2, (proj2 (Nat.eqb_neq c (n_roles rp)) ltac:(unfold n_roles; lia));
            unfold ks3, ab; cbn [teach set_kn kn_px kn_all fold_left]; rewrite (proj2 (nat_in_list_true_iff c [c]) (or_introl eq_refl)), Hpx2; cbn [orb];
            apply knows_iff; eapply Nat.le_trans; [|apply count_of_join_ge_l]; unfold role_gives; rewrite count_of_learn_other by discriminate; rewrite count_of_learn_same;
            unfold ks2, afp, pf2; cbn [teach set_fence fence_reads kn_fence]; rewrite upd_same; lia. }
        assert (Hst4_meta : es_n_roles st4 = n_roles rp /\ es_n_slots st4 = pcr_n_slots rp /\ es_role_threads st4 = pc_threads rp /\
                            es_mbars st4 = es_mbars st /\ es_bars st4 = es_bars st3 /\ es_unfenced st4 = [] /\ es_syncs st4 = es_syncs st3 /\
                            es_roles st4 = es_roles st4_pre /\
                            (forall x, ~ In x sls -> es_slots st4 x = es_slots st2 x) /\
                            (forall x, In x sls -> es_slots st4 x = mk_slot_record (sl_writer (es_slots st2 x)) (sl_readers (es_slots st2 x)) (sl_proxy (es_slots st2 x)) (OwnerBulkStore c))).
        { assert (Hgen : forall l stx,
            es_n_roles (fold_left fiss l stx) = es_n_roles stx /\ es_n_slots (fold_left fiss l stx) = es_n_slots stx /\
            es_role_threads (fold_left fiss l stx) = es_role_threads stx /\ es_mbars (fold_left fiss l stx) = es_mbars stx /\
            es_bars (fold_left fiss l stx) = es_bars stx /\ es_unfenced (fold_left fiss l stx) = es_unfenced stx /\
            es_syncs (fold_left fiss l stx) = es_syncs stx /\ es_roles (fold_left fiss l stx) = es_roles stx /\
            (forall x, ~ In x l -> es_slots (fold_left fiss l stx) x = es_slots stx x) /\
            (forall x, In x l -> es_slots (fold_left fiss l stx) x = mk_slot_record (sl_writer (es_slots stx x)) (sl_readers (es_slots stx x)) (sl_proxy (es_slots stx x)) (OwnerBulkStore c))).
          { induction l as [|y ys IHy]; [intros stx; repeat split; try reflexivity; try (intros; reflexivity); intros x []|intros stx].
            cbn [fold_left]; destruct (IHy (fiss stx y)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10).
            split; [exact A1|split; [exact A2|split; [exact A3|split; [exact A4|split; [exact A5|split; [exact A6|split; [exact A7|split; [exact A8|]]]]]]]].
            split; [intros x Hni; cbn [In] in Hni; rewrite A9 by tauto; unfold fiss; cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq x y) ltac:(intro; apply Hni; left; congruence)); reflexivity|].
            intros x [<-|Hin]; [destruct (in_dec Nat.eq_dec y ys) as [Hin'|Hni']; [rewrite (A10 y Hin'); unfold fiss; cbn [es_slots upd_slot]; rewrite Nat.eqb_refl; reflexivity|rewrite (A9 y Hni'); unfold fiss; cbn [es_slots upd_slot]; rewrite Nat.eqb_refl; reflexivity]
                              |rewrite (A10 x Hin); unfold fiss; cbn [es_slots upd_slot]; destruct (Nat.eqb_spec x y) as [->|]; reflexivity]. }
          destruct (Hgen sls st4_pre) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10);
          unfold st4_pre in A1, A2, A3, A4, A5, A6, A7, A9, A10; cbn [es_n_roles es_n_slots es_role_threads es_mbars es_bars es_unfenced es_syncs es_slots upd_role] in A1, A2, A3, A4, A5, A6, A7, A9, A10;
          rewrite B3_1 in A1; rewrite B3_2 in A2; rewrite B3_3 in A3; rewrite B3_5 in A4; rewrite B3_6 in A6; rewrite B3_4 in A9, A10;
          repeat split; assumption. }
        destruct Hst4_meta as (B4_1 & B4_2 & B4_3 & B4_4 & B4_5 & B4_6 & B4_7 & B4_8 & B4_9 & B4_10).
        (* Step b5: ActBulkCommit c *)
        set (abc := ActBulkCommit c).
        assert (Hwf_bc : act_wf st4 abc = true)
          by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, abc; rewrite B4_1, B4_3, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hc_lt).
        set (rs4c := es_roles st4 c).
        set (st5 := upd_role st4 c (mk_role_state (rs_vc rs4c) (rs_cp_queue rs4c) (rs_cp_pending rs4c)
                                      (rs_wgmma_queue rs4c) (rs_wgmma_pending_smem rs4c) (rs_wgmma_pending_regs rs4c)
                                      (rs_wgmma_touched_regs rs4c) [sls] [])).
        assert (Hs5 : epoch_step st4 abc = Some st5).
        { rewrite epoch_step_unfold_wf by exact Hwf_bc; unfold abc; cbn [epoch_step_core].
          assert (Hbq4 : rs_bulk_queue (es_roles st4 c) = [] /\ rs_bulk_pending (es_roles st4 c) = sls)
            by (rewrite B4_8; unfold st4_pre; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_bulk_queue rs_bulk_pending]; unfold rs3c; rewrite B3_15, B3_16, app_nil_r; split; reflexivity).
          rewrite (proj1 Hbq4), (proj2 Hbq4); reflexivity. }
        (* Step b6: ActBulkWait c 0 *)
        set (abw := ActBulkWait c 0).
        assert (Hwf_bw : act_wf st5 abw = true)
          by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, abw, st5; cbn [es_n_roles es_role_threads upd_role]; rewrite B4_1, B4_3, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hc_lt).
        set (rs5c := es_roles st5 c).
        set (vc6 := vc_inc c (rs_vc rs5c)).
        set (st6_pre := upd_role st5 c (mk_role_state vc6 (rs_cp_queue rs5c) (rs_cp_pending rs5c)
                                          (rs_wgmma_queue rs5c) (rs_wgmma_pending_smem rs5c) (rs_wgmma_pending_regs rs5c)
                                          (rs_wgmma_touched_regs rs5c) [] [])).
        set (fwait := fun (acc : epoch_state) (s0 : slot_id) =>
                        let sl := es_slots acc s0 in
                        match sl_owner sl with
                        | OwnerBulkStore r' =>
                            if r' =? c then upd_slot acc s0 (mk_slot_record (sl_writer sl) (epoch_pair_add c (vc6 c) (sl_readers sl)) (sl_proxy sl) OwnerNone)
                            else acc
                        | _ => acc
                        end).
        set (st6 := fold_left fwait sls st6_pre).
        assert (Hs6 : epoch_step st5 abw = Some st6).
        { rewrite epoch_step_unfold_wf by exact Hwf_bw; unfold abw; cbn [epoch_step_core].
          change (es_roles st5 c) with rs5c.
          assert (Hr5b : rs_bulk_queue rs5c = [sls] /\ rs_bulk_pending rs5c = [])
            by (unfold rs5c, st5; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; split; reflexivity).
          rewrite (proj1 Hr5b), (proj2 Hr5b); cbn [length Nat.sub firstn skipn concat app]; rewrite app_nil_r; reflexivity. }
        assert (Hst6_meta : es_n_roles st6 = n_roles rp /\ es_n_slots st6 = pcr_n_slots rp /\ es_role_threads st6 = pc_threads rp /\
                            es_mbars st6 = es_mbars st /\ es_bars st6 = es_bars st3 /\ es_unfenced st6 = [] /\ es_syncs st6 = es_syncs st3 /\
                            es_roles st6 = es_roles st6_pre /\
                            (forall x, ~ In x sls -> es_slots st6 x = es_slots st2 x) /\
                            (forall x, In x sls ->
                              sl_writer (es_slots st6 x) = sl_writer (es_slots st2 x) /\
                              sl_proxy (es_slots st6 x) = sl_proxy (es_slots st2 x) /\
                              sl_owner (es_slots st6 x) = OwnerNone /\
                              (forall rr re, In (rr, re) (sl_readers (es_slots st6 x)) -> rr = c /\ re = vc6 c))).
        { assert (Hgen : forall l stx,
            NoDup l ->
            (forall x, In x l -> sl_owner (es_slots stx x) = OwnerBulkStore c) ->
            es_n_roles (fold_left fwait l stx) = es_n_roles stx /\ es_n_slots (fold_left fwait l stx) = es_n_slots stx /\
            es_role_threads (fold_left fwait l stx) = es_role_threads stx /\ es_mbars (fold_left fwait l stx) = es_mbars stx /\
            es_bars (fold_left fwait l stx) = es_bars stx /\ es_unfenced (fold_left fwait l stx) = es_unfenced stx /\
            es_syncs (fold_left fwait l stx) = es_syncs stx /\ es_roles (fold_left fwait l stx) = es_roles stx /\
            (forall x, ~ In x l -> es_slots (fold_left fwait l stx) x = es_slots stx x) /\
            (forall x, In x l ->
              sl_writer (es_slots (fold_left fwait l stx) x) = sl_writer (es_slots stx x) /\
              sl_proxy (es_slots (fold_left fwait l stx) x) = sl_proxy (es_slots stx x) /\
              sl_owner (es_slots (fold_left fwait l stx) x) = OwnerNone /\
              (forall rr re, In (rr, re) (sl_readers (es_slots (fold_left fwait l stx) x)) ->
                (rr = c /\ re = vc6 c) \/ In (rr, re) (sl_readers (es_slots stx x))))).
          { induction l as [|y ys IHy].
            - intros stx _ _; split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [intros; reflexivity|intros x0 H0; exact (False_ind _ H0)]]]]]]]]].
            - intros stx Hnd_l Hown_l.
            inversion Hnd_l as [|? ? Hny Hnd_ys]; subst.
            set (stx1 := upd_slot stx y (mk_slot_record (sl_writer (es_slots stx y)) (epoch_pair_add c (vc6 c) (sl_readers (es_slots stx y))) (sl_proxy (es_slots stx y)) OwnerNone)).
            assert (Hfw_y : fwait stx y = stx1)
              by (unfold fwait, stx1; rewrite (Hown_l y (or_introl eq_refl)), Nat.eqb_refl; reflexivity).
            cbn [fold_left]; rewrite Hfw_y.
            destruct (IHy stx1 Hnd_ys ltac:(intros x Hx; unfold stx1; cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq x y) ltac:(intro; subst; contradiction)); apply Hown_l; right; exact Hx))
              as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10).
            split; [exact A1|split; [exact A2|split; [exact A3|split; [exact A4|split; [exact A5|split; [exact A6|split; [exact A7|split; [exact A8|]]]]]]]].
            split; [intros x Hni; cbn [In] in Hni; rewrite A9 by tauto; unfold stx1; cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq x y) ltac:(intro; apply Hni; left; congruence)); reflexivity|].
            intros x [<-|Hin];
              [rewrite (A9 y Hny); unfold stx1; cbn [es_slots upd_slot]; rewrite Nat.eqb_refl; cbn [sl_writer sl_proxy sl_owner sl_readers]; split; [reflexivity|split; [reflexivity|split; [reflexivity|intros rr re H0; apply epoch_pair_add_in in H0; exact H0]]]
              |destruct (A10 x Hin) as (W & P0 & O & R); assert (Hxy : x <> y) by (intro; subst; contradiction); unfold stx1 in W, P0, R; cbn [es_slots upd_slot] in W, P0, R; rewrite (proj2 (Nat.eqb_neq x y) Hxy) in W, P0, R; split; [exact W|split; [exact P0|split; [exact O|exact R]]]]. }
          destruct (Hgen sls st6_pre Hw_nd ltac:(intros x Hx; unfold st6_pre, st5; cbn [es_slots upd_role]; rewrite (B4_10 x Hx); reflexivity)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10);
          fold st6 in A1, A2, A3, A4, A5, A6, A7, A8, A9, A10;
          unfold st6_pre, st5 in A1, A2, A3, A4, A5, A6, A7, A9, A10; cbn [es_n_roles es_n_slots es_role_threads es_mbars es_bars es_unfenced es_syncs es_slots upd_role] in A1, A2, A3, A4, A5, A6, A7, A9, A10;
          rewrite B4_1 in A1; rewrite B4_2 in A2; rewrite B4_3 in A3; rewrite B4_4 in A4; rewrite B4_5 in A5; rewrite B4_6 in A6; rewrite B4_7 in A7.
          split; [exact A1|split; [exact A2|split; [exact A3|split; [exact A4|split; [exact A5|split; [exact A6|split; [exact A7|split; [exact A8|]]]]]]]].
          split; [intros x Hni; rewrite (A9 x Hni); apply B4_9; exact Hni|].
          intros x Hx; destruct (A10 x Hx) as (W & P0 & O & R); rewrite (B4_10 x Hx) in W, P0, R; cbn [sl_writer sl_proxy sl_readers] in W, P0, R;
          split; [exact W|split; [exact P0|split; [exact O|intros rr re Hin; destruct (R rr re Hin) as [H1|H2]; [exact H1|destruct (Hsl2_in x Hx) as [(_ & _ & _ & R2) _]; rewrite R2 in H2; contradiction]]]]. }
        destruct Hst6_meta as (B6_1 & B6_2 & B6_3 & B6_4 & B6_5 & B6_6 & B6_7 & B6_8 & B6_9 & B6_10).
        (* Step b7: ActBarSync (cons_bar c) [c] 128 *)
        set (st7 := bar_sync_apply (bar_bind st6 (cons_bar c) [c] 128) [c]).
        assert (Hwf_b7 : act_wf st6 ab = true)
          by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, role_threads_sum, ab; rewrite B6_1, B6_3, layout_ok_pc by exact Hwf; cbn [forallb nodupb nat_in_list fold_right negb]; unfold pc_threads; rewrite (proj2 (Nat.ltb_lt _ _) Hbar_lt), (proj2 (Nat.ltb_lt _ _) Hc_lt), (proj2 (Nat.ltb_lt _ _) Hc); reflexivity).
        assert (Hs7 : epoch_step st6 ab = Some st7)
          by (rewrite epoch_step_unfold_wf by exact Hwf_b7; unfold ab; cbn [epoch_step_core]; rewrite (bar_ok_bound_same st6 _ _ _ ltac:(rewrite B6_5; exact B3_9)); reflexivity).
        set (ks7 := teach st6 st7 ks3 ab).
        assert (Ebb6 : bar_bind st6 (cons_bar c) [c] 128 = st6) by (unfold bar_bind; rewrite B6_5, B3_9; reflexivity).
        assert (Hvc6_eq : rs_vc (es_roles st6 c) = vc6) by (rewrite B6_8; unfold st6_pre; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity).
        assert (Hvc5_eq : rs_vc (es_roles st5 c) = rs_vc (es_roles st3 c))
          by (unfold st5; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc]; unfold rs4c; rewrite B4_8; unfold st4_pre; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity).
        assert (Hvc6_ge : forall q0, rs_vc (es_roles st3 c) q0 <= vc6 q0) by (intros q0; unfold vc6, rs5c; rewrite Hvc5_eq; apply vc_inc_ge).
        assert (Hst7_meta : es_n_roles st7 = n_roles rp /\ es_n_slots st7 = pcr_n_slots rp /\ es_role_threads st7 = pc_threads rp /\
                            es_slots st7 = es_slots st6 /\ es_mbars st7 = es_mbars st /\ es_unfenced st7 = [] /\
                            es_syncs st7 = [c] :: [c] :: es_syncs st /\
                            (forall b, b <> cons_bar c -> es_bars st7 b = es_bars st b) /\
                            es_bars st7 (cons_bar c) = Some ([c], 128) /\
                            (forall q, q <> c -> es_roles st7 q = es_roles st q) /\
                            (forall q0, vc6 q0 <= rs_vc (es_roles st7 c) q0) /\
                            rs_wgmma_queue (es_roles st7 c) = [] /\ rs_wgmma_pending_smem (es_roles st7 c) = rs_wgmma_pending_smem (es_roles st c) /\
                            rs_wgmma_pending_regs (es_roles st7 c) = [] /\ rs_bulk_queue (es_roles st7 c) = [] /\ rs_bulk_pending (es_roles st7 c) = []).
        { pose proof (bar_sync_keeps_queues st6 [c]) as Hbk; destruct (Hbk c) as (Bq1 & Bq2 & Bq3 & Bsl & Bmb & _ & Bbr & Buf & Bnr & Bns & Bth); pose proof (bar_sync_apply_syncs st6 [c]) as Bsy.
          unfold st7; rewrite Ebb6; split; [congruence|split; [congruence|split; [congruence|split; [exact Bsl|split; [congruence|split; [congruence|split; [rewrite Bsy, B6_7, B3_7; reflexivity|]]]]]]].
          split; [intros b Hb; rewrite Bbr, B6_5; apply B3_8; exact Hb|split; [rewrite Bbr, B6_5; exact B3_9|]].
          split; [intros q Hq; unfold bar_sync_apply; cbn [fold_left es_roles upd_role set_role_vc log_sync]; rewrite !(proj2 (Nat.eqb_neq q c) Hq), B6_8; unfold st6_pre, st5; cbn [es_roles upd_role]; rewrite !(proj2 (Nat.eqb_neq q c) Hq), B4_8; unfold st4_pre; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq q c) Hq); apply B3_10; exact Hq|].
          split; [intros q0; pose proof (bar_sync_vc_ge_any st6 [c] c c q0 (or_introl eq_refl) (or_introl eq_refl)); rewrite Hvc6_eq in H; exact H|].
          assert (Hqs6 : rs_wgmma_queue (es_roles st6 c) = [] /\ rs_wgmma_pending_smem (es_roles st6 c) = rs_wgmma_pending_smem (es_roles st c) /\
                         rs_wgmma_pending_regs (es_roles st6 c) = [] /\ rs_bulk_queue (es_roles st6 c) = [] /\ rs_bulk_pending (es_roles st6 c) = []).
          { rewrite B6_8; unfold st6_pre; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_bulk_queue rs_bulk_pending];
            unfold rs5c, st5; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs];
            unfold rs4c; rewrite B4_8; unfold st4_pre; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs];
            unfold rs3c; repeat split; assumption. }
          destruct Hqs6 as (Q1 & Q2 & Q3 & Q4 & Q5); split; [congruence|split; [congruence|split; [congruence|]]];
          unfold bar_sync_apply; cbn [fold_left es_roles upd_role set_role_vc log_sync]; rewrite Nat.eqb_refl; cbn [rs_bulk_queue rs_bulk_pending set_role_vc]; split; assumption. }
        destruct Hst7_meta as (B7_1 & B7_2 & B7_3 & B7_4 & B7_5 & B7_6 & B7_7 & B7_8 & B7_9 & B7_10 & B7_11 & B7_12 & B7_13 & B7_14 & B7_15 & B7_16).
        (* Knowledge analysis for ks -> ks2 -> ks3 -> ks7 *)
        assert (Hks7_o : forall q, q <> c -> kn_all ks7 q = kn_all ks q /\ kn_lead ks7 q = kn_lead ks q /\ kn_fence ks7 q = kn_fence ks q).
        { intros q Hq; unfold ks7, ks3, ks2, ab, afp; cbn [teach set_kn set_fence fence_reads kn_all kn_lead kn_fence];
          rewrite (proj2 (nat_in_list_false_iff q [c]) ltac:(cbn [In]; intuition congruence)), upd_other by exact Hq; repeat split. }
        assert (Hks7_fn : kn_fence ks7 c = pf2)
          by (unfold ks7, ks3, ks2, ab, afp, pf2; cbn [teach set_kn set_fence fence_reads kn_fence]; rewrite upd_same; reflexivity).
        assert (Hks7_c : forall f, count_of (kn_all ks c) f <= count_of (kn_all ks7 c) f /\
                                   count_of (kn_lead ks c) f <= count_of (kn_lead ks7 c) f /\
                                   count_of (kn_all ks7 c) f = count_of (kn_lead ks7 c) f /\
                                   vc6 c <= count_of (kn_all ks7 c) (FAcc c)).
        { intros f; unfold ks7, ks3, ab; cbn [teach set_kn kn_all kn_lead fold_left]; rewrite (proj2 (nat_in_list_true_iff c [c]) (or_introl eq_refl)).
          assert (Hge2 : count_of (kn_lead ks c) f <= count_of (role_gives st2 ks2 c) f)
            by (unfold role_gives; assert (El2 : kn_lead ks2 c = kn_lead ks c) by reflexivity; rewrite El2; eapply Nat.le_trans; [apply count_of_learn_ge|apply count_of_learn_ge]).
          assert (Hge6 : count_of (role_gives st2 ks2 c) f <= count_of (role_gives st6 (set_kn ks2 (fun r => if nat_in_list r [c] then know_join (role_gives st2 ks2 c) [] else kn_all ks2 r) (fun r => if nat_in_list r [c] then know_join (role_gives st2 ks2 c) [] else kn_lead ks2 r) (kn_now ks2)) c) f).
          { eapply Nat.le_trans; [apply (count_of_join_ge_l (role_gives st2 ks2 c) [] f)|].
            unfold role_gives; cbn [kn_lead set_kn]; rewrite (proj2 (nat_in_list_true_iff c [c]) (or_introl eq_refl));
            eapply Nat.le_trans; [apply count_of_learn_ge|apply count_of_learn_ge]. }
          split; [eapply Nat.le_trans; [apply Hall_le|eapply Nat.le_trans; [exact Hge2|eapply Nat.le_trans; [exact Hge6|apply count_of_join_ge_l]]]|].
          split; [eapply Nat.le_trans; [exact Hge2|eapply Nat.le_trans; [exact Hge6|apply count_of_join_ge_l]]|].
          split; [reflexivity|eapply Nat.le_trans; [|apply count_of_join_ge_l]; unfold role_gives; rewrite count_of_learn_same; unfold own_epoch; rewrite Hvc6_eq; lia]. }
        assert (Hcb7 : forall f, cur_bound st ks f <= cur_bound st7 ks7 f).
        { apply cur_bound_mono; [intros r0; unfold own_epoch; destruct (Nat.eq_dec r0 c) as [->|Hne]; [eapply Nat.le_trans; [apply B8|eapply Nat.le_trans; [apply B3_11|eapply Nat.le_trans; [apply Hvc6_ge|apply B7_11]]]|rewrite B7_10 by exact Hne; lia]
                                |intros r0; destruct (Nat.eq_dec r0 c) as [->|Hne]; [rewrite Hks7_fn; unfold pf2; lia|rewrite (proj2 (proj2 (Hks7_o r0 Hne))); lia]
                                |intros m0; unfold phase_of; rewrite B7_5; lia]. }
        assert (Hkb7 : ks_bounded st7 ks7).
        { assert (Hrg2 : kbound (cur_bound st7 ks7) (role_gives st2 ks2 c)).
          { unfold role_gives; apply kbound_learn; [apply kbound_learn; [eapply kbound_mono; [exact Hcb7|apply (proj2 (proj1 Hkb c))]|cbn [cur_bound]; rewrite Hks7_fn; unfold ks2, afp, pf2; cbn [teach set_fence fence_reads kn_fence]; rewrite upd_same; lia]|cbn [cur_bound]; unfold own_epoch, st2; cbn [es_roles set_unfenced]; rewrite FP4; eapply Nat.le_trans; [apply B3_11|eapply Nat.le_trans; [apply Hvc6_ge|apply B7_11]]]. }
          assert (Hrg6 : kbound (cur_bound st7 ks7) (role_gives st6 ks3 c)).
          { unfold role_gives; apply kbound_learn; [apply kbound_learn; [unfold ks3, ab; cbn [teach set_kn kn_lead fold_left]; rewrite (proj2 (nat_in_list_true_iff c [c]) (or_introl eq_refl)); apply kbound_join; [exact Hrg2|apply kbound_nil]|cbn [cur_bound]; rewrite Hks7_fn; unfold ks3, ks2, ab, afp, pf2; cbn [teach set_kn set_fence fence_reads kn_fence]; rewrite upd_same; lia]|cbn [cur_bound]; unfold own_epoch; rewrite Hvc6_eq; apply B7_11]. }
          destruct Hkb as (Ba & Bm & Br); split.
          - intros r0; destruct (Nat.eq_dec r0 c) as [->|Hne];
              [unfold ks7, ab; cbn [teach set_kn kn_all kn_lead fold_left]; rewrite (proj2 (nat_in_list_true_iff c [c]) (or_introl eq_refl)); split; apply kbound_join; [exact Hrg6|apply kbound_nil|exact Hrg6|apply kbound_nil]
              |destruct (Hks7_o r0 Hne) as (A1 & A2 & _); rewrite A1, A2; destruct (Ba r0); split; eapply kbound_mono; [exact Hcb7|assumption|exact Hcb7|assumption]].
          - split; [intros m0; unfold ks7, ks3, ks2, ab, afp; cbn [teach set_kn set_fence fence_reads kn_now kn_done]; destruct (Bm m0); split; eapply kbound_mono; [exact Hcb7|assumption|exact Hcb7|assumption]
                   |intros x0; assert (Erf7 : kn_rf ks7 x0 = kn_rf ks x0) by (unfold ks7, ks3, ab; cbn [teach set_kn kn_rf]; apply Hrf2); rewrite Erf7; eapply kbound_mono; [exact Hcb7|apply Br]]. }
        (* Step b8: post_sc *)
        set (p7 := pass_barrier (set_prog (set_prog (set_prog (pass_barrier (set_prog p1 c (ab :: abi :: abc :: abw :: ab :: post_sc ++ flat_map (epi_item_acts c) rest ++ tail)) [c]) c (abc :: abw :: ab :: post_sc ++ flat_map (epi_item_acts c) rest ++ tail)) c (abw :: ab :: post_sc ++ flat_map (epi_item_acts c) rest ++ tail)) c (ab :: post_sc ++ flat_map (epi_item_acts c) rest ++ tail)) [c]).
        assert (Hp7_c : p7 c = post_sc ++ flat_map (epi_item_acts c) rest ++ tail)
          by (unfold p7, pass_barrier, set_prog; rewrite (proj2 (nat_in_list_true_iff c [c]) (or_introl eq_refl)), Nat.eqb_refl; reflexivity).
        assert (Hp7_o : forall q, q <> c -> p7 q = p1 q)
          by (intros q Hq; unfold p7, pass_barrier, set_prog; rewrite (proj2 (nat_in_list_false_iff q [c]) ltac:(cbn [In]; intuition congruence)), (proj2 (Nat.eqb_neq q c) Hq); reflexivity).
        assert (Hk17 : ksched st ks p (tr1 ++ [(afp, act_phase st1 afp); (ab, act_phase st2 ab); (abi, act_phase st3 abi); (abc, act_phase st4 abc); (abw, act_phase st5 abw); (ab, act_phase st6 ab)]) st7 ks7 p7).
        { eapply ksched_trans; [exact Hk1|].
          econstructor; [eapply ReadyRole; [exact Hp1c|reflexivity]|exact Hs2|reflexivity|]. fold ks2.
          econstructor; [eapply ReadyBar; [discriminate|intros r [<-|[]]; eexists; unfold set_prog; rewrite Nat.eqb_refl; reflexivity]|exact Hs3|reflexivity|]. fold ks3.
          econstructor; [eapply ReadyRole; [unfold pass_barrier; rewrite (proj2 (nat_in_list_true_iff c [c]) (or_introl eq_refl)); unfold set_prog; rewrite Nat.eqb_refl; reflexivity|reflexivity]|exact Hs4|exact Hnm4|].
          assert (Ht4 : teach st3 st4 ks3 abi = ks3) by reflexivity; rewrite Ht4.
          econstructor; [eapply ReadyRole; [unfold set_prog; rewrite Nat.eqb_refl; reflexivity|reflexivity]|exact Hs5|reflexivity|].
          assert (Ht5 : teach st4 st5 ks3 abc = ks3) by reflexivity; rewrite Ht5.
          econstructor; [eapply ReadyRole; [unfold set_prog; rewrite Nat.eqb_refl; reflexivity|reflexivity]|exact Hs6|reflexivity|].
          assert (Ht6 : teach st5 st6 ks3 abw = ks3) by reflexivity; rewrite Ht6.
          eapply ksched_one; [eapply ReadyBar; [discriminate|intros r [<-|[]]; eexists; unfold set_prog; rewrite Nat.eqb_refl; reflexivity]|exact Hs7|reflexivity]. }
        destruct (ksched_sc_list c post_sc st7 ks7 p7 (flat_map (epi_item_acts c) rest ++ tail)
                    B7_1 B7_3 Hc_lt Hpost_sc Hp7_c
                    ltac:(intros rg _; apply reg_in_flight_nil; assumption))
          as (tr8 & st8 & p8 & Hk8 & Hp8c & Hp8o & U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & U9 & _ & U6s & Ubq8).
        destruct (U8 c) as (Uv8 & Uq8 & Ups8 & Upr8); destruct (Ubq8 c) as [Ub8_1 Ub8_2].
        assert (Hcb8 : forall f, cur_bound st7 ks7 f = cur_bound st8 ks7 f)
          by (intros [r0|r0|m0]; cbn [cur_bound]; [unfold own_epoch; destruct (U8 r0) as [V _]; congruence|reflexivity|unfold phase_of; rewrite U5; reflexivity]).
        assert (Hkb8 : ks_bounded st8 ks7) by (eapply ks_bounded_cur_mono; [intros f; rewrite Hcb8; lia|exact Hkb7]).
        assert (Hcpk8 : cons_priv_know g_cur st8 ks7 c).
        { split.
          - intros vs Evs; assert (Hniv : ~ In vs sls) by (intro Hin; apply Hsls_sub in Hin; exact (proj2 (proj2 (proj2 (pcr_Hvote_ok rp Hwf c vs Hc Evs))) c Hc Hin)).
            assert (Esv : es_slots st8 vs = es_slots st vs) by (rewrite U4, B7_4, (B6_9 vs Hniv); exact (proj1 (Hsl2_out vs Hniv))).
            destruct (Hv_idle vs Evs) as (W & R & Px & Ow); unfold cons_vote_idle; rewrite Esv; split; [exact W|split; [exact R|split; [exact Px|]]].
            destruct (sl_owner (es_slots st vs)) as [|?|? ?|?|?|fb]; try exact Ow; destruct Ow as (Fr & Fg & Frd); split; [exact Fr|split; [exact Fg|]].
            rewrite U6s, B7_7; rewrite forallb_forall in Frd |- *; intros [rr k0] Hin; specialize (Frd (rr, k0) Hin); repeat rewrite andb_true_iff in Frd;
            destruct Frd as ((H1 & H2) & H3); apply Nat.leb_le in H2; repeat rewrite andb_true_iff; split; [split; [exact H1|cbn [length]; apply Nat.leb_le; lia]|apply synced_since_app with (pref := [[c]; [c]]); assumption].
          - split; [congruence|split; [congruence|split; [|intro; right; rewrite U6; exact B7_9]]].
            intros x Hx; rewrite U4, B7_4; destruct (in_dec Nat.eq_dec x sls) as [Hin|Hni].
            + destruct (B6_10 x Hin) as (W & P0 & O & R); destruct (Hsl2_in x Hin) as [(_ & P2 & [we [Sw2 Hwe2]] & _) _];
              assert (Hwe_le : we <= vc6 c) by (unfold st2 in Hwe2; cbn [es_roles set_unfenced] in Hwe2; rewrite FP4 in Hwe2; eapply Nat.le_trans; [exact Hwe2|eapply Nat.le_trans; [apply B3_11|apply Hvc6_ge]]);
              assert (Hvc6_le : vc6 c <= rs_vc (es_roles st8 c) c) by (rewrite Uv8; apply B7_11);
              assert (Hvc6_kn : vc6 c <= count_of (kn_all ks7 c) (FAcc c)) by (exact (proj2 (proj2 (proj2 (Hks7_c (FAcc c)))))).
              split; [unfold bulk_slot_idle; rewrite U4, B7_4, W, P0, O, Sw2, P2; split; [reflexivity|split; [discriminate|split; [split; [reflexivity|lia]|intros rr re H0; destruct (R rr re H0) as [-> ->]; split; [reflexivity|lia]]]]
                     |rewrite W, Sw2; split; [split; [reflexivity|lia]|intros rr re H0; destruct (R rr re H0) as [-> ->]; split; [reflexivity|lia]]].
            + rewrite (B6_9 x Hni), (proj1 (Hsl2_out x Hni)); destruct (Hbi x Hx) as ((O0 & P0 & W10 & R10) & W20 & R20);
              assert (Hv_le : rs_vc (es_roles st c) c <= rs_vc (es_roles st8 c) c) by (rewrite Uv8; eapply Nat.le_trans; [apply B8|eapply Nat.le_trans; [apply B3_11|eapply Nat.le_trans; [apply Hvc6_ge|apply B7_11]]]).
              split; [unfold bulk_slot_idle; rewrite U4, B7_4, (B6_9 x Hni), (proj1 (Hsl2_out x Hni)); split; [exact O0|split; [exact P0|split; [destruct (sl_writer (es_slots st x)) as [[wr we]|]; [destruct W10 as [-> Hle]; split; [reflexivity|lia]|exact I]|intros rr re H0; destruct (R10 rr re H0) as [-> Hle]; split; [reflexivity|lia]]]]
                     |split; [destruct (sl_writer (es_slots st x)) as [[wr we]|]; [destruct W20 as [-> Hle]; split; [reflexivity|eapply Nat.le_trans; [exact Hle|apply (proj1 (Hks7_c (FAcc c)))]]|exact I]
                             |intros rr re H0; destruct (R20 rr re H0) as [-> Hle]; split; [reflexivity|eapply Nat.le_trans; [exact Hle|apply (proj1 (Hks7_c (FAcc c)))]]]]. }
        destruct (IH g_cur st8 ks7 p8 tail Hg Hc Hgc Hgc_v Hvcnt Hfl'
                    ltac:(intros vs0 gen0 Hin; apply Hin_epi; right; exact Hin)
                    ltac:(congruence) ltac:(congruence) ltac:(congruence) ltac:(congruence)
                    ltac:(intros x; rewrite U4, B7_4; destruct (in_dec Nat.eq_dec x sls) as [Hin|Hni]; [destruct (B6_10 x Hin) as (_ & P0 & _); destruct (Hsl2_in x Hin) as [(_ & P2 & _) _]; rewrite P0, P2; discriminate|rewrite (B6_9 x Hni), (proj1 (Hsl2_out x Hni)); apply Hpx])
                    ltac:(congruence) ltac:(congruence) Hcpk8 ltac:(intros f; destruct (Hks7_c f) as (_ & _ & Heq & _); lia) Hkb8 Hp8c)
          as (tr9 & st9 & ks9 & p9 & Hk9 & P9c & P9o & F1 & F2 & F3 & F4 & F5 & F6 & [pref F7] & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18 & F19 & F20 & F21 & F22 & F23 & F23b & F24 & F25).
        exists ((tr1 ++ [(afp, act_phase st1 afp); (ab, act_phase st2 ab); (abi, act_phase st3 abi); (abc, act_phase st4 abc); (abw, act_phase st5 abw); (ab, act_phase st6 ab)]) ++ tr8 ++ tr9), st9, ks9, p9.
        split; [eapply ksched_trans; [exact Hk17|eapply ksched_trans; [exact Hk8|exact Hk9]]|split; [exact P9c|split; [intros q Hq; rewrite P9o, Hp8o, Hp7_o, Hp1o by exact Hq; reflexivity|]]].
        split; [exact F1|split; [exact F2|split; [exact F3|split; [congruence|split; [exact F5|split; [intros b Hb; rewrite F6, U6, B7_8 by exact Hb; reflexivity|split; [exists (pref ++ [[c]; [c]]); rewrite F7, U6s, B7_7, <- app_assoc; reflexivity|]]]]]]].
        split; [exact F8|].
        split; [intros x Hnv Hnb; rewrite F9, U4, B7_4 by assumption; assert (Hni : ~ In x sls) by (intro Hin; apply Hnb; apply Hsls_sub; exact Hin); rewrite (B6_9 x Hni); exact (proj1 (Hsl2_out x Hni))|].
        split; [intros q Hq; rewrite F10, U9, B7_10 by exact Hq; reflexivity|split; [intros q0; eapply Nat.le_trans; [apply B8|eapply Nat.le_trans; [apply B3_11|eapply Nat.le_trans; [apply Hvc6_ge|eapply Nat.le_trans; [apply B7_11|rewrite <- Uv8; apply F11]]]]|]].
        split; [exact F12|split; [congruence|split; [exact F14|split; [exact F15|]]]].
        split; [intros q Hq; destruct (F16 q Hq) as (A1 & A2 & A3); destruct (Hks7_o q Hq) as (B1o & B2o & B3o); split; [congruence|split; [congruence|congruence]]|].
        split; [intros f; destruct (F17 f) as (A1 & A2 & A3); destruct (Hks7_c f) as (B1c & B2c & _); split; [lia|split; [lia|exact A3]]|].
        split; [rewrite Hks7_fn in F18; unfold pf2 in F18; lia|split; [exact F19|split; [exact F20|split; [exact F21|split; [exact F22|split; [intros x0 Hnb; rewrite F23 by exact Hnb; unfold ks7, ks3, ab; cbn [teach set_kn kn_rf]; apply Hrf2|]]]]]].
        split; [intros x0 f0 n0 Hin; destruct (F23b x0 f0 n0 Hin) as [H0|H0]; [left; unfold ks7, ks3, ab in H0; cbn [teach set_kn kn_rf] in H0; rewrite Hrf2 in H0; exact H0|right; exact H0]|].
        split; [intros x Hnb; rewrite F24 by exact Hnb; unfold ks7, ks3, ab; cbn [teach set_kn kn_px]; exact (proj2 (Hsl2_out x ltac:(intro Hin; apply Hnb; apply Hsls_sub; exact Hin)))|exact F25].
      + (* EpiScratch sb pre_sc rds mid_sc post_sc *)
        cbn [epi_item_acts epi_item_ok] in Hit, Hprog; cbn [epi_vote_count filter length] in Hvcnt, Hgc_v.
        destruct Hit as (Hsb_in & Hpre_sc & Hrds_fl & Hmid_sc & Hpost_sc).
        assert (Hsb_lt : sb < pcr_n_slots rp) by (exact (proj1 (Forall_forall _ _) (proj1 (proj2 (pcr_Hbulk_ok rp Hwf c Hc))) sb Hsb_in)).
        assert (Hbar_lt : cons_bar c < 16)
          by (pose proof (pcr_Hpriv_bars rp Hwf ltac:(exists c; split; [exact Hc|right; intro H0; rewrite H0 in Hsb_in; exact Hsb_in])); unfold cons_bar; lia).
        destruct Hcpk as (Hv_idle & Hqb1 & Hqb2 & Hbi & Hbr).
        assert (Hbr_c : es_bars st (cons_bar c) = None \/ es_bars st (cons_bar c) = Some ([c], 128))
          by (apply Hbr; right; intro H0; rewrite H0 in Hsb_in; exact Hsb_in).
        rewrite <- !app_assoc in Hprog; cbn [app] in Hprog.
        set (ab := ActBarSync (cons_bar c) [c] 128).
        set (afp := ActFenceProxyAsync c false).
        (* Step s1: pre_sc *)
        set (tail1 := ActGenericWrite c sb :: ab ::
                      flat_map (fun sc => sc ++ [ActGenericRead c sb]) rds ++ mid_sc ++
                      afp :: ab :: post_sc ++ flat_map (epi_item_acts c) rest ++ tail).
        destruct (ksched_sc_list c pre_sc st ks p tail1 Hnr Hth Hc_lt Hpre_sc Hprog ltac:(intros rg _; apply reg_in_flight_nil; assumption))
          as (tr1 & st1 & p1 & Hk1 & Hp1c & Hp1o & S1_1 & S1_2 & S1_3 & S1_4 & S1_5 & S1_6 & S1_7 & S1_8 & S1_9 & _ & S1_s & S1_b).
        destruct (S1_8 c) as (Ev1 & Eq1 & Eps1 & Epr1); destruct (S1_b c) as [Eb1_1 Eb1_2].
        (* Step s2: ActGenericWrite c sb *)
        assert (Hwf_w : act_wf st1 (ActGenericWrite c sb) = true)
          by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, slot_ok; rewrite S1_1, S1_2, S1_3, Hnr, Hns, Hth, layout_ok_pc by exact Hwf;
              rewrite (proj2 (Nat.ltb_lt _ _) Hc_lt), (proj2 (Nat.ltb_lt _ _) Hsb_lt); reflexivity).
        destruct (Hbi sb Hsb_in) as ((Ho_sb & Hp_sb & Hw1_sb & Hr1_sb) & Hw2_sb & Hr2_sb).
        set (vc2 := vc_inc c (rs_vc (es_roles st1 c))).
        set (st2 := upd_slot (upd_role st1 c (set_role_vc (es_roles st1 c) vc2)) sb (mk_slot_record (Some (c, vc2 c)) [] VisGeneric OwnerNone)).
        assert (Hs2 : epoch_step st1 (ActGenericWrite c sb) = Some st2).
        { rewrite epoch_step_unfold_wf by exact Hwf_w; cbn [epoch_step_core].
          assert (Hwr : slot_writable_by (rs_vc (es_roles st1 c)) (es_slots st1 sb) = true).
          { rewrite S1_4, Ev1; unfold slot_writable_by; rewrite Ho_sb; cbn [slot_owner_is_none andb]; apply andb_true_iff; split.
            - unfold slot_writer_happens_before; destruct (sl_writer (es_slots st sb)) as [[wr we]|]; [destruct Hw1_sb as [-> Hwe]; apply vc_happens_after_iff; exact Hwe|reflexivity].
            - unfold slot_readers_happen_before; apply forallb_forall; intros [rr re] Hin; destruct (Hr1_sb rr re Hin) as [-> Hre]; apply vc_happens_after_iff; exact Hre. }
          rewrite Hwr; reflexivity. }
        assert (Hnm2 : needs_met st1 ks (ActGenericWrite c sb) = true).
        { cbn [needs_met]; apply andb_true_iff; split.
          - unfold knows_writer, role_env; rewrite S1_1, Hnr, S1_4; destruct (sl_writer (es_slots st sb)) as [[wr we]|]; [destruct Hw2_sb as [-> Hwe]; rewrite (proj2 (Nat.eqb_neq c (n_roles rp)) ltac:(lia)); apply knows_iff; exact Hwe|reflexivity].
          - unfold knows_readers; rewrite S1_4; apply forallb_forall; intros [rr re] Hin; cbn [fst snd]; destruct (Hr2_sb rr re Hin) as [-> Hre]; apply knows_iff; exact Hre. }
        (* Step s3: Bar1 *)
        assert (Hwf_b1 : act_wf st2 ab = true)
          by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, role_threads_sum, ab, st2; cbn [es_n_roles es_role_threads upd_slot upd_role]; rewrite S1_1, S1_3, Hnr, Hth, layout_ok_pc by exact Hwf; cbn [forallb nodupb nat_in_list fold_right negb]; unfold pc_threads; rewrite (proj2 (Nat.ltb_lt _ _) Hbar_lt), (proj2 (Nat.ltb_lt _ _) Hc_lt), (proj2 (Nat.ltb_lt _ _) Hc); reflexivity).
        set (st3 := bar_sync_apply (bar_bind st2 (cons_bar c) [c] 128) [c]).
        assert (Hs3 : epoch_step st2 ab = Some st3).
        { rewrite epoch_step_unfold_wf by exact Hwf_b1; unfold ab; cbn [epoch_step_core].
          destruct Hbr_c as [E|E]; [rewrite (bar_ok_fresh st2 _ _ _ ltac:(unfold st2; cbn; rewrite S1_6; exact E))|rewrite (bar_ok_bound_same st2 _ _ _ ltac:(unfold st2; cbn; rewrite S1_6; exact E))]; reflexivity. }
        set (ks3 := teach st2 st3 ks ab).
        assert (Hvc2_ge : forall q0, rs_vc (es_roles st c) q0 <= rs_vc (es_roles st2 c) q0)
          by (intros q0; unfold st2; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; unfold vc2; rewrite Ev1; apply vc_inc_ge).
        assert (Hst3_meta : es_n_roles st3 = n_roles rp /\ es_n_slots st3 = pcr_n_slots rp /\ es_role_threads st3 = pc_threads rp /\
                            es_slots st3 = es_slots st2 /\ es_mbars st3 = es_mbars st /\ es_unfenced st3 = [] /\
                            es_syncs st3 = [c] :: es_syncs st /\
                            (forall b, b <> cons_bar c -> es_bars st3 b = es_bars st b) /\
                            es_bars st3 (cons_bar c) = Some ([c], 128) /\
                            (forall q, q <> c -> es_roles st3 q = es_roles st q) /\
                            (forall q0, rs_vc (es_roles st2 c) q0 <= rs_vc (es_roles st3 c) q0) /\
                            rs_wgmma_queue (es_roles st3 c) = [] /\ rs_wgmma_pending_smem (es_roles st3 c) = rs_wgmma_pending_smem (es_roles st c) /\
                            rs_wgmma_pending_regs (es_roles st3 c) = [] /\ rs_bulk_queue (es_roles st3 c) = [] /\ rs_bulk_pending (es_roles st3 c) = []).
        { pose proof (bar_sync_keeps_queues (bar_bind st2 (cons_bar c) [c] 128) [c]) as Hbk.
          destruct (Hbk c) as (Bq1 & Bq2 & Bq3 & Bsl & Bmb & _ & Bbr & Buf & Bnr & Bns & Bth); pose proof (bar_sync_apply_syncs (bar_bind st2 (cons_bar c) [c] 128) [c]) as Bsy.
          assert (Hbb : es_n_roles (bar_bind st2 (cons_bar c) [c] 128) = n_roles rp /\
                        es_n_slots (bar_bind st2 (cons_bar c) [c] 128) = pcr_n_slots rp /\
                        es_role_threads (bar_bind st2 (cons_bar c) [c] 128) = pc_threads rp /\
                        es_slots (bar_bind st2 (cons_bar c) [c] 128) = es_slots st2 /\
                        es_mbars (bar_bind st2 (cons_bar c) [c] 128) = es_mbars st /\
                        es_unfenced (bar_bind st2 (cons_bar c) [c] 128) = [] /\
                        es_syncs (bar_bind st2 (cons_bar c) [c] 128) = es_syncs st /\
                        es_roles (bar_bind st2 (cons_bar c) [c] 128) = es_roles st2 /\
                        (forall b, b <> cons_bar c -> es_bars (bar_bind st2 (cons_bar c) [c] 128) b = es_bars st b) /\
                        es_bars (bar_bind st2 (cons_bar c) [c] 128) (cons_bar c) = Some ([c], 128)).
          { unfold bar_bind; destruct Hbr_c as [E|E]; unfold st2; cbn [es_bars upd_slot upd_role]; rewrite S1_6, E;
            [cbn [es_n_roles es_n_slots es_role_threads es_slots es_mbars es_unfenced es_syncs es_roles es_bars upd_bar upd_slot upd_role];
             repeat split; try congruence; [intros b Hb; destruct (Nat.eqb_spec b (cons_bar c)); [lia|exact (f_equal (fun f => f b) S1_6)]|rewrite Nat.eqb_refl; reflexivity]
            |cbn [es_n_roles es_n_slots es_role_threads es_slots es_mbars es_unfenced es_syncs es_roles es_bars upd_slot upd_role];
             repeat split; try congruence]. }
          destruct Hbb as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10); unfold st3.
          split; [congruence|split; [congruence|split; [congruence|split; [congruence|split; [congruence|split; [congruence|split; [rewrite Bsy, A7; reflexivity|]]]]]]].
          split; [intros b Hb; rewrite Bbr, A9 by exact Hb; reflexivity|split; [rewrite Bbr, A10; reflexivity|]].
          split; [intros q Hq; unfold bar_sync_apply; cbn [fold_left es_roles upd_role set_role_vc log_sync]; rewrite !(proj2 (Nat.eqb_neq q c) Hq), A8; unfold st2; cbn [es_roles upd_slot upd_role]; rewrite (proj2 (Nat.eqb_neq q c) Hq); apply S1_9; exact Hq|].
          split; [intros q0; pose proof (bar_sync_vc_ge_any (bar_bind st2 (cons_bar c) [c] 128) [c] c c q0 (or_introl eq_refl) (or_introl eq_refl)); rewrite A8 in *; exact H|].
          split; [rewrite Bq1, A8; unfold st2; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue set_role_vc]; congruence|split; [rewrite Bq2, A8; unfold st2; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_pending_smem set_role_vc]; exact Eps1|split; [rewrite Bq3, A8; unfold st2; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_pending_regs set_role_vc]; congruence|]]].
          unfold bar_sync_apply; cbn [fold_left es_roles upd_role set_role_vc log_sync]; rewrite Nat.eqb_refl; cbn [rs_bulk_queue rs_bulk_pending set_role_vc]; rewrite A8; unfold st2; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; cbn [rs_bulk_queue rs_bulk_pending set_role_vc]; split; congruence. }
        destruct Hst3_meta as (S3_1 & S3_2 & S3_3 & S3_4 & S3_5 & S3_6 & S3_7 & S3_8 & S3_9 & S3_10 & S3_11 & S3_12 & S3_13 & S3_14 & S3_15 & S3_16).
        assert (Hvc2_kn : vc2 c <= count_of (kn_all ks3 c) (FAcc c)).
        { unfold ks3, ab; cbn [teach set_kn kn_all fold_left]; rewrite (proj2 (nat_in_list_true_iff c [c]) (or_introl eq_refl));
          eapply Nat.le_trans; [|apply count_of_join_ge_l]; unfold role_gives; rewrite count_of_learn_same; unfold own_epoch, st2; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; lia. }
        (* Step s4: rds via ksched_epi_scr_rds *)
        set (p3 := pass_barrier (set_prog p1 c (ab :: flat_map (fun sc => sc ++ [ActGenericRead c sb]) rds ++ mid_sc ++ afp :: ab :: post_sc ++ flat_map (epi_item_acts c) rest ++ tail)) [c]).
        assert (Hp3c : p3 c = flat_map (fun sc => sc ++ [ActGenericRead c sb]) rds ++ mid_sc ++ afp :: ab :: post_sc ++ flat_map (epi_item_acts c) rest ++ tail)
          by (unfold p3, pass_barrier, set_prog; rewrite (proj2 (nat_in_list_true_iff c [c]) (or_introl eq_refl)), Nat.eqb_refl; reflexivity).
        assert (Hp3o : forall q, q <> c -> p3 q = p1 q)
          by (intros q Hq; unfold p3, pass_barrier, set_prog; rewrite (proj2 (nat_in_list_false_iff q [c]) ltac:(cbn [In]; intuition congruence)), (proj2 (Nat.eqb_neq q c) Hq); reflexivity).
        destruct (ksched_epi_scr_rds c sb (vc2 c) rds st3 ks3 p3 (mid_sc ++ afp :: ab :: post_sc ++ flat_map (epi_item_acts c) rest ++ tail)
                    Hc Hsb_in S3_1 S3_2 S3_3 S3_12 S3_14 Hrds_fl
                    ltac:(rewrite S3_4; unfold st2; cbn; rewrite Nat.eqb_refl; reflexivity)
                    ltac:(rewrite S3_4; unfold st2; cbn; rewrite Nat.eqb_refl; reflexivity)
                    ltac:(rewrite S3_4; unfold st2; cbn; rewrite Nat.eqb_refl; reflexivity)
                    ltac:(pose proof (S3_11 c) as H3c; unfold st2 in H3c; cbn [es_roles upd_slot upd_role] in H3c; rewrite Nat.eqb_refl in H3c; cbn [rs_vc set_role_vc] in H3c; exact H3c)
                    Hvc2_kn
                    ltac:(rewrite S3_4; unfold st2; cbn; rewrite Nat.eqb_refl; intros ? ? [])
                    ltac:(rewrite S3_6; intros ? ? []) Hp3c)
          as (tr4 & st4 & p4 & Hk4 & Hp4c & Hp4o & S4_1 & S4_2 & S4_3 & S4_4 & S4_5 & S4_6 & S4_7 & S4_8 & S4_9 & S4_10 & S4_11 & S4_12 & S4_13 & S4_14 & S4_15 & S4_16 & S4_17 & S4_18 & S4_19).
        (* Step s5: mid_sc *)
        destruct (ksched_sc_list c mid_sc st4 ks3 p4 (afp :: ab :: post_sc ++ flat_map (epi_item_acts c) rest ++ tail)
                    S4_1 S4_3 Hc_lt Hmid_sc Hp4c ltac:(intros rg _; apply reg_in_flight_nil; assumption))
          as (tr5 & st5 & p5 & Hk5 & Hp5c & Hp5o & S5_1 & S5_2 & S5_3 & S5_4 & S5_5 & S5_6 & S5_7 & S5_8 & S5_9 & _ & S5_s & S5_b).
        destruct (S5_8 c) as (Ev5 & Eq5 & Eps5 & Epr5); destruct (S5_b c) as [Eb5_1 Eb5_2].
        (* Step s6: ActFenceProxyAsync c false *)
        assert (Hwf_fp : act_wf st5 afp = true)
          by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, afp; rewrite S5_1, S5_3, S4_1, S4_3, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hc_lt).
        set (st6 := set_unfenced (fence_proxy_fold c st5) []).
        destruct (fence_proxy_fold_meta c st5) as (FP1 & FP2 & FP3 & FP4 & FP5 & _ & FP7 & FP8 & _).
        assert (Huf5_clr : unfenced_clear c (es_unfenced st5) = []).
        { unfold unfenced_clear; destruct (filter (fun '(r', _) => negb (r' =? c)) (es_unfenced st5)) as [|[r0 x0] tl] eqn:Ef; [reflexivity|].
          assert (Hin : In (r0, x0) (filter (fun '(r', _) => negb (r' =? c)) (es_unfenced st5))) by (rewrite Ef; left; reflexivity).
          apply filter_In in Hin as [Hin Hne]; rewrite S5_7 in Hin; destruct (S4_7 r0 x0 Hin) as [-> _]; rewrite Nat.eqb_refl in Hne; discriminate. }
        assert (Hs6 : epoch_step st5 afp = Some st6)
          by (rewrite epoch_step_unfold_wf by exact Hwf_fp; unfold afp; cbn [epoch_step_core]; rewrite Huf5_clr; reflexivity).
        set (ks6 := teach st5 st6 ks3 afp).
        set (pf6 := S (kn_fence ks c)).
        assert (Hvc2_le5 : vc2 c <= rs_vc (es_roles st5 c) c).
        { rewrite Ev5; eapply Nat.le_trans; [|apply S4_9]; pose proof (S3_11 c) as H3c; unfold st2 in H3c; cbn [es_roles upd_slot upd_role] in H3c; rewrite Nat.eqb_refl in H3c; cbn [rs_vc set_role_vc] in H3c; exact H3c. }
        assert (Hsl6_sb : es_slots st6 sb = mk_slot_record (Some (c, vc2 c)) (sl_readers (es_slots st4 sb)) VisBoth OwnerNone).
        { unfold st6; cbn [es_slots set_unfenced]; rewrite fence_proxy_fold_slot;
          assert (Hlt5 : sb < es_n_slots st5) by (rewrite S5_2, S4_2; exact Hsb_lt);
          rewrite (proj2 (Nat.ltb_lt _ _) Hlt5); cbv zeta; rewrite S5_4, S4_17, S4_18, S4_16, Nat.eqb_refl, (proj2 (vc_happens_after_iff _ _ _) Hvc2_le5); reflexivity. }
        assert (Hsl6_out : forall x, x <> sb -> es_slots st6 x = es_slots st x /\ kn_px ks6 x = kn_px ks x).
        { intros x Hne.
          assert (Es5 : es_slots st5 x = es_slots st x)
            by (rewrite S5_4, (S4_15 x Hne), S3_4; unfold st2; cbn [es_slots upd_slot upd_role]; rewrite (proj2 (Nat.eqb_neq x sb) Hne), S1_4; reflexivity).
          assert (Hnp : sl_proxy (es_slots st x) <> VisGeneric) by apply Hpx.
          split.
          - unfold st6; cbn [es_slots set_unfenced]; rewrite fence_proxy_fold_slot; cbv zeta; rewrite Es5;
            destruct (x <? es_n_slots st5); [destruct (sl_proxy (es_slots st x)) eqn:Epx; try reflexivity; contradiction|reflexivity].
          - unfold ks6, afp; cbn [teach set_fence fence_reads kn_px]; rewrite Es5;
            destruct (sl_proxy (es_slots st x)) eqn:Epx; try reflexivity; contradiction. }
        assert (Hrf6_out : forall x, x <> sb -> kn_rf ks6 x = kn_rf ks x).
        { intros x Hne; unfold ks6, afp; cbn [teach set_fence fence_reads kn_rf];
          destruct (existsb (fun e => (fst e =? c) && (snd e =? x)) (es_unfenced st5)) eqn:Eex; [|reflexivity].
          apply existsb_exists in Eex as [[r0 x0] [Hin Hcond]]; cbn [fst snd] in Hcond; apply andb_prop in Hcond as [_ Hx0]; apply Nat.eqb_eq in Hx0; subst x0.
          rewrite S5_7 in Hin; destruct (S4_7 r0 x Hin) as [_ E]; contradiction. }
        assert (Hrf6_in : forall x f0 n0, In (f0, n0) (kn_rf ks6 x) ->
          In (f0, n0) (kn_rf ks x) \/ (x = sb /\ f0 = FFence c /\ n0 <= pf6)).
        { intros x f0 n0 Hin; destruct (Nat.eq_dec x sb) as [->|Hne]; [|left; rewrite (Hrf6_out x Hne) in Hin; exact Hin].
          unfold ks6, afp in Hin; cbn [teach set_fence fence_reads kn_rf] in Hin;
          destruct (existsb (fun e => (fst e =? c) && (snd e =? sb)) (es_unfenced st5)); [|left; exact Hin].
          apply learn_in_iff in Hin as [[-> Hle]|Hin]; [|left; exact Hin].
          right; split; [reflexivity|split; [reflexivity|]].
          pose proof (kbound_count_le _ _ (FFence c) (proj2 (proj2 Hkb) sb)) as Hkb_rf; cbn [cur_bound] in Hkb_rf;
          unfold ks3, ab, pf6 in *; cbn [teach set_kn kn_fence kn_rf] in *; lia. }
        (* Step s7: Bar2 *)
        assert (Hwf_b2 : act_wf st6 ab = true)
          by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, role_threads_sum, ab, st6; cbn [es_n_roles es_role_threads set_unfenced]; rewrite FP1, FP3, S5_1, S5_3, S4_1, S4_3, layout_ok_pc by exact Hwf; cbn [forallb nodupb nat_in_list fold_right negb]; unfold pc_threads; rewrite (proj2 (Nat.ltb_lt _ _) Hbar_lt), (proj2 (Nat.ltb_lt _ _) Hc_lt), (proj2 (Nat.ltb_lt _ _) Hc); reflexivity).
        set (st7 := bar_sync_apply (bar_bind st6 (cons_bar c) [c] 128) [c]).
        assert (Ebr6_c : es_bars st6 (cons_bar c) = Some ([c], 128)) by (unfold st6; cbn; rewrite FP7, S5_6, S4_5; exact S3_9).
        assert (Hs7 : epoch_step st6 ab = Some st7)
          by (rewrite epoch_step_unfold_wf by exact Hwf_b2; unfold ab; cbn [epoch_step_core]; rewrite (bar_ok_bound_same st6 _ _ _ Ebr6_c); reflexivity).
        set (ks7 := teach st6 st7 ks6 ab).
        assert (Ebb6 : bar_bind st6 (cons_bar c) [c] 128 = st6) by (unfold bar_bind; rewrite Ebr6_c; reflexivity).
        assert (Hst7_meta : es_n_roles st7 = n_roles rp /\ es_n_slots st7 = pcr_n_slots rp /\ es_role_threads st7 = pc_threads rp /\
                            es_slots st7 = es_slots st6 /\ es_mbars st7 = es_mbars st /\ es_unfenced st7 = [] /\
                            es_syncs st7 = [c] :: [c] :: es_syncs st /\
                            (forall b, b <> cons_bar c -> es_bars st7 b = es_bars st b) /\
                            es_bars st7 (cons_bar c) = Some ([c], 128) /\
                            (forall q, q <> c -> es_roles st7 q = es_roles st q) /\
                            (forall q0, rs_vc (es_roles st5 c) q0 <= rs_vc (es_roles st7 c) q0) /\
                            rs_wgmma_queue (es_roles st7 c) = [] /\ rs_wgmma_pending_smem (es_roles st7 c) = rs_wgmma_pending_smem (es_roles st c) /\
                            rs_wgmma_pending_regs (es_roles st7 c) = [] /\ rs_bulk_queue (es_roles st7 c) = [] /\ rs_bulk_pending (es_roles st7 c) = []).
        { pose proof (bar_sync_keeps_queues st6 [c]) as Hbk; destruct (Hbk c) as (Bq1 & Bq2 & Bq3 & Bsl & Bmb & _ & Bbr & Buf & Bnr & Bns & Bth); pose proof (bar_sync_apply_syncs st6 [c]) as Bsy.
          unfold st7; rewrite Ebb6; split; [rewrite Bnr; unfold st6; cbn; rewrite FP1, S5_1; exact S4_1|split; [rewrite Bns; unfold st6; cbn; rewrite FP2, S5_2; exact S4_2|split; [rewrite Bth; unfold st6; cbn; rewrite FP3, S5_3; exact S4_3|split; [exact Bsl|split; [rewrite Bmb; unfold st6; cbn; rewrite FP5, S5_5, S4_4; exact S3_5|split; [exact Buf|split; [rewrite Bsy; unfold st6; cbn; rewrite FP8, S5_s, S4_6, S3_7; reflexivity|]]]]]]].
          split; [intros b Hb; rewrite Bbr; unfold st6; cbn; rewrite FP7, S5_6, S4_5; apply S3_8; exact Hb|split; [rewrite Bbr; exact Ebr6_c|]].
          split; [intros q Hq; unfold bar_sync_apply; cbn [fold_left es_roles upd_role set_role_vc log_sync]; rewrite !(proj2 (Nat.eqb_neq q c) Hq); unfold st6; cbn; rewrite FP4, S5_9, S4_8 by exact Hq; apply S3_10; exact Hq|].
          split; [intros q0; assert (Hr6 : es_roles st6 = es_roles st5) by (unfold st6; cbn [es_roles set_unfenced]; exact FP4); rewrite <- Hr6; exact (bar_sync_vc_ge_any st6 [c] c c q0 (or_introl eq_refl) (or_introl eq_refl))|].
          split; [rewrite Bq1; unfold st6; cbn; rewrite FP4; congruence|split; [rewrite Bq2; unfold st6; cbn; rewrite FP4; congruence|split; [rewrite Bq3; unfold st6; cbn; rewrite FP4; congruence|]]].
          unfold bar_sync_apply; cbn [fold_left es_roles upd_role set_role_vc log_sync]; rewrite Nat.eqb_refl; cbn [rs_bulk_queue rs_bulk_pending set_role_vc]; unfold st6; cbn; rewrite FP4; split; congruence. }
        destruct Hst7_meta as (S7_1 & S7_2 & S7_3 & S7_4 & S7_5 & S7_6 & S7_7 & S7_8 & S7_9 & S7_10 & S7_11 & S7_12 & S7_13 & S7_14 & S7_15 & S7_16).
        (* Knowledge analysis for ks -> ks3 -> ks6 -> ks7 *)
        assert (Hks7_o : forall q, q <> c -> kn_all ks7 q = kn_all ks q /\ kn_lead ks7 q = kn_lead ks q /\ kn_fence ks7 q = kn_fence ks q).
        { intros q Hq; unfold ks7, ks6, ks3, ab, afp; cbn [teach set_kn set_fence fence_reads kn_all kn_lead kn_fence];
          rewrite (proj2 (nat_in_list_false_iff q [c]) ltac:(cbn [In]; intuition congruence)), upd_other by exact Hq; repeat split. }
        assert (Hks7_fn : kn_fence ks7 c = pf6)
          by (unfold ks7, ks6, ks3, ab, afp, pf6; cbn [teach set_kn set_fence fence_reads kn_fence]; rewrite upd_same; reflexivity).
        assert (Hks7_c : forall f, count_of (kn_all ks c) f <= count_of (kn_all ks7 c) f /\
                                   count_of (kn_lead ks c) f <= count_of (kn_lead ks7 c) f /\
                                   count_of (kn_all ks7 c) f = count_of (kn_lead ks7 c) f /\
                                   own_epoch st5 c <= count_of (kn_all ks7 c) (FAcc c)).
        { intros f; unfold ks7, ab; cbn [teach set_kn kn_all kn_lead fold_left];
          rewrite (proj2 (nat_in_list_true_iff c [c]) (or_introl eq_refl)).
          assert (Hge2 : count_of (kn_lead ks c) f <= count_of (role_gives st2 ks c) f)
            by (unfold role_gives; eapply Nat.le_trans; [apply count_of_learn_ge|apply count_of_learn_ge]).
          assert (Hge6 : count_of (role_gives st2 ks c) f <= count_of (role_gives st6 ks6 c) f).
          { eapply Nat.le_trans; [apply (count_of_join_ge_l (role_gives st2 ks c) [] f)|].
            unfold role_gives, ks6, ks3, ab, afp; cbn [teach set_kn set_fence fence_reads kn_lead fold_left];
            rewrite (proj2 (nat_in_list_true_iff c [c]) (or_introl eq_refl));
            eapply Nat.le_trans; [apply count_of_learn_ge|apply count_of_learn_ge]. }
          split; [eapply Nat.le_trans; [apply Hall_le|eapply Nat.le_trans; [exact Hge2|eapply Nat.le_trans; [exact Hge6|apply count_of_join_ge_l]]]|].
          split; [eapply Nat.le_trans; [exact Hge2|eapply Nat.le_trans; [exact Hge6|apply count_of_join_ge_l]]|].
          split; [reflexivity|eapply Nat.le_trans; [|apply count_of_join_ge_l]; unfold role_gives; rewrite count_of_learn_same; unfold own_epoch, st6; cbn [es_roles set_unfenced]; rewrite FP4; lia]. }
        assert (Hvc_st_7 : forall q0, rs_vc (es_roles st c) q0 <= rs_vc (es_roles st7 c) q0).
        { intros q0; eapply Nat.le_trans; [apply Hvc2_ge|eapply Nat.le_trans; [apply S3_11|eapply Nat.le_trans; [apply S4_9|rewrite <- Ev5; apply S7_11]]]. }
        assert (Hcb7 : forall f, cur_bound st ks f <= cur_bound st7 ks7 f).
        { apply cur_bound_mono; [intros r0; unfold own_epoch; destruct (Nat.eq_dec r0 c) as [->|Hne]; [apply Hvc_st_7|rewrite S7_10 by exact Hne; lia]
                                |intros r0; destruct (Nat.eq_dec r0 c) as [->|Hne]; [rewrite Hks7_fn; unfold pf6; lia|rewrite (proj2 (proj2 (Hks7_o r0 Hne))); lia]
                                |intros m0; unfold phase_of; rewrite S7_5; lia]. }
        assert (Hkb7 : ks_bounded st7 ks7).
        { assert (Hrg2 : kbound (cur_bound st7 ks7) (role_gives st2 ks c)).
          { unfold role_gives; apply kbound_learn; [apply kbound_learn; [eapply kbound_mono; [exact Hcb7|apply (proj2 (proj1 Hkb c))]|cbn [cur_bound]; rewrite Hks7_fn; unfold pf6; lia]|cbn [cur_bound]; unfold own_epoch; eapply Nat.le_trans; [apply S3_11|eapply Nat.le_trans; [apply S4_9|rewrite <- Ev5; apply S7_11]]]. }
          assert (Hrg6 : kbound (cur_bound st7 ks7) (role_gives st6 ks6 c)).
          { unfold role_gives; apply kbound_learn; [apply kbound_learn; [unfold ks6, ks3, ab, afp; cbn [teach set_kn set_fence fence_reads kn_lead fold_left]; rewrite (proj2 (nat_in_list_true_iff c [c]) (or_introl eq_refl)); apply kbound_join; [exact Hrg2|apply kbound_nil]|cbn [cur_bound]; rewrite Hks7_fn; unfold ks6, ks3, ab, afp, pf6; cbn [teach set_kn set_fence fence_reads kn_fence]; rewrite upd_same; lia]|cbn [cur_bound]; unfold own_epoch, st6; cbn [es_roles set_unfenced]; rewrite FP4; apply S7_11]. }
          destruct Hkb as (Ba & Bm & Br); split.
          - intros r0; destruct (Nat.eq_dec r0 c) as [->|Hne];
              [unfold ks7, ab; cbn [teach set_kn kn_all kn_lead fold_left]; rewrite (proj2 (nat_in_list_true_iff c [c]) (or_introl eq_refl)); split; apply kbound_join; [exact Hrg6|apply kbound_nil|exact Hrg6|apply kbound_nil]
              |destruct (Hks7_o r0 Hne) as (A1 & A2 & _); rewrite A1, A2; destruct (Ba r0); split; eapply kbound_mono; [exact Hcb7|assumption|exact Hcb7|assumption]].
          - split; [intros m0; unfold ks7, ks6, ks3, ab, afp; cbn [teach set_kn set_fence fence_reads kn_now kn_done]; destruct (Bm m0); split; eapply kbound_mono; [exact Hcb7|assumption|exact Hcb7|assumption]|].
            intros x0 f0 n0 Hin; assert (Hin6 : In (f0, n0) (kn_rf ks6 x0)) by exact Hin;
            destruct (Hrf6_in x0 f0 n0 Hin6) as [Hin0|(_ & -> & Hle)];
              [eapply Nat.le_trans; [exact (Br x0 f0 n0 Hin0)|apply Hcb7]
              |cbn [cur_bound]; rewrite Hks7_fn; exact Hle]. }
        (* Step s8: post_sc *)
        set (p7 := pass_barrier (set_prog p5 c (ab :: post_sc ++ flat_map (epi_item_acts c) rest ++ tail)) [c]).
        assert (Hp7c : p7 c = post_sc ++ flat_map (epi_item_acts c) rest ++ tail)
          by (unfold p7, pass_barrier, set_prog; rewrite (proj2 (nat_in_list_true_iff c [c]) (or_introl eq_refl)), Nat.eqb_refl; reflexivity).
        assert (Hp7o : forall q, q <> c -> p7 q = p5 q)
          by (intros q Hq; unfold p7, pass_barrier, set_prog; rewrite (proj2 (nat_in_list_false_iff q [c]) ltac:(cbn [In]; intuition congruence)), (proj2 (Nat.eqb_neq q c) Hq); reflexivity).
        assert (Hk17 : ksched st ks p (tr1 ++ [(ActGenericWrite c sb, act_phase st1 (ActGenericWrite c sb)); (ab, act_phase st2 ab)] ++ tr4 ++ tr5 ++ [(afp, act_phase st5 afp); (ab, act_phase st6 ab)]) st7 ks7 p7).
        { eapply ksched_trans; [exact Hk1|].
          eapply ksched_trans with (st1 := st3) (ks1 := ks3) (p1 := p3).
          - econstructor; [eapply ReadyRole; [exact Hp1c|reflexivity]|exact Hs2|exact Hnm2|].
            assert (Ht2 : teach st1 st2 ks (ActGenericWrite c sb) = ks) by reflexivity; rewrite Ht2.
            eapply ksched_one; [eapply ReadyBar; [discriminate|intros r [<-|[]]; eexists; unfold set_prog; rewrite Nat.eqb_refl; reflexivity]|exact Hs3|reflexivity].
          - eapply ksched_trans; [exact Hk4|eapply ksched_trans; [exact Hk5|]].
            econstructor; [eapply ReadyRole; [exact Hp5c|reflexivity]|exact Hs6|reflexivity|]. fold ks6.
            eapply ksched_one; [eapply ReadyBar; [discriminate|intros r [<-|[]]; eexists; unfold set_prog; rewrite Nat.eqb_refl; reflexivity]|exact Hs7|reflexivity]. }
        destruct (ksched_sc_list c post_sc st7 ks7 p7 (flat_map (epi_item_acts c) rest ++ tail)
                    S7_1 S7_3 Hc_lt Hpost_sc Hp7c ltac:(intros rg _; apply reg_in_flight_nil; assumption))
          as (tr8 & st8 & p8 & Hk8 & Hp8c & Hp8o & U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & U9 & _ & U6s & Ubq8).
        destruct (U8 c) as (Uv8 & Uq8 & Ups8 & Upr8); destruct (Ubq8 c) as [Ub8_1 Ub8_2].
        assert (Hcb8 : forall f, cur_bound st7 ks7 f = cur_bound st8 ks7 f)
          by (intros [r0|r0|m0]; cbn [cur_bound]; [unfold own_epoch; destruct (U8 r0) as [V _]; congruence|reflexivity|unfold phase_of; rewrite U5; reflexivity]).
        assert (Hkb8 : ks_bounded st8 ks7) by (eapply ks_bounded_cur_mono; [intros f; rewrite Hcb8; lia|exact Hkb7]).
        assert (Hcpk8 : cons_priv_know g_cur st8 ks7 c).
        { split.
          - intros vs Evs; assert (Hnev : vs <> sb) by (intro E; subst vs; exact (proj2 (proj2 (proj2 (pcr_Hvote_ok rp Hwf c sb Hc Evs))) c Hc Hsb_in)).
            assert (Esv : es_slots st8 vs = es_slots st vs) by (rewrite U4, S7_4; exact (proj1 (Hsl6_out vs Hnev))).
            destruct (Hv_idle vs Evs) as (W & R & Px & Ow); unfold cons_vote_idle; rewrite Esv; split; [exact W|split; [exact R|split; [exact Px|]]].
            destruct (sl_owner (es_slots st vs)) as [|?|? ?|?|?|fb]; try exact Ow; destruct Ow as (Fr & Fg & Frd); split; [exact Fr|split; [exact Fg|]].
            rewrite U6s, S7_7; rewrite forallb_forall in Frd |- *; intros [rr k0] Hin; specialize (Frd (rr, k0) Hin); repeat rewrite andb_true_iff in Frd;
            destruct Frd as ((H1 & H2) & H3); apply Nat.leb_le in H2; repeat rewrite andb_true_iff; split; [split; [exact H1|cbn [length]; apply Nat.leb_le; lia]|apply synced_since_app with (pref := [[c]; [c]]); assumption].
          - split; [congruence|split; [congruence|split; [|intro; right; rewrite U6; exact S7_9]]].
            intros x Hx; rewrite U4, S7_4; destruct (Nat.eq_dec x sb) as [->|Hne].
            + rewrite Hsl6_sb; cbn [sl_owner sl_proxy sl_writer sl_readers].
              assert (Hkn5 : rs_vc (es_roles st5 c) c <= count_of (kn_all ks7 c) (FAcc c)) by (exact (proj2 (proj2 (proj2 (Hks7_c (FAcc c)))))).
              assert (Hvc5_8 : rs_vc (es_roles st5 c) c <= rs_vc (es_roles st8 c) c) by (rewrite Uv8; apply S7_11).
              rewrite Ev5 in Hkn5, Hvc5_8, Hvc2_le5.
              split; [unfold bulk_slot_idle; rewrite U4, S7_4, Hsl6_sb; cbn [sl_owner sl_proxy sl_writer sl_readers];
                      split; [reflexivity|split; [discriminate|split; [split; [reflexivity|lia]|intros rr re Hin; destruct (S4_19 rr re Hin) as [-> Hre]; split; [reflexivity|lia]]]]
                     |split; [split; [reflexivity|lia]|intros rr re Hin; destruct (S4_19 rr re Hin) as [-> Hre]; split; [reflexivity|lia]]].
            + rewrite (proj1 (Hsl6_out x Hne)); destruct (Hbi x Hx) as ((O0 & P0 & W10 & R10) & W20 & R20);
              assert (Hv_le : rs_vc (es_roles st c) c <= rs_vc (es_roles st8 c) c) by (rewrite Uv8; apply Hvc_st_7).
              split; [unfold bulk_slot_idle; rewrite U4, S7_4, (proj1 (Hsl6_out x Hne)); split; [exact O0|split; [exact P0|split; [destruct (sl_writer (es_slots st x)) as [[wr we]|]; [destruct W10 as [-> Hle]; split; [reflexivity|lia]|exact I]|intros rr re H0; destruct (R10 rr re H0) as [-> Hle]; split; [reflexivity|lia]]]]
                     |split; [destruct (sl_writer (es_slots st x)) as [[wr we]|]; [destruct W20 as [-> Hle]; split; [reflexivity|eapply Nat.le_trans; [exact Hle|apply (proj1 (Hks7_c (FAcc c)))]]|exact I]
                             |intros rr re H0; destruct (R20 rr re H0) as [-> Hle]; split; [reflexivity|eapply Nat.le_trans; [exact Hle|apply (proj1 (Hks7_c (FAcc c)))]]]]. }
        destruct (IH g_cur st8 ks7 p8 tail Hg Hc Hgc Hgc_v Hvcnt Hfl'
                    ltac:(intros vs0 gen0 Hin; apply Hin_epi; right; exact Hin)
                    ltac:(congruence) ltac:(congruence) ltac:(congruence) ltac:(congruence)
                    ltac:(intros x; rewrite U4, S7_4; destruct (Nat.eq_dec x sb) as [->|Hne]; [rewrite Hsl6_sb; cbn; discriminate|rewrite (proj1 (Hsl6_out x Hne)); apply Hpx])
                    ltac:(congruence) ltac:(congruence) Hcpk8 ltac:(intros f; destruct (Hks7_c f) as (_ & _ & Heq & _); lia) Hkb8 Hp8c)
          as (tr9 & st9 & ks9 & p9 & Hk9 & P9c & P9o & F1 & F2 & F3 & F4 & F5 & F6 & [pref F7] & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18 & F19 & F20 & F21 & F22 & F23 & F23b & F24 & F25).
        exists ((tr1 ++ [(ActGenericWrite c sb, act_phase st1 (ActGenericWrite c sb)); (ab, act_phase st2 ab)] ++ tr4 ++ tr5 ++ [(afp, act_phase st5 afp); (ab, act_phase st6 ab)]) ++ tr8 ++ tr9), st9, ks9, p9.
        split; [eapply ksched_trans; [exact Hk17|eapply ksched_trans; [exact Hk8|exact Hk9]]|split; [exact P9c|split; [intros q Hq; rewrite P9o, Hp8o, Hp7o, Hp5o, Hp4o, Hp3o, Hp1o by exact Hq; reflexivity|]]].
        split; [exact F1|split; [exact F2|split; [exact F3|split; [congruence|split; [exact F5|split; [intros b Hb; rewrite F6, U6, S7_8 by exact Hb; reflexivity|split; [exists (pref ++ [[c]; [c]]); rewrite F7, U6s, S7_7, <- app_assoc; reflexivity|]]]]]]].
        split; [exact F8|].
        split; [intros x Hnv Hnb; rewrite F9, U4, S7_4 by assumption; exact (proj1 (Hsl6_out x ltac:(intro E; subst x; contradiction)))|].
        split; [intros q Hq; rewrite F10, U9, S7_10 by exact Hq; reflexivity|split; [intros q0; eapply Nat.le_trans; [apply Hvc_st_7|rewrite <- Uv8; apply F11]|]].
        split; [exact F12|split; [congruence|split; [exact F14|split; [exact F15|]]]].
        split; [intros q Hq; destruct (F16 q Hq) as (A1 & A2 & A3); destruct (Hks7_o q Hq) as (B1o & B2o & B3o); split; [congruence|split; [congruence|congruence]]|].
        split; [intros f; destruct (F17 f) as (A1 & A2 & A3); destruct (Hks7_c f) as (B1c & B2c & _); split; [lia|split; [lia|exact A3]]|].
        split; [rewrite Hks7_fn in F18; unfold pf6 in F18; lia|split; [exact F19|split; [exact F20|split; [exact F21|split; [exact F22|]]]]].
        split; [intros x0 Hnb; rewrite F23 by exact Hnb; unfold ks7, ab; cbn [teach set_kn kn_rf]; apply Hrf6_out; intro E; subst x0; contradiction|].
        split; [intros x0 f0 n0 Hin; destruct (F23b x0 f0 n0 Hin) as [H0|H0]; [unfold ks7, ab in H0; cbn [teach set_kn kn_rf] in H0; destruct (Hrf6_in x0 f0 n0 H0) as [H1|(-> & -> & Hle)]; [left; exact H1|right; split; [exact Hsb_in|split; [reflexivity|rewrite Hks7_fn in F18; lia]]]|right; exact H0]|].
        split; [intros x Hnb; rewrite F24 by exact Hnb; unfold ks7, ab; cbn [teach set_kn kn_px]; exact (proj2 (Hsl6_out x ltac:(intro E; subst x; contradiction)))|exact F25].
  Qed.

  (** Run consumer [k]'s epilogue items (when [pcp_drain P g = true]) and lift to [cons_loop_inv g (S k)] *)
  Lemma cons_loop_inv_after_epi : forall g k st ks p,
    g < pcp_total P -> k < pcr_n_cons rp -> pcp_drain P g = true ->
    p k = pcc_epi_acts k (pcp_cons P k g) ++ cons_chunks_from rp P k (S g) ++ role_tail_full rp P k ->
    cons_priv_know g st ks k ->
    cons_loop_inv g (S k) st ks (set_prog p k (cons_chunks_from rp P k (S g) ++ role_tail_full rp P k)) ->
    exists tr st1 ks1 p1,
      ksched st ks p tr st1 ks1 p1 /\
      cons_loop_inv g (S k) st1 ks1 p1.
  Proof.
    intros g k st ks p Hg Hk Edr Hpk Hcpk0 Hinv.
    set (ch := pcp_cons P k g).
    destruct Hpok as (_ & _ & _ & Hc_ok & _ & _ & _).
    specialize (Hc_ok k g Hk Hg) as (_ & _ & _ & _ & Hepi_ok).
    rewrite Edr in Hepi_ok; destruct Hepi_ok as [Hepi_fl Hepi_vc].
    destruct Hinv as (_ & _ & Hnr & Hns & Hth & (Hbr0 & Hpbr & Hpbq & Hpbp & Hcpk_l & Hcpk_r) & Huf & Hpx & Hkb & Hall_le & Hrf_gl &
                      Hphi & Hpprod & Hpcl & Hpcr & Hpq & Hcql & Hcqr &
                      Hkinit & Hmik & Hmnon & Hdf_f & Hdf_e & Hstg).
    destruct (Hcql k ltac:(lia)) as (Hps_k & Hpr_k & Hq_k); rewrite Edr in Hq_k; cbn [negb] in Hq_k.
    destruct (ksched_epi_items g k (pcc_epi ch) g st ks p (cons_chunks_from rp P k (S g) ++ role_tail_full rp P k)
                Hg Hk ltac:(lia) ltac:(intros _; lia) Hepi_vc Hepi_fl ltac:(intros vs gen Hin; exact Hin)
                Hnr Hns Hth Huf Hpx Hq_k Hpr_k Hcpk0 (Hall_le k) Hkb Hpk)
      as (tr1 & st1 & ks1 & p1 & Hk1 & P1k & P1o & E1 & E2 & E3 & E4 & E5 & E6 & [pref E7] & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E23b & E24 & E25).
    exists tr1, st1, ks1, p1; split; [exact Hk1|].
    assert (Hk_lt : k < n_roles rp) by (unfold n_roles; lia).
    assert (Hvc_mono : forall r0 q0, rs_vc (es_roles st r0) q0 <= rs_vc (es_roles st1 r0) q0)
      by (intros r0 q0; destruct (Nat.eq_dec r0 k) as [->|Hne]; [apply E11|rewrite E10 by exact Hne; lia]).
    assert (Hsl_stg : forall s0 x, s0 < pcr_R rp -> In x (pcr_stage_slots rp s0) -> es_slots st1 x = es_slots st x /\ kn_px ks1 x = kn_px ks x /\ kn_rf ks1 x = kn_rf ks x).
    { intros s0 x Hs0 Hx; split;
        [apply E9; [intro Ev; exact (proj1 (proj2 (pcr_Hvote_ok rp Hwf k x Hk Ev)) s0 Hs0 Hx)
                   |intro Hin; exact (proj1 (proj2 (proj2 (pcr_Hbulk_ok rp Hwf k Hk)) x Hin) s0 Hs0 Hx)]
        |split; [apply E24; intro Hin; exact (proj1 (proj2 (proj2 (pcr_Hbulk_ok rp Hwf k Hk)) x Hin) s0 Hs0 Hx)
                |apply E23; intro Hin; exact (proj1 (proj2 (proj2 (pcr_Hbulk_ok rp Hwf k Hk)) x Hin) s0 Hs0 Hx)]]. }
    assert (Hka_mono : forall r0 f, count_of (kn_all ks r0) f <= count_of (kn_all ks1 r0) f /\
                                    count_of (kn_lead ks r0) f <= count_of (kn_lead ks1 r0) f).
    { intros r0 f; destruct (Nat.eq_dec r0 k) as [->|Hne]; [destruct (E17 f) as (A1 & A2 & _); split; assumption|destruct (E16 r0 Hne) as (A1 & A2 & _); rewrite A1, A2; split; lia]. }
    unfold cons_loop_inv.
    split; [exact Hg|split; [lia|split; [exact E1|split; [exact E2|split; [exact E3|]]]]].
    split.
    { split; [rewrite E6 by (unfold cons_bar; lia); exact Hbr0|].
      split; [intro Ec; rewrite E6 by (unfold cons_bar, prod_bar; lia); exact (Hpbr Ec)|].
      split; [rewrite E10 by (unfold prod_role; lia); exact Hpbq|split; [rewrite E10 by (unfold prod_role; lia); exact Hpbp|]].
      split.
      - intros c Hc; destruct (Nat.eq_dec c k) as [->|Hne]; [exact E15|].
        apply (cons_priv_know_frame (S g) (S g) st st1 ks ks1 c ltac:(lia) (Hcpk_l c Hc)).
        + intros vs Ev; apply E9; [intro Evk; exact (proj1 (proj2 (proj2 (pcr_Hvote_ok rp Hwf c vs ltac:(lia) Ev))) k Hk (Nat.neq_sym _ _ Hne) Evk)
                                  |intro Hin; exact (proj2 (proj2 (proj2 (pcr_Hvote_ok rp Hwf c vs ltac:(lia) Ev))) k Hk Hin)].
        + intros x Hx; apply E9; [intro Evk; exact (proj2 (proj2 (proj2 (pcr_Hvote_ok rp Hwf k x Hk Evk))) c ltac:(lia) Hx)
                                 |intro Hin; exact (proj2 (proj2 (proj2 (pcr_Hbulk_ok rp Hwf c ltac:(lia))) x Hx) k Hk (Nat.neq_sym _ _ Hne) Hin)].
        + apply E6; unfold cons_bar; lia.
        + rewrite E10 by exact Hne; reflexivity.
        + rewrite E10 by exact Hne; reflexivity.
        + rewrite E10 by exact Hne; lia.
        + rewrite (proj1 (E16 c Hne)); lia.
        + exists pref; exact E7.
      - intros c Hc1 Hc2; assert (Hne : c <> k) by lia;
        apply (cons_priv_know_frame g g st st1 ks ks1 c ltac:(lia) (Hcpk_r c Hc1 Hc2)).
        + intros vs Ev; apply E9; [intro Evk; exact (proj1 (proj2 (proj2 (pcr_Hvote_ok rp Hwf c vs Hc2 Ev))) k Hk (Nat.neq_sym _ _ Hne) Evk)
                                  |intro Hin; exact (proj2 (proj2 (proj2 (pcr_Hvote_ok rp Hwf c vs Hc2 Ev))) k Hk Hin)].
        + intros x Hx; apply E9; [intro Evk; exact (proj2 (proj2 (proj2 (pcr_Hvote_ok rp Hwf k x Hk Evk))) c Hc2 Hx)
                                 |intro Hin; exact (proj2 (proj2 (proj2 (pcr_Hbulk_ok rp Hwf c Hc2)) x Hx) k Hk (Nat.neq_sym _ _ Hne) Hin)].
        + apply E6; unfold cons_bar; lia.
        + rewrite E10 by exact Hne; reflexivity.
        + rewrite E10 by exact Hne; reflexivity.
        + rewrite E10 by exact Hne; lia.
        + rewrite (proj1 (E16 c Hne)); lia.
        + exists pref; exact E7. }
    split; [exact E5|split; [exact E8|split; [exact E25|]]].
    split; [intros r0 f0; destruct (Nat.eq_dec r0 k) as [->|Hne]; [exact (proj2 (proj2 (E17 f0)))|destruct (E16 r0 Hne) as (A1 & A2 & _); rewrite A1, A2; apply Hall_le]|].
    split; [intros x0 f0 n0 Hin; destruct (E23b x0 f0 n0 Hin) as [Hin0|(_ & -> & Hle)]; [destruct (Hrf_gl x0 f0 n0 Hin0) as (r0 & -> & Hr0 & Hle); exists r0; split; [reflexivity|split; [exact Hr0|destruct (Nat.eq_dec r0 k) as [->|Hne]; [lia|rewrite (proj2 (proj2 (E16 r0 Hne))); exact Hle]]]|exists k; split; [reflexivity|split; [left; exact Hk|exact Hle]]]|].
    split; [intros r0 Hr0; rewrite P1o by (unfold n_roles in *; lia); specialize (Hphi r0 Hr0); unfold set_prog in Hphi; rewrite (proj2 (Nat.eqb_neq r0 k) ltac:(unfold n_roles in *; lia)) in Hphi; exact Hphi|].
    split; [rewrite P1o by (unfold prod_role; lia); unfold set_prog in Hpprod; rewrite (proj2 (Nat.eqb_neq (prod_role rp) k) ltac:(unfold prod_role; lia)) in Hpprod; exact Hpprod|].
    split; [intros c Hc; destruct (Nat.eq_dec c k) as [->|Hne]; [exact P1k|rewrite P1o by exact Hne; specialize (Hpcl c Hc); unfold set_prog in Hpcl; rewrite (proj2 (Nat.eqb_neq c k) Hne) in Hpcl; exact Hpcl]|].
    split; [intros c Hc1 Hc2; rewrite P1o by lia; specialize (Hpcr c Hc1 Hc2); unfold set_prog in Hpcr; rewrite (proj2 (Nat.eqb_neq c k) ltac:(lia)) in Hpcr; exact Hpcr|].
    split; [rewrite E10 by (unfold prod_role; lia); exact Hpq|].
    split; [intros c Hc; destruct (Nat.eq_dec c k) as [->|Hne]; [rewrite Edr; cbn [negb]; split; [congruence|split; assumption]|rewrite E10 by exact Hne; apply Hcql; exact Hc]|].
    split; [intros c Hc1 Hc2; rewrite E10 by lia; apply Hcqr; assumption|].
    split; [intros s0 Hs0; rewrite E22; apply Hkinit; exact Hs0|].
    split; [intros r0 Hr0; split; [apply (mbar_init_known_mono ks ks1 (kn_all ks r0) (kn_all ks1 r0)); [intros s0 Hs0; rewrite E22; repeat split|intros f; apply (proj1 (Hka_mono r0 f))|apply (proj1 (Hmik r0 Hr0))]|apply (mbar_init_known_mono ks ks1 (kn_lead ks r0) (kn_lead ks1 r0)); [intros s0 Hs0; rewrite E22; repeat split|intros f; apply (proj2 (Hka_mono r0 f))|apply (proj2 (Hmik r0 Hr0))]]|].
    split; [intros m Hm; rewrite E4; apply Hmnon; exact Hm|].
    split; [rewrite E20; exact Hdf_f|split; [rewrite E20; exact Hdf_e|]].
    intros s0 Hs0; cbv zeta; destruct (Hstg s0 Hs0) as (mbf & mbe & Embf & Embe & Fia & Fir & Ffi & Eia & Eir & Efi & Hiv &
                                                        Fph & Far & Ftx & Fis & Fcm & Fps & Hfcv & Hfenv & [Hpl Hraw] & Hcl &
                                                        Etx & Eis & Ecm & Eps & Hme & Hsl).
    exists mbf, mbe; split; [rewrite E4; exact Embf|split; [rewrite E4; exact Embe|]].
    split; [exact Fia|split; [exact Fir|split; [exact Ffi|split; [exact Eia|split; [exact Eir|split; [exact Efi|]]]]]].
    split; [intros r0 Hr0; destruct (Hiv r0 Hr0) as [I1 I2]; split; eapply Nat.le_trans; [exact I1|apply Hvc_mono|exact I2|apply Hvc_mono]|].
    split; [exact Fph|split; [exact Far|split; [exact Ftx|split; [exact Fis|split; [exact Fcm|split; [exact Fps|]]]]]].
    split; [exact Hfcv|split; [intros ph cvc Hcv; rewrite E10 by (unfold env_role, n_roles; lia); apply (Hfenv ph cvc Hcv)|]].
    split.
    { split; [rewrite (proj1 (proj2 (E16 (prod_role rp) ltac:(unfold prod_role; lia)))); exact Hpl|].
      intro Ec; destruct (Hraw Ec) as (mbr & Embr & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14);
      exists mbr; split; [rewrite E4; exact Embr|split; [exact R1|split; [exact R2|split; [exact R3|split; [intros r0 Hr0; eapply Nat.le_trans; [apply (R4 r0 Hr0)|apply Hvc_mono]|]]]]];
      split; [exact R5|split; [exact R6|split; [exact R7|split; [exact R8|split; [exact R9|split; [exact R10|split; [exact R11|split; [intros ph cvc Hcv; rewrite E10 by (unfold env_role, n_roles; lia); apply (R12 ph cvc Hcv)|]]]]]]]];
      destruct (E16 (prod_role rp) ltac:(unfold prod_role; lia)) as (A1 & A2 & _); rewrite A1, A2; split; assumption. }
    split.
    { intros c Hc; destruct (Hcl c Hc) as (C1 & C2 & C3).
      destruct (Nat.eq_dec c k) as [->|Hne]; [|rewrite (proj1 (E16 c Hne)); split; [exact C1|split; [exact C2|intros ph cvc Hph Hcv q0; eapply Nat.le_trans; [apply (C3 ph cvc Hph Hcv q0)|apply Hvc_mono]]]].
      pose proof (kbound_count_le _ _ (FPhase (m_full s0)) (proj1 (proj1 E25 k))) as Hle;
      cbn [cur_bound] in Hle; unfold phase_of in Hle; rewrite E4, Embf, Fph in Hle;
      assert (Ecfp : (if (k <? S k) || negb (s0 =? g mod pcr_R rp) then full_ph_at (S g) s0 else g / pcr_R rp) = full_ph_at (S g) s0)
        by (rewrite (proj2 (Nat.ltb_lt k (S k)) ltac:(lia)); reflexivity);
      rewrite Ecfp in C1, C2, C3 |- *;
      split; [pose proof (proj1 (E17 (FPhase (m_full s0)))); lia
             |split; [eapply Nat.le_trans; [exact C2|apply (proj1 (E17 (FPhase (m_empty rp s0))))]
                     |intros ph cvc Hph Hcv q0; eapply Nat.le_trans; [apply (C3 ph cvc Hph Hcv q0)|apply Hvc_mono]]]. }
    split; [exact Etx|split; [exact Eis|split; [exact Ecm|split; [exact Eps|]]]].
    split; [rewrite E19, E20; exact Hme|].
    intros x Hx; destruct (Hsl_stg s0 x Hs0 Hx) as (Esx & Epx & Erf); rewrite Esx;
    destruct (Hsl x Hx) as (S1 & S2 & S3 & S4 & S5).
    split; [eapply owner_eq_wgmma_ext; [intros c Hc; unfold wgq_of; destruct (Nat.eq_dec c k) as [->|Hne]; [rewrite E12, E13, Hq_k; reflexivity|rewrite E10 by exact Hne; reflexivity]|exact S1]|].
    split; [intros rr re Hin; destruct (S2 rr re Hin) as [H1 H2]; split; [exact H1|eapply Nat.le_trans; [exact H2|apply Hvc_mono]]|].
    split; [rewrite Erf; exact S3|].
    split.
    { intros ph0 Hph0; specialize (S4 ph0 Hph0); unfold stage_written_know in *; rewrite Esx; destruct (pcr_conv_mode rp);
      [destruct S4 as (P0 & we & pf & cvc & Sw & Hpxx & Hcv & Hwe & Hdfw & Hdff & Hrf0 & Hcl_w);
       split; [exact P0|exists we, pf, cvc; rewrite Epx, E20, Erf; split; [exact Sw|split; [exact Hpxx|split; [exact Hcv|split; [exact Hwe|split; [exact Hdfw|split; [exact Hdff|split; [exact Hrf0|]]]]]]]];
       intros c Hc Hlt; destruct (Nat.eq_dec c k) as [->|Hne];
         [destruct (Hcl k Hk) as [Ck _]; rewrite (proj2 (Nat.ltb_lt k (S k)) ltac:(lia)) in Ck; cbn [orb] in Ck;
          destruct (Hcl_w k Hk ltac:(lia)) as (A1 & A2 & A3);
          split; [eapply Nat.le_trans; [exact A1|apply (proj1 (E17 _))]|split; [eapply Nat.le_trans; [exact A2|apply (proj1 (E17 _))]|intros n0 Hin; eapply Nat.le_trans; [apply (A3 n0 Hin)|apply (proj1 (E17 _))]]]
         |rewrite (proj1 (E16 c Hne)) in Hlt |- *; apply (Hcl_w c Hc Hlt)]
      |rewrite E21; exact S4]. }
    destruct (adv_empty g s0 && (S k <? pcr_n_cons rp)); rewrite ?E19, ?E20, ?Erf, ?Epx; exact S5.
  Qed.

  (** Helper: consumer [k] executes chunk [g], advancing [cons_loop_inv g k] -> [cons_loop_inv g (S k)] *)
  Lemma ksched_cons_one : forall g k st ks p,
    k < pcr_n_cons rp ->
    cons_loop_inv g k st ks p ->
    exists tr st1 ks1 p1,
      ksched st ks p tr st1 ks1 p1 /\
      cons_loop_inv g (S k) st1 ks1 p1.
  Proof.
    intros g k st ks p Hk Hinv.
    set (s := g mod pcr_R rp). set (q := g / pcr_R rp).
    set (has_p := has_prev_of (pcp_drain P) g). set (prev := (g - 1) mod pcr_R rp).
    set (dr := pcp_drain P g). set (ch := pcp_cons P k g).
    destruct Hinv as (Hg & _ & Hnr & Hns & Hth & (Hbr0 & Hpbr & Hpbq & Hpbp & Hcpk_l & Hcpk_r) & Huf & Hpx & Hkb & Hall_le & Hrf_gl &
                      Hphi & Hpprod & Hpcl & Hpcr & Hpq & Hcql & Hcqr &
                      Hkinit & Hmik & Hmnon & Hdf_f & Hdf_e & Hstg).
    fold s q has_p prev dr in Hcql, Hcqr, Hdf_f, Hdf_e, Hstg.
    destruct Hpok as (_ & _ & _ & Hc_ok & _ & _ & _).
    specialize (Hc_ok k g Hk Hg) as (Hpre_ok & Hrd_ok & Hiss_ok & Hmid_ok & Hepi_ok).
    fold s has_p dr ch in Hpre_ok, Hrd_ok, Hiss_ok, Hmid_ok, Hepi_ok.
    assert (Hs : s < pcr_R rp) by (apply Nat.mod_upper_bound; lia).
    assert (Hk_lt : k < n_roles rp) by (unfold n_roles; lia).
    assert (Hk_ne_prod : k <> prod_role rp) by (unfold prod_role; lia).
    assert (Hk_ne_env : k <> env_role rp) by (unfold env_role, n_roles; lia).
    assert (Hpr_ne_env : prod_role rp <> env_role rp) by (unfold prod_role, env_role, n_roles; lia).
    assert (Hprev_lt : prev < pcr_R rp) by (apply Nat.mod_upper_bound; lia).
    assert (Hprev_neq : has_p = true -> prev <> s).
    { intros Hhp; unfold has_p, has_prev_of in Hhp; apply andb_prop in Hhp as [Hg0 _]; apply negb_true_iff, Nat.eqb_neq in Hg0;
      apply prev_stage_neq; [exact HR|lia]. }
    (* Unfold consumer k's program *)
    pose proof (Hpcr k ltac:(lia) Hk) as Hpk.
    rewrite cons_chunks_from_unfold in Hpk by exact Hg.
    unfold cons_chunk_acts in Hpk; fold s q has_p prev dr ch in Hpk.
    rewrite <- !app_assoc in Hpk; cbn [app] in Hpk.
    destruct (Hcqr k ltac:(lia) Hk) as (Hps0 & Hpr0 & Hqk0).
    assert (Hq0_AR : Forall (fun grp => Forall (fun rg => In rg (pcr_AR rp)) (wg_regs grp)) (rs_wgmma_queue (es_roles st k))).
    { destruct has_p; [destruct Hqk0 as (grp & -> & _ & Har); constructor; [exact Har|constructor]|rewrite Hqk0; constructor]. }
    (* Step 1: pcc_pre *)
    set (rest1 := ActMbarTryWait k (m_full s) (Nat.odd q) false ::
                  pcc_rd ch ++
                  ActWgmmaFence k :: pcc_iss ch ++ ActWgmmaCommit k ::
                  (if pcr_read_mode rp then [ActFenceProxyAsync k false] else []) ++ pcc_mid ch ++
                  (if has_p then [ActWgmmaWait k 1; ActMbarArrive k (m_empty rp prev) 1 false] else []) ++
                  (if dr then [ActWgmmaWait k 0; ActMbarArrive k (m_empty rp s) 1 false] ++ pcc_epi_acts k ch else []) ++
                  cons_chunks_from rp P k (S g) ++ role_tail_full rp P k).
    assert (Hpre_sc : forallb (is_sc_r k) (pcc_pre ch) = true).
    { destruct has_p; [apply forallb_forall; intros a Ha; apply (is_scx_imp_sc rp k a); exact (proj1 (forallb_forall _ _) Hpre_ok a Ha)|exact Hpre_ok]. }
    destruct (ksched_sc_list k (pcc_pre ch) st ks p rest1 Hnr Hth Hk_lt Hpre_sc Hpk)
      as (tr1 & st1 & p1 & Hk1 & Hp1k & Hp1o & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & _ & E6s & Ebq1).
    { intros rg Hrg; destruct has_p eqn:Ehp; [|apply reg_in_flight_nil; assumption].
      destruct (reg_in_flight (es_roles st k) rg) eqn:Erf; [|reflexivity]; exfalso;
      pose proof (reg_in_flight_AR rp (es_roles st k) rg ltac:(rewrite Hpr0; constructor) Hq0_AR Erf) as Har.
      destruct Hrg as [Hin|Hin]; pose proof (proj1 (forallb_forall _ _) Hpre_ok _ Hin) as Hscx;
        unfold is_scx_r in Hscx; apply andb_prop in Hscx as [_ Hn]; apply negb_true_iff in Hn; apply nat_in_list_true_iff in Har; congruence. }
    (* Extract stage [s] facts from Hstg *)
    destruct (empty_ph_at_cur g) as [Hep_s Hfp_s]; fold s q in Hep_s, Hfp_s.
    assert (Hfp'_s : full_ph_at (S g) s = S q) by (rewrite full_ph_step by exact Hs; fold s; rewrite Nat.eqb_refl, Hfp_s; reflexivity).
    destruct (Hstg s Hs) as (mbfs & mbes & Embfs & Embes & Fia_s & Fir_s & Ffi_s & Eia_s & Eir_s & Efi_s & Hiv_s &
                             Fph_s & Far_s & Ftx_s & Fis_s & Fcm_s & Fps_s & Hfcv_s & Hfenv_s & [Hpl_s Hraw_s] & Hcl_s &
                             Etx_s & Eis_s & Ecm_s & Eps_s & Hme_s & Hsl_s).
    rewrite Hfp'_s in Fph_s, Hfcv_s, Hpl_s, Hraw_s, Hcl_s, Hsl_s.
    (* Step 2: ActMbarTryWait k (m_full s) (Nat.odd q) false *)
    set (aw := ActMbarTryWait k (m_full s) (Nat.odd q) false).
    assert (Hwf_w : act_wf st1 aw = true)
      by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, aw; rewrite E1, E3, Hnr, Hth, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hk_lt).
    destruct (E8 k) as (Ev1 & Eq1_1 & Eq1_2 & Eq1_3); destruct (Ebq1 k) as [Ebq1_1 Ebq1_2].
    assert (Hvis_fs : mbar_visible_to (rs_vc (es_roles st1 k)) k mbfs = true).
    { unfold mbar_visible_to; rewrite Ffi_s, Fir_s, Ev1; destruct (k =? pcr_init_role rp); [reflexivity|].
      cbn [andb]; apply vc_happens_after_iff; apply (proj1 (Hiv_s k Hk_lt)). }
    destruct (Hfcv_s q ltac:(lia)) as [cvcs Hcvcs].
    set (st2 := upd_role st1 k (set_role_vc (es_roles st1 k) (vc_join (rs_vc (es_roles st1 k)) cvcs))).
    assert (Hs2 : epoch_step st1 aw = Some st2).
    { rewrite epoch_step_unfold_wf by exact Hwf_w; unfold aw; cbn [epoch_step_core];
      rewrite E5, Embfs, Hvis_fs, Fph_s, odd_succ_negb;
      assert (Hpar : Bool.eqb (negb (Nat.odd q)) (Nat.odd q) = false) by (destruct (Nat.odd q); reflexivity);
      rewrite Hpar, Hcvcs; reflexivity. }
    assert (Hnm_w : needs_met st1 ks aw = true).
    { unfold aw; cbn [needs_met]; rewrite (proj1 (proj1 (Hmik k Hk_lt) s Hs)); cbn [andb];
      unfold phase_of; rewrite E5, Embfs, Fph_s;
      destruct (Hcl_s k Hk) as [Hk_cfp _]; rewrite Nat.ltb_irrefl, Nat.eqb_refl in Hk_cfp; cbn [negb orb] in Hk_cfp;
      apply Nat.leb_le; lia. }
    set (ks2 := teach st1 st2 ks aw).
    set (p2 := set_prog p1 k (pcc_rd ch ++
                  ActWgmmaFence k :: pcc_iss ch ++ ActWgmmaCommit k ::
                  (if pcr_read_mode rp then [ActFenceProxyAsync k false] else []) ++ pcc_mid ch ++
                  (if has_p then [ActWgmmaWait k 1; ActMbarArrive k (m_empty rp prev) 1 false] else []) ++
                  (if dr then [ActWgmmaWait k 0; ActMbarArrive k (m_empty rp s) 1 false] ++ pcc_epi_acts k ch else []) ++
                  cons_chunks_from rp P k (S g) ++ role_tail_full rp P k)).
    assert (Hk2 : ksched st1 ks p1 [(aw, act_phase st1 aw)] st2 ks2 p2)
      by (eapply ksched_one; [eapply ReadyRole; [exact Hp1k|reflexivity]|exact Hs2|exact Hnm_w]).
    assert (Hvc2_ge : forall q0, rs_vc (es_roles st k) q0 <= rs_vc (es_roles st2 k) q0 /\ cvcs q0 <= rs_vc (es_roles st2 k) q0)
      by (intros q0; unfold st2; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; rewrite Ev1; split; [apply vc_join_ge_l|apply vc_join_ge_r]).
    assert (Hks2_al : forall f, count_of (kn_all ks k) f <= count_of (kn_all ks2 k) f /\ count_of (kn_done ks (m_full s)) f <= count_of (kn_all ks2 k) f)
      by (intros f; unfold ks2, aw; cbn [teach set_kn kn_all]; rewrite upd_same; split; [apply count_of_join_ge_r|apply count_of_join_ge_l]).
    assert (Hks2_ld : forall f, count_of (kn_lead ks k) f <= count_of (kn_lead ks2 k) f /\ count_of (kn_done ks (m_full s)) f <= count_of (kn_lead ks2 k) f)
      by (intros f; unfold ks2, aw; cbn [teach set_kn kn_lead]; rewrite upd_same; split; [apply count_of_join_ge_r|apply count_of_join_ge_l]).
    assert (Hks2_kb : ks_bounded st2 ks2).
    { assert (Hcb : forall f, cur_bound st ks f <= cur_bound st2 ks2 f).
      { apply cur_bound_mono; [intros r0; unfold own_epoch; destruct (Nat.eq_dec r0 k) as [->|Hne]; [apply (proj1 (Hvc2_ge k))|unfold st2; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq r0 k) Hne), E9 by exact Hne; lia]
                              |intros r0; unfold ks2, aw; cbn; lia|intros m0; unfold phase_of, st2; cbn [es_mbars upd_role]; rewrite E5; lia]. }
      destruct Hkb as (Ba & Bm & Br).
      split; [intros r0; unfold ks2, aw; cbn [teach set_kn kn_all kn_lead]; destruct (Nat.eq_dec r0 k) as [->|Hne];
        [rewrite !upd_same; split; apply kbound_join; eapply kbound_mono; [exact Hcb|apply Bm|exact Hcb|apply Ba|exact Hcb|apply Bm|exact Hcb|apply Ba]
        |rewrite !upd_other by exact Hne; destruct (Ba r0); split; eapply kbound_mono; [exact Hcb|assumption|exact Hcb|assumption]]|].
      split; [intros m0; unfold ks2, aw; cbn [teach set_kn kn_now kn_done]; destruct (Bm m0); split; eapply kbound_mono; [exact Hcb|assumption|exact Hcb|assumption]|].
      intros x0; unfold ks2, aw; cbn [teach set_kn kn_rf]; eapply kbound_mono; [exact Hcb|apply Br]. }
    assert (Hks2_fs : count_of (kn_all ks2 k) (FPhase (m_full s)) = S q).
    { pose proof (kbound_count_le _ _ (FPhase (m_full s)) (proj1 (proj1 Hks2_kb k))) as Hle;
      cbn [cur_bound] in Hle; unfold phase_of, st2 in Hle; cbn [es_mbars upd_role] in Hle; rewrite E5, Embfs, Fph_s in Hle;
      pose proof (proj2 (Hks2_al (FPhase (m_full s)))) as Hge; rewrite Hdf_f in Hge; lia. }
    assert (Hks2_es : count_of (kn_all ks2 k) (FPhase (m_empty rp s)) >= q)
      by (eapply Nat.le_trans; [exact Hdf_e|apply (proj2 (Hks2_al (FPhase (m_empty rp s))))]).
    (* Step 3: pcc_rd *)
    set (rest3 := ActWgmmaFence k :: pcc_iss ch ++ ActWgmmaCommit k ::
                  (if pcr_read_mode rp then [ActFenceProxyAsync k false] else []) ++ pcc_mid ch ++
                  (if has_p then [ActWgmmaWait k 1; ActMbarArrive k (m_empty rp prev) 1 false] else []) ++
                  (if dr then [ActWgmmaWait k 0; ActMbarArrive k (m_empty rp s) 1 false] ++ pcc_epi_acts k ch else []) ++
                  cons_chunks_from rp P k (S g) ++ role_tail_full rp P k).
    destruct (ksched_cons_rd_list k s (pcc_rd ch) st2 ks2 p2 rest3 Hk Hs
                ltac:(unfold st2; cbn; congruence) ltac:(unfold st2; cbn; congruence) ltac:(unfold st2; cbn; congruence) Hrd_ok
                ltac:(unfold p2, set_prog; rewrite Nat.eqb_refl; reflexivity)
                ltac:(unfold st2; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_pending_regs set_role_vc]; congruence)
                ltac:(unfold st2; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue set_role_vc]; rewrite Eq1_1; exact Hq0_AR)
                ltac:(intros r0 x0 Hin; unfold st2 in Hin; cbn [es_unfenced upd_role] in Hin; rewrite E7, Huf in Hin; contradiction))
      as (tr3 & st3 & p3 & Hk3 & Hp3k & Hp3o & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R6s & Rbq3).
    { intros x Hx; destruct (Hsl_s x Hx) as (Sown & Srd & _ & Ssucc & _).
      destruct (Ssucc q eq_refl) as [Spx Hsw].
      unfold st2; cbn [es_slots upd_role]; rewrite E4.
      split; [eapply owner_eq_wgmma_ext; [intros c0 Hc0; unfold wgq_of; cbn [es_roles upd_role]; destruct (Nat.eqb_spec c0 k) as [->|]; [cbn; rewrite Eq1_1, Eq1_2; reflexivity|rewrite E9 by assumption; reflexivity]|exact Sown]|].
      split; [exact Spx|].
      split.
      - destruct (pcr_conv_mode rp) eqn:Ecm_rp.
        + destruct Hsw as (we & pf & cvc' & Sw & _ & Hcv' & Hwe & _); assert (Ecv : cvc' = cvcs) by congruence; subst cvc';
          unfold slot_has_visible_writer; rewrite Sw; apply vc_happens_after_iff; eapply Nat.le_trans; [exact Hwe|apply (proj2 (Hvc2_ge (prod_role rp)))].
        + destruct Hsw as (we & cvc' & Sw & Hcv' & Hwe & _); assert (Ecv : cvc' = cvcs) by congruence; subst cvc';
          unfold slot_has_visible_writer; rewrite Sw; apply vc_happens_after_iff; eapply Nat.le_trans; [exact Hwe|apply (proj2 (Hvc2_ge (env_role rp)))].
      - split.
        + destruct (pcr_conv_mode rp) eqn:Ecm_rp.
          * destruct Hsw as (we & pf & cvc' & Sw & _ & _ & _ & Hdfw & _);
            unfold knows_writer, role_env; cbn [es_n_roles es_slots upd_role]; rewrite E1, Hnr, E4, Sw, (proj2 (Nat.eqb_neq (prod_role rp) (n_roles rp)) ltac:(unfold prod_role, n_roles; lia));
            apply knows_iff; eapply Nat.le_trans; [exact Hdfw|apply (proj2 (Hks2_al (FAcc (prod_role rp))))].
          * destruct Hsw as (we & cvc' & Sw & _ & _ & Henv);
            unfold knows_writer, role_env; cbn [es_n_roles es_slots upd_role]; rewrite E1, Hnr, E4, Sw, Nat.eqb_refl;
            assert (Henv2 : kn_env ks2 = kn_env ks) by reflexivity; rewrite Henv2, Henv; apply knows_iff; rewrite Hks2_fs; lia.
        + intros rr re Hin; destruct (Srd rr re Hin) as [H1 H2]; split; [exact H1|unfold own_epoch in *; cbn [es_roles upd_role]; destruct (Nat.eqb_spec rr k) as [->|Hne]; [cbn [rs_vc set_role_vc]; rewrite Ev1; eapply Nat.le_trans; [exact H2|apply vc_join_ge_l]|rewrite E9 by exact Hne; exact H2]]. }
    (* Step 4: ActWgmmaFence k *)
    set (awf := ActWgmmaFence k).
    assert (Hwf_wf : act_wf st3 awf = true)
      by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, awf; rewrite R1, R3, layout_ok_pc by exact Hwf;
          rewrite (proj2 (Nat.ltb_lt k (n_roles rp)) Hk_lt), (role_wg_ok_cons rp st3 k R1 R3 Hk); reflexivity).
    set (rs3k := es_roles st3 k).
    set (st4 := upd_role st3 k (mk_role_state (rs_vc rs3k) (rs_cp_queue rs3k) (rs_cp_pending rs3k) (rs_wgmma_queue rs3k)
                                  (rs_wgmma_pending_smem rs3k) (rs_wgmma_pending_regs rs3k) [] (rs_bulk_queue rs3k) (rs_bulk_pending rs3k))).
    assert (Hs4 : epoch_step st3 awf = Some st4) by (rewrite epoch_step_unfold_wf by exact Hwf_wf; reflexivity).
    set (p4 := set_prog p3 k (pcc_iss ch ++ ActWgmmaCommit k ::
                  (if pcr_read_mode rp then [ActFenceProxyAsync k false] else []) ++ pcc_mid ch ++
                  (if has_p then [ActWgmmaWait k 1; ActMbarArrive k (m_empty rp prev) 1 false] else []) ++
                  (if dr then [ActWgmmaWait k 0; ActMbarArrive k (m_empty rp s) 1 false] ++ pcc_epi_acts k ch else []) ++
                  cons_chunks_from rp P k (S g) ++ role_tail_full rp P k)).
    assert (Hk4 : ksched st3 ks2 p3 [(awf, act_phase st3 awf)] st4 ks2 p4)
      by (eapply ksched_one; [eapply ReadyRole; [exact Hp3k|reflexivity]|exact Hs4|reflexivity]).
    (* Step 5: pcc_iss via ksched_cons_iss_list *)
    set (rest5 := ActWgmmaCommit k ::
                  (if pcr_read_mode rp then [ActFenceProxyAsync k false] else []) ++ pcc_mid ch ++
                  (if has_p then [ActWgmmaWait k 1; ActMbarArrive k (m_empty rp prev) 1 false] else []) ++
                  (if dr then [ActWgmmaWait k 0; ActMbarArrive k (m_empty rp s) 1 false] ++ pcc_epi_acts k ch else []) ++
                  cons_chunks_from rp P k (S g) ++ role_tail_full rp P k).
    destruct (ksched_cons_iss_list k s (pcc_iss ch) st4 ks2 p4 rest5 Hk Hs R1 R2 R3 Hiss_ok
                ltac:(unfold p4, set_prog; rewrite Nat.eqb_refl; reflexivity)
                ltac:(unfold st4; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_pending_smem]; unfold rs3k; rewrite R12; unfold st2; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_pending_smem set_role_vc]; rewrite Eq1_2, Hps0; constructor)
                ltac:(unfold st4; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_pending_regs]; unfold rs3k; rewrite R13; unfold st2; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_pending_regs set_role_vc]; rewrite Eq1_3, Hpr0; constructor)
                ltac:(unfold st4; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue]; unfold rs3k; rewrite R11; unfold st2; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue set_role_vc]; rewrite Eq1_1; exact Hq0_AR)
                ltac:(unfold st4; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; constructor))
      as (tr5 & st5 & p5 & Hk5 & Hp5k & Hp5o & I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11 & I12 & I13 & I6s & Ibq6).
    { intros x Hx; destruct (Hsl_s x Hx) as (Sown & _ & _ & Ssucc & _); destruct (Ssucc q eq_refl) as [Spx Hsw].
      destruct (R15 x Hx) as (W3 & P3x & O3 & _).
      unfold st2 in W3, P3x, O3; cbn [es_slots upd_role] in W3, P3x, O3; rewrite E4 in W3, P3x, O3;
      unfold st4; cbn [es_slots es_roles upd_role]; rewrite P3x, O3, Nat.eqb_refl; cbn [rs_vc]; unfold rs3k.
      split.
      - eapply owner_eq_wgmma_ext; [|exact Sown]; intros c0 Hc0; unfold wgq_of, st4; cbn [es_roles upd_role];
        destruct (Nat.eqb_spec c0 k) as [->|Hne]; [cbn [rs_wgmma_queue rs_wgmma_pending_smem]; unfold rs3k; rewrite R11, R12; unfold st2; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue rs_wgmma_pending_smem set_role_vc]; rewrite Eq1_1, Eq1_2; reflexivity
                                                   |rewrite R8 by exact Hne; unfold st2; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq c0 k) Hne), E9 by exact Hne; reflexivity].
      - split; [exact Spx|].
        destruct (pcr_conv_mode rp) eqn:Ecm_rp.
        + destruct Hsw as (we & pf & cvc' & Sw & Hpxx & Hcv' & Hwe & Hdfw & Hdff & _); assert (Ecv : cvc' = cvcs) by congruence; subst cvc';
          split; [unfold slot_has_visible_writer; rewrite W3, Sw; apply vc_happens_after_iff; eapply Nat.le_trans; [exact Hwe|eapply Nat.le_trans; [apply (proj2 (Hvc2_ge (prod_role rp)))|apply R9]]|];
          split; [unfold knows_writer, role_env; cbn [es_n_roles es_slots upd_role]; rewrite R1, W3, Sw, (proj2 (Nat.eqb_neq (prod_role rp) (n_roles rp)) ltac:(unfold prod_role, n_roles; lia));
                  apply knows_iff; eapply Nat.le_trans; [exact Hdfw|apply (proj2 (Hks2_al (FAcc (prod_role rp))))]|];
          unfold knows_fence, role_env; cbn [es_n_roles es_slots upd_role]; rewrite R1, W3, Sw, (proj2 (Nat.eqb_neq (prod_role rp) (n_roles rp)) ltac:(unfold prod_role, n_roles; lia));
          assert (Hpx2 : kn_px ks2 x = kn_px ks x) by reflexivity; rewrite Hpx2, Hpxx; cbn [orb];
          apply knows_iff; eapply Nat.le_trans; [exact Hdff|apply (proj2 (Hks2_al (FFence (prod_role rp))))].
        + destruct Hsw as (we & cvc' & Sw & Hcv' & Hwe & Henv); assert (Ecv : cvc' = cvcs) by congruence; subst cvc';
          split; [unfold slot_has_visible_writer; rewrite W3, Sw; apply vc_happens_after_iff; eapply Nat.le_trans; [exact Hwe|eapply Nat.le_trans; [apply (proj2 (Hvc2_ge (env_role rp)))|apply R9]]|];
          split; [unfold knows_writer, role_env; cbn [es_n_roles es_slots upd_role]; rewrite R1, W3, Sw, Nat.eqb_refl;
                  assert (Henv2 : kn_env ks2 = kn_env ks) by reflexivity; rewrite Henv2, Henv; apply knows_iff; rewrite Hks2_fs; lia|];
          unfold knows_fence, role_env; cbn [es_n_roles es_slots upd_role]; rewrite R1, W3, Sw, Nat.eqb_refl; destruct (kn_px ks2 x) as [[? ?]|]; reflexivity. }
    (* Step 6: ActWgmmaCommit k *)
    set (awc := ActWgmmaCommit k).
    assert (Hwf_wc : act_wf st5 awc = true)
      by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, awc; rewrite I1, I3, layout_ok_pc by exact Hwf;
          rewrite (proj2 (Nat.ltb_lt k (n_roles rp)) Hk_lt), (role_wg_ok_cons rp st5 k I1 I3 Hk); reflexivity).
    set (rs5k := es_roles st5 k).
    set (grp_s := mk_wgmma_group (rs_wgmma_pending_smem rs5k) (rs_wgmma_pending_regs rs5k)).
    set (st6 := upd_role st5 k (mk_role_state (rs_vc rs5k) (rs_cp_queue rs5k) (rs_cp_pending rs5k)
                                  (rs_wgmma_queue rs5k ++ [grp_s]) [] [] (rs_wgmma_touched_regs rs5k) (rs_bulk_queue rs5k) (rs_bulk_pending rs5k))).
    assert (Hs6 : epoch_step st5 awc = Some st6) by (rewrite epoch_step_unfold_wf by exact Hwf_wc; reflexivity).
    set (p6 := set_prog p5 k ((if pcr_read_mode rp then [ActFenceProxyAsync k false] else []) ++ pcc_mid ch ++
                  (if has_p then [ActWgmmaWait k 1; ActMbarArrive k (m_empty rp prev) 1 false] else []) ++
                  (if dr then [ActWgmmaWait k 0; ActMbarArrive k (m_empty rp s) 1 false] ++ pcc_epi_acts k ch else []) ++
                  cons_chunks_from rp P k (S g) ++ role_tail_full rp P k)).
    assert (Hk6 : ksched st5 ks2 p5 [(awc, act_phase st5 awc)] st6 ks2 p6)
      by (eapply ksched_one; [eapply ReadyRole; [exact Hp5k|reflexivity]|exact Hs6|reflexivity]).
    (* Step 7: optional ActFenceProxyAsync k false *)
    set (rest7 := pcc_mid ch ++
                  (if has_p then [ActWgmmaWait k 1; ActMbarArrive k (m_empty rp prev) 1 false] else []) ++
                  (if dr then [ActWgmmaWait k 0; ActMbarArrive k (m_empty rp s) 1 false] ++ pcc_epi_acts k ch else []) ++
                  cons_chunks_from rp P k (S g) ++ role_tail_full rp P k).
    assert (Hstep7 : exists tr7 st7 ks4 p7,
      ksched st6 ks2 p6 tr7 st7 ks4 p7 /\
      p7 k = rest7 /\ (forall q0, q0 <> k -> p7 q0 = p6 q0) /\
      es_n_roles st7 = n_roles rp /\ es_n_slots st7 = pcr_n_slots rp /\ es_role_threads st7 = pc_threads rp /\
      es_roles st7 = es_roles st6 /\ es_slots st7 = es_slots st6 /\ es_mbars st7 = es_mbars st6 /\ es_bars st7 = es_bars st6 /\
      es_unfenced st7 = [] /\ es_syncs st7 = es_syncs st6 /\
      kn_all ks4 = kn_all ks2 /\ kn_lead ks4 = kn_lead ks2 /\ kn_now ks4 = kn_now ks2 /\ kn_done ks4 = kn_done ks2 /\
      kn_env ks4 = kn_env ks2 /\ kn_init ks4 = kn_init ks2 /\ (forall x0, kn_px ks4 x0 = kn_px ks x0) /\
      (forall r0, r0 <> k -> kn_fence ks4 r0 = kn_fence ks2 r0) /\ kn_fence ks2 k <= kn_fence ks4 k /\
      (forall x0, ~ In x0 (pcr_stage_slots rp s) -> kn_rf ks4 x0 = kn_rf ks2 x0) /\
      (forall x0 f0 n0, In (f0, n0) (kn_rf ks4 x0) ->
        In (f0, n0) (kn_rf ks2 x0) \/ (In x0 (pcr_stage_slots rp s) /\ f0 = FFence k /\ n0 <= kn_fence ks4 k))).
    { destruct (pcr_read_mode rp) eqn:Erm.
      - set (afp := ActFenceProxyAsync k false).
        assert (Hwf_fp : act_wf st6 afp = true)
          by (unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, afp; unfold st6; cbn [es_n_roles es_role_threads upd_role]; rewrite I1, I3, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hk_lt).
        assert (Hpx6 : forall x0, sl_proxy (es_slots st6 x0) <> VisGeneric).
        { intros x0; unfold st6; cbn [es_slots upd_role]; destruct (nat_in_list x0 (pcr_stage_slots rp s)) eqn:Ein.
          - apply nat_in_list_true_iff in Ein; destruct (I13 x0 Ein) as (_ & _ & _ & P5x); rewrite P5x;
            unfold st4; cbn [es_slots upd_role]; destruct (R15 x0 Ein) as (_ & P0 & _); rewrite P0;
            unfold st2; cbn [es_slots upd_role]; rewrite E4; apply Hpx.
          - rewrite I12 by (intro H0; apply nat_in_list_true_iff in H0; congruence);
            unfold st4; cbn [es_slots upd_role]; rewrite R14 by (intro H0; apply nat_in_list_true_iff in H0; congruence);
            unfold st2; cbn [es_slots upd_role]; rewrite E4; apply Hpx. }
        assert (Huf6 : es_unfenced st6 = es_unfenced st3) by (unfold st6; cbn [es_unfenced upd_role]; rewrite I6; reflexivity).
        assert (Huf_clr : unfenced_clear k (es_unfenced st6) = []).
        { rewrite Huf6; destruct (unfenced_clear k (es_unfenced st3)) as [|[r0 x0] tl] eqn:Euc; [reflexivity|].
          assert (Hin : In (r0, x0) (unfenced_clear k (es_unfenced st3))) by (rewrite Euc; left; reflexivity).
          apply unfenced_clear_in in Hin as [Hin Hne]; destruct (R7 r0 x0 Hin); lia. }
        set (st7 := set_unfenced st6 []).
        assert (Hs7 : epoch_step st6 afp = Some st7).
        { rewrite epoch_step_unfold_wf by exact Hwf_fp; unfold afp; cbn [epoch_step_core];
          f_equal; unfold st7; rewrite Huf_clr; f_equal; apply fence_proxy_no_generic; exact Hpx6. }
        set (ks4 := teach st6 st7 ks2 afp).
        set (p7 := set_prog p6 k rest7).
        exists [(afp, act_phase st6 afp)], st7, ks4, p7.
        split; [eapply ksched_one; [eapply ReadyRole; [unfold p6, set_prog; rewrite Nat.eqb_refl; unfold rest7; cbn [app]; reflexivity|reflexivity]|exact Hs7|reflexivity]|].
        split; [unfold p7, set_prog; rewrite Nat.eqb_refl; reflexivity|split; [intros q0 Hq0; unfold p7, set_prog; rewrite (proj2 (Nat.eqb_neq q0 k) Hq0); reflexivity|]].
        split; [exact I1|split; [exact I2|split; [exact I3|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]]]]]].
        split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]]].
        split; [intros x0; unfold ks4, afp; cbn [teach set_fence fence_reads kn_px]; destruct (sl_proxy (es_slots st6 x0)) eqn:Epx; [|exfalso; exact (Hpx6 x0 Epx)| |]; reflexivity|].
        split; [intros r0 Hr0; unfold ks4, afp; cbn [teach set_fence fence_reads kn_fence]; rewrite upd_other by exact Hr0; reflexivity|].
        split; [unfold ks4, afp; cbn [teach set_fence fence_reads kn_fence]; rewrite upd_same; lia|].
        split.
        { intros x0 Hni; unfold ks4, afp; cbn [teach set_fence fence_reads kn_rf]; rewrite Huf6;
          destruct (existsb (fun e => (fst e =? k) && (snd e =? x0)) (es_unfenced st3)) eqn:Ee; [|reflexivity];
          apply existsb_exists in Ee as [[r1 x1] [Hin Hcond]]; cbn [fst snd] in Hcond; apply andb_prop in Hcond as [_ Hx1]; apply Nat.eqb_eq in Hx1; subst x1;
          destruct (R7 r1 x0 Hin); contradiction. }
        intros x0 f0 n0 Hin; unfold ks4, afp in Hin; cbn [teach set_fence fence_reads kn_rf] in Hin; rewrite Huf6 in Hin;
        destruct (existsb (fun e => (fst e =? k) && (snd e =? x0)) (es_unfenced st3)) eqn:Ee; [|left; exact Hin];
        apply existsb_exists in Ee as [[r1 x1] [Hine Hcond]]; cbn [fst snd] in Hcond; apply andb_prop in Hcond as [_ Hx1]; apply Nat.eqb_eq in Hx1; subst x1;
        destruct (R7 r1 x0 Hine) as [_ Hx0];
        apply learn_in_iff in Hin; destruct Hin as [[-> Hle]|Hin]; [|left; exact Hin];
        right; split; [exact Hx0|split; [reflexivity|]];
        pose proof (kbound_count_le _ _ (FFence k) (proj2 (proj2 Hks2_kb) x0)) as Hbk; cbn [cur_bound] in Hbk;
        unfold ks4, afp; cbn [teach set_fence fence_reads kn_fence]; rewrite upd_same; lia.
      - exists [], st6, ks2, p6; split; [apply KSNil|split; [unfold p6, set_prog; rewrite Nat.eqb_refl; unfold rest7; cbn [app]; reflexivity|split; [intros; reflexivity|]]].
        split; [exact I1|split; [exact I2|split; [exact I3|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]]]].
        split; [unfold st6; cbn [es_unfenced upd_role]; rewrite I6; unfold st4; cbn [es_unfenced upd_role]; rewrite (R6 eq_refl); unfold st2; cbn [es_unfenced upd_role]; rewrite E7; exact Huf|split; [reflexivity|]].
        split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [intros; reflexivity|]]]]]]].
        split; [intros; reflexivity|split; [lia|split; [intros; reflexivity|intros x0 f0 n0 Hin; left; exact Hin]]]. }
    destruct Hstep7 as (tr7 & st7 & ks4 & p7 & Hk7 & Hp7k & Hp7o & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P6s &
                        K4a & K4l & K4n & K4d & K4e & K4i & K4px & K4fo & K4fk & K4rfo & K4rf).
    (* Step 8: pcc_mid via ksched_sc_list *)
    set (rest8 := (if has_p then [ActWgmmaWait k 1; ActMbarArrive k (m_empty rp prev) 1 false] else []) ++
                  (if dr then [ActWgmmaWait k 0; ActMbarArrive k (m_empty rp s) 1 false] ++ pcc_epi_acts k ch else []) ++
                  cons_chunks_from rp P k (S g) ++ role_tail_full rp P k).
    assert (Hmid_sc : forallb (is_sc_r k) (pcc_mid ch) = true)
      by (apply forallb_forall; intros a Ha; apply (is_scx_imp_sc rp k a); exact (proj1 (forallb_forall _ _) Hmid_ok a Ha)).
    assert (Hq7_AR : Forall (fun grp => Forall (fun rg => In rg (pcr_AR rp)) (wg_regs grp)) (rs_wgmma_queue (es_roles st7 k))).
    { rewrite P4; unfold st6; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue]; apply Forall_app; split;
        [unfold rs5k; rewrite I9; unfold st4; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue]; unfold rs3k; rewrite R11; unfold st2; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue set_role_vc]; rewrite Eq1_1; exact Hq0_AR
        |constructor; [exact I11|constructor]]. }
    destruct (ksched_sc_list k (pcc_mid ch) st7 ks4 p7 rest8 P1 P3 Hk_lt Hmid_sc Hp7k)
      as (tr8 & st8 & p8 & Hk8 & Hp8k & Hp8o & J1 & J2 & J3 & J4 & J5 & J6 & J7 & J8 & J9 & _ & J6s & Jbq8).
    { intros rg Hrg; destruct (reg_in_flight (es_roles st7 k) rg) eqn:Erf; [|reflexivity]; exfalso;
      pose proof (reg_in_flight_AR rp (es_roles st7 k) rg ltac:(rewrite P4; unfold st6; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; constructor) Hq7_AR Erf) as Har;
      destruct Hrg as [Hin|Hin]; pose proof (proj1 (forallb_forall _ _) Hmid_ok _ Hin) as Hscx;
        unfold is_scx_r in Hscx; apply andb_prop in Hscx as [_ Hn]; apply negb_true_iff in Hn; apply nat_in_list_true_iff in Har; congruence. }
    (* Collect clean state summary at (st8, ks4, p8) before optional prev/drain waits *)
    assert (Hst8_nr : es_n_roles st8 = n_roles rp) by (rewrite J1; exact P1).
    assert (Hst8_ns : es_n_slots st8 = pcr_n_slots rp) by (rewrite J2; exact P2).
    assert (Hst8_th : es_role_threads st8 = pc_threads rp) by (rewrite J3; exact P3).
    assert (Hst8_mb : es_mbars st8 = es_mbars st) by (rewrite J5, P6; unfold st6; cbn [es_mbars upd_role]; rewrite I4; unfold st4; cbn [es_mbars upd_role]; rewrite R4; unfold st2; cbn [es_mbars upd_role]; exact E5).
    assert (Hst8_br : es_bars st8 = es_bars st) by (rewrite J6, P7; unfold st6; cbn [es_bars upd_role]; rewrite I5; unfold st4; cbn [es_bars upd_role]; rewrite R5; unfold st2; cbn [es_bars upd_role]; exact E6).
    assert (Hst8_sy : es_syncs st8 = es_syncs st) by (rewrite J6s, P6s; unfold st6; cbn [es_syncs upd_role]; rewrite I6s; unfold st4; cbn [es_syncs upd_role]; rewrite R6s; unfold st2; cbn [es_syncs upd_role]; exact E6s).
    assert (Hst8_uf : es_unfenced st8 = []) by (rewrite J7; exact P8).
    assert (Hst8_ro : forall r0, r0 <> k -> es_roles st8 r0 = es_roles st r0).
    { intros r0 Hr0; rewrite J9, P4 by exact Hr0; unfold st6; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq r0 k) Hr0), I7 by exact Hr0;
      unfold st4; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq r0 k) Hr0), R8 by exact Hr0;
      unfold st2; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq r0 k) Hr0), E9 by exact Hr0; reflexivity. }
    assert (Hst8_bqk : rs_bulk_queue (es_roles st8 k) = rs_bulk_queue (es_roles st k) /\ rs_bulk_pending (es_roles st8 k) = rs_bulk_pending (es_roles st k)).
    { destruct (Jbq8 k) as [A1 A2]; destruct (Ibq6 k) as [B1 B2]; destruct (Rbq3 k) as [C1 C2];
      rewrite P4 in A1, A2; unfold st6 in A1, A2; cbn [es_roles upd_role] in A1, A2; rewrite Nat.eqb_refl in A1, A2; cbn [rs_bulk_queue rs_bulk_pending] in A1, A2;
      unfold rs5k in A1, A2; unfold st4 in B1, B2; cbn [es_roles upd_role] in B1, B2; rewrite Nat.eqb_refl in B1, B2; cbn [rs_bulk_queue rs_bulk_pending] in B1, B2;
      unfold rs3k in B1, B2; unfold st2 in C1, C2; cbn [es_roles upd_role] in C1, C2; rewrite Nat.eqb_refl in C1, C2; cbn [rs_bulk_queue rs_bulk_pending set_role_vc] in C1, C2;
      split; congruence. }
    destruct (J8 k) as (Jv8 & Jq8 & Jps8 & Jpr8).
    assert (Hst8_vck : rs_vc (es_roles st8 k) = rs_vc (es_roles st3 k)).
    { rewrite Jv8, P4; unfold st6; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc]; unfold rs5k; rewrite I8;
      unfold st4; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc]; unfold rs3k; reflexivity. }
    assert (Hst8_qk : rs_wgmma_queue (es_roles st8 k) = rs_wgmma_queue (es_roles st k) ++ [grp_s]).
    { rewrite Jq8, P4; unfold st6; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue]; unfold rs5k; rewrite I9;
      unfold st4; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue]; unfold rs3k; rewrite R11;
      unfold st2; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue set_role_vc]; rewrite Eq1_1; reflexivity. }
    assert (Hst8_psk : rs_wgmma_pending_smem (es_roles st8 k) = [] /\ rs_wgmma_pending_regs (es_roles st8 k) = [])
      by (rewrite Jps8, Jpr8, P4; unfold st6; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; split; reflexivity).
    assert (Hst8_vck_ge : forall q0, rs_vc (es_roles st k) q0 <= rs_vc (es_roles st8 k) q0 /\ cvcs q0 <= rs_vc (es_roles st8 k) q0)
      by (intros q0; rewrite Hst8_vck; split; [eapply Nat.le_trans; [apply (proj1 (Hvc2_ge q0))|apply R9]|eapply Nat.le_trans; [apply (proj2 (Hvc2_ge q0))|apply R9]]).
    assert (Hst8_sl_oth : forall x0, ~ In x0 (pcr_stage_slots rp s) -> es_slots st8 x0 = es_slots st x0).
    { intros x0 Hni; rewrite J4, P5; unfold st6; cbn [es_slots upd_role]; rewrite I12 by exact Hni;
      unfold st4; cbn [es_slots upd_role]; rewrite R14 by exact Hni; unfold st2; cbn [es_slots upd_role]; rewrite E4; reflexivity. }
    assert (Hst8_own : forall s0, s0 < pcr_R rp -> forall x0, In x0 (pcr_stage_slots rp s0) -> owner_eq_wgmma rp st8 x0 (sl_owner (es_slots st8 x0))).
    { intros s0 Hs0 x0 Hx0. destruct (Nat.eq_dec s0 s) as [->|Hne].
      - rewrite J4, P5; unfold st6; cbn [es_slots upd_role]; destruct (I13 x0 Hx0) as [Hown6 _];
        eapply owner_eq_wgmma_ext; [|exact Hown6]; intros c0 Hc0; unfold wgq_of;
        destruct (Nat.eq_dec c0 k) as [->|Hnek].
        + rewrite Hst8_qk, (proj1 Hst8_psk); rewrite map_app, concat_app; cbn [map concat]; rewrite !app_nil_r, occ_app;
          assert (Heq6 : rs_wgmma_queue (es_roles st5 k) = rs_wgmma_queue (es_roles st k)).
          { rewrite I9; unfold st4; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue]; unfold rs3k; rewrite R11;
            unfold st2; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue set_role_vc]; exact Eq1_1. }
          rewrite Heq6, occ_app; unfold grp_s; cbn [wg_smem_slots]; unfold rs5k; lia.
        + rewrite Hst8_ro by exact Hnek; rewrite I7 by exact Hnek; unfold st4; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq c0 k) Hnek), R8 by exact Hnek;
          unfold st2; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq c0 k) Hnek), E9 by exact Hnek; reflexivity.
      - assert (Hni : ~ In x0 (pcr_stage_slots rp s)) by (intro Hin; exact (pcr_Hslots_disj rp Hwf s0 s x0 Hs0 Hs Hne Hx0 Hin)).
        rewrite Hst8_sl_oth by exact Hni; destruct (Hstg s0 Hs0) as (? & ? & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsl0);
        destruct (Hsl0 x0 Hx0) as [Hown0 _]; eapply owner_eq_wgmma_ext; [|exact Hown0]; intros c0 Hc0; unfold wgq_of;
        destruct (Nat.eq_dec c0 k) as [->|Hnek]; [|rewrite Hst8_ro by exact Hnek; reflexivity].
        rewrite Hst8_qk, (proj1 Hst8_psk), Hps0, map_app, concat_app; cbn [map concat]; rewrite !app_nil_r, occ_app;
        assert (Hz : occ (wg_smem_slots grp_s) x0 = 0) by (apply occ_zero_notin; intro Hin; apply Hni; apply (proj1 (Forall_forall _ _) I10); exact Hin); lia. }
    assert (Hp8_oth : forall q0, q0 <> k -> p8 q0 = p q0).
    { intros q0 Hq0; rewrite Hp8o, Hp7o by exact Hq0; unfold p6, set_prog; rewrite (proj2 (Nat.eqb_neq q0 k) Hq0), Hp5o by exact Hq0;
      unfold p4, set_prog; rewrite (proj2 (Nat.eqb_neq q0 k) Hq0), Hp3o by exact Hq0;
      unfold p2, set_prog; rewrite (proj2 (Nat.eqb_neq q0 k) Hq0), Hp1o by exact Hq0; reflexivity. }
    (* Step 9: optional has_p (Wait 1 + Arrive m_empty prev) *)
    assert (Hstep9 : exists tr9 st9 ks9 p9,
      ksched st8 ks4 p8 tr9 st9 ks9 p9 /\
      p9 k = (if dr then [ActWgmmaWait k 0; ActMbarArrive k (m_empty rp s) 1 false] ++ pcc_epi_acts k ch else []) ++
             cons_chunks_from rp P k (S g) ++ role_tail_full rp P k /\
      (forall q0, q0 <> k -> p9 q0 = p8 q0) /\
      es_n_roles st9 = n_roles rp /\ es_n_slots st9 = pcr_n_slots rp /\ es_role_threads st9 = pc_threads rp /\
      es_bars st9 = es_bars st /\ es_unfenced st9 = [] /\ es_syncs st9 = es_syncs st /\
      (forall q0, q0 <> k -> q0 <> env_role rp -> es_roles st9 q0 = es_roles st q0) /\
      (forall q0, rs_vc (es_roles st8 k) q0 <= rs_vc (es_roles st9 k) q0) /\
      rs_wgmma_queue (es_roles st9 k) = [grp_s] /\
      rs_wgmma_pending_smem (es_roles st9 k) = [] /\ rs_wgmma_pending_regs (es_roles st9 k) = [] /\
      rs_bulk_queue (es_roles st9 k) = rs_bulk_queue (es_roles st k) /\ rs_bulk_pending (es_roles st9 k) = rs_bulk_pending (es_roles st k) /\
      (forall q0, rs_vc (es_roles st (env_role rp)) q0 <= rs_vc (es_roles st9 (env_role rp)) q0) /\
      (forall x0, (has_p = false \/ ~ In x0 (pcr_stage_slots rp prev)) -> es_slots st9 x0 = es_slots st8 x0) /\
      (forall s0, s0 < pcr_R rp -> forall x0, In x0 (pcr_stage_slots rp s0) -> owner_eq_wgmma rp st9 x0 (sl_owner (es_slots st9 x0))) /\
      (forall x0, sl_writer (es_slots st9 x0) = sl_writer (es_slots st8 x0) /\
                  sl_proxy (es_slots st9 x0) = sl_proxy (es_slots st8 x0) /\
                  (forall rr re, In (rr, re) (sl_readers (es_slots st9 x0)) ->
                    (has_p = true /\ In x0 (pcr_stage_slots rp prev) /\ rr = k /\ re = own_epoch st9 k) \/ In (rr, re) (sl_readers (es_slots st8 x0)))) /\
      (forall m, (has_p = false \/ m <> m_empty rp prev) -> es_mbars st9 m = es_mbars st m) /\
      kn_all ks9 = kn_all ks2 /\ kn_lead ks9 = kn_lead ks2 /\ kn_fence ks9 = kn_fence ks4 /\
      kn_init ks9 = kn_init ks /\ kn_rf ks9 = kn_rf ks4 /\ (forall x0, kn_px ks9 x0 = kn_px ks x0) /\
      (forall m, (has_p = false \/ m <> m_empty rp prev) -> kn_now ks9 m = kn_now ks m /\ kn_done ks9 m = kn_done ks m) /\
      (forall we, we <= rs_vc (es_roles st (env_role rp)) (env_role rp) ->
        find (fun e => fst e =? we) (kn_env ks9) = find (fun e => fst e =? we) (kn_env ks)) /\
      (has_p = true -> forall mbfp mbep, es_mbars st (m_full prev) = Some mbfp -> es_mbars st (m_empty rp prev) = Some mbep ->
        let mvc' := vc_join (mb_phase_vc mbep) (rs_vc (es_roles st9 k)) in
        let now' := know_join (learn (FAcc k) (own_epoch st9 k) (learn (FFence k) (kn_fence ks4 k) (kn_lead ks2 k))) (kn_now ks (m_empty rp prev)) in
        if S k <? pcr_n_cons rp then
          es_mbars st9 (m_empty rp prev) = Some (mk_mbar_record (mb_init_arrivals mbep) (mb_init_role mbep) (mb_init_vc mbep) (mb_fenced_init mbep)
            (mb_phase mbep) (128 * S k) 0 0 0 mvc' [] (mb_completed_vcs mbep)) /\
          kn_now ks9 (m_empty rp prev) = now' /\ kn_done ks9 (m_empty rp prev) = kn_done ks (m_empty rp prev)
        else
          let env_e := S (rs_vc (es_roles st (env_role rp)) (env_role rp)) in
          let cvce := vc_set (env_role rp) env_e mvc' in
          rs_vc (es_roles st9 (env_role rp)) (env_role rp) = env_e /\
          es_mbars st9 (m_empty rp prev) = Some (mk_mbar_record (mb_init_arrivals mbep) (mb_init_role mbep) (mb_init_vc mbep) (mb_fenced_init mbep)
            (S (mb_phase mbep)) 0 0 0 0 vc_empty [] (fun ph => if ph =? mb_phase mbep then Some cvce else mb_completed_vcs mbep ph)) /\
          kn_now ks9 (m_empty rp prev) = [] /\
          kn_done ks9 (m_empty rp prev) = learn (FPhase (m_empty rp prev)) (S (mb_phase mbep)) now')).
    { destruct has_p eqn:Ehp; unfold rest8 in Hp8k; cbn [app] in Hp8k.
      - destruct Hqk0 as (grp_p & Hq0_eq & Hsm_p & _).
        destruct (Hstg prev Hprev_lt) as (mbfp & mbep & Embfp & Embep & _ & _ & _ & Eia_p & Eir_p & Efi_p & Hiv_p &
                                          Fph_p & _ & _ & _ & _ & _ & _ & _ & _ & Hcl_p &
                                          Etx_p & Eis_p & Ecm_p & Eps_p & Hme_p & _).
        assert (Hadv_p : adv_empty g prev && (k <? pcr_n_cons rp) = true)
          by (unfold adv_empty; fold has_p prev; rewrite Ehp, Nat.eqb_refl, (proj2 (Nat.ltb_lt k (pcr_n_cons rp)) Hk); reflexivity).
        rewrite Hadv_p in Hme_p; destruct Hme_p as (Eph_p & Ear_p & _ & _ & _ & _).
        assert (Hfp_prev : full_ph_at (S g) prev = S (empty_ph_at g prev)).
        { pose proof Ehp as Ehp'; unfold has_p, has_prev_of in Ehp'; apply andb_prop in Ehp' as [Hg0 Hdrp]; apply negb_true_iff, Nat.eqb_neq in Hg0; apply negb_true_iff in Hdrp.
          unfold full_ph_at, empty_ph_at, has_prev_of; rewrite (proj2 (Nat.eqb_neq g 0) Hg0), Hdrp; cbn [negb andb].
          rewrite rev_of_succ by assumption; fold s; rewrite (proj2 (Nat.eqb_neq prev s) (Hprev_neq eq_refl));
          unfold prev; rewrite rev_of_prev, rev_of_at by lia; reflexivity. }
        assert (Hph_ke : count_of (kn_all ks4 k) (FPhase (m_empty rp prev)) = mb_phase mbep).
        { rewrite K4a; pose proof (kbound_count_le _ _ (FPhase (m_empty rp prev)) (proj1 (proj1 Hks2_kb k))) as Hle;
          cbn [cur_bound] in Hle; unfold phase_of, st2 in Hle; cbn [es_mbars upd_role] in Hle; rewrite E5, Embep in Hle.
          destruct (Hcl_p k Hk) as [_ [Hge _]]; rewrite (proj2 (Nat.eqb_neq prev s) (Hprev_neq eq_refl)) in Hge; cbn [negb] in Hge; rewrite orb_true_r in Hge;
          rewrite Hfp_prev in Hge; pose proof (proj1 (Hks2_al (FPhase (m_empty rp prev)))); lia. }
        assert (Hkm_kp : knows_mbar ks4 (kn_all ks4 k) (m_empty rp prev) = true).
        { rewrite K4a; eapply knows_mbar_mono; [rewrite K4i; reflexivity|intros f; apply (proj1 (Hks2_al f))|apply (proj1 (proj2 (proj1 (Hmik k Hk_lt) prev Hprev_lt)))]. }
        destruct (ksched_wait_and_arrive k prev grp_p [grp_s] st8 ks4 p8 _ mbep Hk Hprev_lt Hst8_nr Hst8_ns Hst8_th
                    ltac:(rewrite Hst8_qk, Hq0_eq; reflexivity) (proj1 Hst8_psk) (proj2 Hst8_psk) Hsm_p
                    ltac:(rewrite Hst8_mb; exact Embep) Eia_p Eir_p Efi_p
                    ltac:(eapply Nat.le_trans; [apply (proj2 (Hiv_p k Hk_lt))|apply (proj1 (Hst8_vck_ge (pcr_init_role rp)))])
                    Ear_p Etx_p Eis_p Ecm_p Eps_p Hkm_kp Hph_ke Hp8k)
          as (tr9 & st9 & ks9 & p9 & Hk9 & Hp9k & Hp9o & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A15s & Abq9).
        exists tr9, st9, ks9, p9.
        split; [exact Hk9|split; [exact Hp9k|split; [exact Hp9o|split; [exact A1|split; [exact A2|split; [exact A3|]]]]]].
        split; [rewrite A4; exact Hst8_br|split; [rewrite A5; exact Hst8_uf|split; [rewrite A15s; exact Hst8_sy|]]].
        split; [intros q0 Hq1 Hq2; rewrite A6, Hst8_ro by assumption; reflexivity|].
        split; [intros q0; rewrite A7; destruct (Nat.eq_dec q0 k) as [->|Hne]; [rewrite vc_inc_same; lia|rewrite vc_inc_other by exact Hne; lia]|].
        split; [exact A8|split; [exact A9|split; [exact A10|]]].
        split; [destruct (Abq9 k) as [B1 _]; rewrite B1; exact (proj1 Hst8_bqk)|split; [destruct (Abq9 k) as [_ B2]; rewrite B2; exact (proj2 Hst8_bqk)|]].
        assert (Henv8 : es_roles st8 (env_role rp) = es_roles st (env_role rp)) by (apply Hst8_ro; unfold env_role, n_roles; lia).
        split. { intros q0; destruct (S k <? pcr_n_cons rp); destruct A15 as [Eenv _]; rewrite Eenv, Henv8; [lia|cbn [rs_vc set_role_vc]; destruct (Nat.eq_dec q0 (env_role rp)) as [->|Hne]; [rewrite vc_inc_same; lia|rewrite vc_inc_other by exact Hne; lia]]. }
        split; [intros x0 [|Hni]; [discriminate|apply A13; exact Hni]|split; [intros s0 Hs0 x0 Hx0; apply A12; apply (Hst8_own s0 Hs0 x0 Hx0)|]].
        split. { intros x0; destruct (A14 x0) as (W & P0 & R); split; [exact W|split; [exact P0|intros rr re Hin; destruct (R rr re Hin) as [(H1 & H2 & H3)|H4]; [left; split; [reflexivity|split; [exact H1|split; [exact H2|unfold own_epoch; rewrite A7; exact H3]]]|right; exact H4]]]. }
        split; [intros m [|Hm]; [discriminate|rewrite A11, Hst8_mb by exact Hm; reflexivity]|].
        assert (Hkn_ks : kn_now ks4 = kn_now ks /\ kn_done ks4 = kn_done ks /\ kn_env ks4 = kn_env ks /\ kn_init ks4 = kn_init ks)
          by (rewrite K4n, K4d, K4e, K4i; repeat split).
        destruct Hkn_ks as (Kn0 & Kd0 & Ke0 & Ki0).
        destruct (Nat.ltb_spec (S k) (pcr_n_cons rp)) as [Hlt|Hge]; destruct A15 as (A15e & A15m & A15k).
        * split; [rewrite A15k; exact K4a|split; [rewrite A15k; exact K4l|split; [rewrite A15k; reflexivity|split; [rewrite A15k; exact Ki0|split; [rewrite A15k; reflexivity|split; [intros x0; rewrite A15k; apply K4px|]]]]]].
          split; [intros m [|Hm]; [discriminate|rewrite A15k; cbn [set_kn kn_now kn_done]; rewrite upd_other by exact Hm; split; [rewrite Kn0|rewrite Kd0]; reflexivity]|].
          split; [intros we _; rewrite A15k; cbn [set_kn kn_env]; rewrite Ke0; reflexivity|].
          intros _ mbfp' mbep' Em1 Em2; assert (mbep' = mbep) by congruence; subst mbep'.
          rewrite A15k; cbn [set_kn kn_now kn_done]; rewrite upd_same, Kn0, Kd0, K4l; unfold own_epoch; rewrite A7; split; [exact A15m|split; reflexivity].
        * split; [rewrite A15k; exact K4a|split; [rewrite A15k; exact K4l|split; [rewrite A15k; reflexivity|split; [rewrite A15k; exact Ki0|split; [rewrite A15k; reflexivity|split; [intros x0; rewrite A15k; apply K4px|]]]]]].
          split; [intros m [|Hm]; [discriminate|rewrite A15k; cbn [kn_now kn_done]; rewrite !upd_other by exact Hm; split; [rewrite Kn0|rewrite Kd0]; reflexivity]|].
          split; [intros we Hwe; rewrite A15k; cbn [kn_env find fst snd]; rewrite Henv8, (proj2 (Nat.eqb_neq (S (rs_vc (es_roles st (env_role rp)) (env_role rp))) we) ltac:(lia)), Ke0; reflexivity|].
          intros _ mbfp' mbep' Em1 Em2; assert (mbep' = mbep) by congruence; subst mbep'.
          rewrite A15k; cbn [kn_now kn_done]; rewrite !upd_same, Kn0, K4l; unfold own_epoch; rewrite A7;
          split; [rewrite A15e, Henv8; cbn [rs_vc set_role_vc]; rewrite vc_inc_same; reflexivity|split; [rewrite Henv8 in A15m; exact A15m|split; reflexivity]].
      - exists [], st8, ks4, p8; split; [apply KSNil|split; [exact Hp8k|split; [intros; reflexivity|]]].
        split; [exact Hst8_nr|split; [exact Hst8_ns|split; [exact Hst8_th|split; [exact Hst8_br|split; [exact Hst8_uf|split; [exact Hst8_sy|]]]]]].
        split; [intros q0 Hq1 _; apply Hst8_ro; exact Hq1|split; [intros; lia|]].
        split; [rewrite Hst8_qk, Hqk0; reflexivity|split; [exact (proj1 Hst8_psk)|split; [exact (proj2 Hst8_psk)|split; [exact (proj1 Hst8_bqk)|split; [exact (proj2 Hst8_bqk)|]]]]].
        split; [intros q0; rewrite Hst8_ro by (unfold env_role, n_roles; lia); lia|split; [intros; reflexivity|split; [exact Hst8_own|]]].
        split; [intros x0; split; [reflexivity|split; [reflexivity|intros rr re Hin; right; exact Hin]]|].
        split; [intros m _; exact (f_equal (fun f => f m) Hst8_mb)|].
        split; [exact K4a|split; [exact K4l|split; [reflexivity|split; [rewrite K4i; reflexivity|split; [reflexivity|split; [exact K4px|]]]]]].
        split; [intros m _; rewrite K4n, K4d; split; reflexivity|split; [intros we _; rewrite K4e; reflexivity|intros; discriminate]]. }
    destruct Hstep9 as (tr9 & st9 & ks9 & p9 & Hk9 & Hp9k & Hp9o & B1 & B2 & B3 & B4 & B5 & B5s & B6 & B7 & B8 & B9 & B10 & B10b1 & B10b2 & B11 & B12 & B13 & B14 & B15 &
                        K9a & K9l & K9f & K9i & K9rf & K9px & K9nd & K9env & B16).
    (* Step 10: optional dr (Wait 0 + Arrive m_empty s; pcc_epi_acts run afterwards via cons_loop_inv_after_epi) *)
    assert (Hstep10 : exists tr10 st10 ks10 p10,
      ksched st9 ks9 p9 tr10 st10 ks10 p10 /\
      p10 k = (if dr then pcc_epi_acts k ch else []) ++ cons_chunks_from rp P k (S g) ++ role_tail_full rp P k /\
      (forall q0, q0 <> k -> p10 q0 = p9 q0) /\
      es_n_roles st10 = n_roles rp /\ es_n_slots st10 = pcr_n_slots rp /\ es_role_threads st10 = pc_threads rp /\
      es_bars st10 = es_bars st /\ es_unfenced st10 = [] /\ es_syncs st10 = es_syncs st /\
      (forall q0, q0 <> k -> q0 <> env_role rp -> es_roles st10 q0 = es_roles st q0) /\
      (forall q0, rs_vc (es_roles st9 k) q0 <= rs_vc (es_roles st10 k) q0) /\
      (if negb dr then rs_wgmma_queue (es_roles st10 k) = [grp_s] else rs_wgmma_queue (es_roles st10 k) = []) /\
      rs_wgmma_pending_smem (es_roles st10 k) = [] /\ rs_wgmma_pending_regs (es_roles st10 k) = [] /\
      rs_bulk_queue (es_roles st10 k) = rs_bulk_queue (es_roles st k) /\ rs_bulk_pending (es_roles st10 k) = rs_bulk_pending (es_roles st k) /\
      (forall q0, rs_vc (es_roles st9 (env_role rp)) q0 <= rs_vc (es_roles st10 (env_role rp)) q0) /\
      (forall x0, ~ In x0 (pcr_stage_slots rp s) -> es_slots st10 x0 = es_slots st9 x0) /\
      (forall s0, s0 < pcr_R rp -> forall x0, In x0 (pcr_stage_slots rp s0) -> owner_eq_wgmma rp st10 x0 (sl_owner (es_slots st10 x0))) /\
      (forall x0, sl_writer (es_slots st10 x0) = sl_writer (es_slots st9 x0) /\
                  sl_proxy (es_slots st10 x0) = sl_proxy (es_slots st9 x0) /\
                  (forall rr re, In (rr, re) (sl_readers (es_slots st10 x0)) ->
                    (dr = true /\ In x0 (pcr_stage_slots rp s) /\ rr = k /\ re = own_epoch st10 k) \/ In (rr, re) (sl_readers (es_slots st9 x0)))) /\
      (forall m, (dr = false \/ m <> m_empty rp s) -> es_mbars st10 m = es_mbars st9 m) /\
      kn_all ks10 = kn_all ks2 /\ kn_lead ks10 = kn_lead ks2 /\ kn_fence ks10 = kn_fence ks4 /\
      kn_init ks10 = kn_init ks /\ kn_rf ks10 = kn_rf ks4 /\ (forall x0, kn_px ks10 x0 = kn_px ks x0) /\
      (forall m, (dr = false \/ m <> m_empty rp s) -> kn_now ks10 m = kn_now ks9 m /\ kn_done ks10 m = kn_done ks9 m) /\
      (forall we, we <= rs_vc (es_roles st9 (env_role rp)) (env_role rp) ->
        find (fun e => fst e =? we) (kn_env ks10) = find (fun e => fst e =? we) (kn_env ks9)) /\
      (dr = true ->
        let mvc' := vc_join (mb_phase_vc mbes) (rs_vc (es_roles st10 k)) in
        let now' := know_join (learn (FAcc k) (own_epoch st10 k) (learn (FFence k) (kn_fence ks4 k) (kn_lead ks2 k))) (kn_now ks (m_empty rp s)) in
        if S k <? pcr_n_cons rp then
          es_mbars st10 (m_empty rp s) = Some (mk_mbar_record (mb_init_arrivals mbes) (mb_init_role mbes) (mb_init_vc mbes) (mb_fenced_init mbes)
            (mb_phase mbes) (128 * S k) 0 0 0 mvc' [] (mb_completed_vcs mbes)) /\
          kn_now ks10 (m_empty rp s) = now' /\ kn_done ks10 (m_empty rp s) = kn_done ks (m_empty rp s)
        else
          let env_e := S (rs_vc (es_roles st9 (env_role rp)) (env_role rp)) in
          let cvce := vc_set (env_role rp) env_e mvc' in
          rs_vc (es_roles st10 (env_role rp)) (env_role rp) = env_e /\
          es_mbars st10 (m_empty rp s) = Some (mk_mbar_record (mb_init_arrivals mbes) (mb_init_role mbes) (mb_init_vc mbes) (mb_fenced_init mbes)
            (S (mb_phase mbes)) 0 0 0 0 vc_empty [] (fun ph => if ph =? mb_phase mbes then Some cvce else mb_completed_vcs mbes ph)) /\
          kn_now ks10 (m_empty rp s) = [] /\
          kn_done ks10 (m_empty rp s) = learn (FPhase (m_empty rp s)) (S (mb_phase mbes)) now')).
    { destruct dr eqn:Edr; cbn [app] in Hp9k.
      - assert (Hne_ep : has_p = false \/ m_empty rp s <> m_empty rp prev)
          by (destruct has_p eqn:Ehp; [right; unfold m_empty; pose proof (Hprev_neq eq_refl); lia|left; reflexivity]).
        assert (Hadv_s : adv_empty g s && (k <? pcr_n_cons rp) = true)
          by (unfold adv_empty; fold s dr; rewrite Edr, Nat.eqb_refl, (proj2 (Nat.ltb_lt k (pcr_n_cons rp)) Hk), orb_true_r; reflexivity).
        rewrite Hadv_s in Hme_s; destruct Hme_s as (Eph_s & Ear_s & _ & _ & _ & _).
        assert (Hph_kes : count_of (kn_all ks9 k) (FPhase (m_empty rp s)) = mb_phase mbes).
        { rewrite K9a; pose proof (kbound_count_le _ _ (FPhase (m_empty rp s)) (proj1 (proj1 Hks2_kb k))) as Hle;
          cbn [cur_bound] in Hle; unfold phase_of, st2 in Hle; cbn [es_mbars upd_role] in Hle; rewrite E5, Embes, Eph_s, Hep_s in Hle; lia. }
        assert (Hkm_ks : knows_mbar ks9 (kn_all ks9 k) (m_empty rp s) = true)
          by (rewrite K9a; eapply knows_mbar_mono; [rewrite K9i; reflexivity|intros f; apply (proj1 (Hks2_al f))|apply (proj1 (proj2 (proj1 (Hmik k Hk_lt) s Hs)))]).
        destruct (ksched_wait_and_arrive k s grp_s [] st9 ks9 p9 (pcc_epi_acts k ch ++ cons_chunks_from rp P k (S g) ++ role_tail_full rp P k) mbes
                    Hk Hs B1 B2 B3 B8 B9 B10 I10 ltac:(rewrite B15 by exact Hne_ep; exact Embes) Eia_s Eir_s Efi_s
                    ltac:(eapply Nat.le_trans; [apply (proj2 (Hiv_s k Hk_lt))|eapply Nat.le_trans; [apply (proj1 (Hst8_vck_ge (pcr_init_role rp)))|apply B7]])
                    Ear_s Etx_s Eis_s Ecm_s Eps_s Hkm_ks Hph_kes Hp9k)
          as (tr10 & st10 & ks10 & p10 & Hk10 & Hp10k & Hp10o & C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C15s & Cbq10).
        exists tr10, st10, ks10, p10.
        split; [exact Hk10|split; [exact Hp10k|split; [exact Hp10o|]]].
        split; [exact C1|split; [exact C2|split; [exact C3|split; [rewrite C4; exact B4|split; [rewrite C5; exact B5|split; [rewrite C15s; exact B5s|]]]]]].
        split; [intros q0 Hq1 Hq2; rewrite C6, B6 by assumption; reflexivity|].
        split; [intros q0; rewrite C7; destruct (Nat.eq_dec q0 k) as [->|Hne]; [rewrite vc_inc_same; lia|rewrite vc_inc_other by exact Hne; lia]|].
        split; [cbn [negb]; exact C8|split; [exact C9|split; [exact C10|split; [destruct (Cbq10 k) as [A1 _]; rewrite A1; exact B10b1|split; [destruct (Cbq10 k) as [_ A2]; rewrite A2; exact B10b2|]]]]].
        split. { intros q0; destruct (S k <? pcr_n_cons rp); destruct C15 as [Eenv _]; rewrite Eenv; [lia|cbn [rs_vc set_role_vc]; destruct (Nat.eq_dec q0 (env_role rp)) as [->|Hne]; [rewrite vc_inc_same; lia|rewrite vc_inc_other by exact Hne; lia]]. }
        split; [intros x0 Hni; apply C13; exact Hni|].
        split; [intros s0 Hs0 x0 Hx0; apply C12; apply (B13 s0 Hs0 x0 Hx0)|].
        split. { intros x0; destruct (C14 x0) as (W & P0 & R); split; [exact W|split; [exact P0|intros rr re Hin; destruct (R rr re Hin) as [(H1 & H2 & H3)|H4]; [left; split; [reflexivity|split; [exact H1|split; [exact H2|unfold own_epoch; rewrite C7; exact H3]]]|right; exact H4]]]. }
        split; [intros m [|Hm]; [discriminate|rewrite C11 by exact Hm; reflexivity]|].
        destruct (K9nd (m_empty rp s) Hne_ep) as [Kn9s Kd9s].
        destruct (Nat.ltb_spec (S k) (pcr_n_cons rp)) as [Hlt|Hge]; destruct C15 as (C15e & C15m & C15k).
        * split; [rewrite C15k; exact K9a|split; [rewrite C15k; exact K9l|split; [rewrite C15k; exact K9f|split; [rewrite C15k; exact K9i|split; [rewrite C15k; exact K9rf|split; [intros x0; rewrite C15k; apply K9px|]]]]]].
          split; [intros m [|Hm]; [discriminate|rewrite C15k; cbn [set_kn kn_now kn_done]; rewrite upd_other by exact Hm; split; reflexivity]|].
          split; [intros we _; rewrite C15k; reflexivity|].
          intros _; rewrite C15k; cbn [set_kn kn_now kn_done]; rewrite upd_same, Kn9s, Kd9s, K9l, K9f; unfold own_epoch; rewrite C7; split; [exact C15m|split; reflexivity].
        * split; [rewrite C15k; exact K9a|split; [rewrite C15k; exact K9l|split; [rewrite C15k; exact K9f|split; [rewrite C15k; exact K9i|split; [rewrite C15k; exact K9rf|split; [intros x0; rewrite C15k; apply K9px|]]]]]].
          split; [intros m [|Hm]; [discriminate|rewrite C15k; cbn [kn_now kn_done]; rewrite !upd_other by exact Hm; split; reflexivity]|].
          split; [intros we Hwe; rewrite C15k; cbn [kn_env find fst snd]; rewrite (proj2 (Nat.eqb_neq (S (rs_vc (es_roles st9 (env_role rp)) (env_role rp))) we) ltac:(lia)); reflexivity|].
          intros _; rewrite C15k; cbn [kn_now kn_done]; rewrite !upd_same, Kn9s, K9l, K9f; unfold own_epoch; rewrite C7;
          split; [rewrite C15e; cbn [rs_vc set_role_vc]; rewrite vc_inc_same; reflexivity|split; [exact C15m|split; reflexivity]].
      - exists [], st9, ks9, p9; split; [apply KSNil|split; [exact Hp9k|split; [intros; reflexivity|]]].
        split; [exact B1|split; [exact B2|split; [exact B3|split; [exact B4|split; [exact B5|split; [exact B5s|]]]]]].
        split; [exact B6|split; [intros; lia|split; [exact B8|split; [exact B9|split; [exact B10|split; [exact B10b1|split; [exact B10b2|]]]]]]].
        split; [intros; lia|split; [intros; reflexivity|split; [exact B13|]]].
        split; [intros x0; split; [reflexivity|split; [reflexivity|intros rr re Hin; right; exact Hin]]|].
        split; [intros m _; reflexivity|].
        split; [exact K9a|split; [exact K9l|split; [exact K9f|split; [exact K9i|split; [exact K9rf|split; [exact K9px|]]]]]].
        split; [intros m _; split; reflexivity|split; [intros we _; reflexivity|intros; discriminate]]. }
    destruct Hstep10 as (tr10 & st10 & ks10 & p10 & Hk10 & Hp10k & Hp10o & X1 & X2 & X3 & X4 & X5 & X5s & X6 & X7 & X8 & X9 & X10 & X10b1 & X10b2 & X11 & X12 & X13 & X14 & X15 &
                         K10a & K10l & K10f & K10i & K10rf & K10px & K10nd & K10env & X16).
    assert (Hk_pre : ksched st ks p (tr1 ++ [(aw, act_phase st1 aw)] ++ tr3 ++ [(awf, act_phase st3 awf)] ++ tr5 ++ [(awc, act_phase st5 awc)] ++ tr7 ++ tr8 ++ tr9 ++ tr10) st10 ks10 p10)
      by (eapply ksched_trans; [exact Hk1|eapply ksched_trans; [exact Hk2|eapply ksched_trans; [exact Hk3|eapply ksched_trans; [exact Hk4|eapply ksched_trans; [exact Hk5|eapply ksched_trans; [exact Hk6|eapply ksched_trans; [exact Hk7|eapply ksched_trans; [exact Hk8|eapply ksched_trans; [exact Hk9|exact Hk10]]]]]]]]]).
    (* Verify cons_loop_inv g (S k) st10 ks10 p10 *)
    assert (Hvc_mono : forall r0 q0, rs_vc (es_roles st r0) q0 <= rs_vc (es_roles st10 r0) q0).
    { intros r0 q0; destruct (Nat.eq_dec r0 k) as [->|Hne1].
      - eapply Nat.le_trans; [apply (proj1 (Hst8_vck_ge q0))|eapply Nat.le_trans; [apply B7|apply X7]].
      - destruct (Nat.eq_dec r0 (env_role rp)) as [->|Hne2]; [eapply Nat.le_trans; [apply B11|apply X11]|rewrite X6 by assumption; lia]. }
    assert (Hown_mono : forall r0, own_epoch st r0 <= own_epoch st10 r0) by (intros r0; apply Hvc_mono).
    assert (Hfn_mono : forall r0, kn_fence ks r0 <= kn_fence ks10 r0).
    { intros r0; rewrite K10f; assert (Ef2 : kn_fence ks2 r0 = kn_fence ks r0) by reflexivity;
      destruct (Nat.eq_dec r0 k) as [->|Hne]; [rewrite <- Ef2; exact K4fk|rewrite K4fo by exact Hne; rewrite Ef2; lia]. }
    assert (Hph_mono : forall m0, phase_of st m0 <= phase_of st10 m0).
    { intros m0; unfold phase_of.
      destruct (dr && (m0 =? m_empty rp s)) eqn:Ed1.
      - apply andb_prop in Ed1 as [Edr Em0]; apply Nat.eqb_eq in Em0; subst m0;
        specialize (X16 Edr); rewrite Embes; destruct (S k <? pcr_n_cons rp);
          [destruct X16 as (Hxm & _); rewrite Hxm; cbn [mb_phase]; lia|destruct X16 as (_ & Hxm & _); rewrite Hxm; cbn [mb_phase]; lia].
      - assert (Hne1 : dr = false \/ m0 <> m_empty rp s) by (destruct dr; [right; intro H0; subst; rewrite Nat.eqb_refl in Ed1; discriminate|left; reflexivity]).
        rewrite (X15 m0 Hne1).
        destruct (has_p && (m0 =? m_empty rp prev)) eqn:Ed2.
        + apply andb_prop in Ed2 as [Ehp Em0]; apply Nat.eqb_eq in Em0; subst m0.
          destruct (Hstg prev Hprev_lt) as (mbfp & mbep & Embfp & Embep & _);
          specialize (B16 Ehp mbfp mbep Embfp Embep); rewrite Embep; destruct (S k <? pcr_n_cons rp);
            [destruct B16 as (Hbm & _); rewrite Hbm; cbn [mb_phase]; lia|destruct B16 as (_ & Hbm & _); rewrite Hbm; cbn [mb_phase]; lia].
        + assert (Hne2 : has_p = false \/ m0 <> m_empty rp prev) by (destruct has_p; [right; intro H0; subst; rewrite Nat.eqb_refl in Ed2; discriminate|left; reflexivity]).
          rewrite (B15 m0 Hne2); lia. }
    assert (Hcb10 : forall f, cur_bound st2 ks2 f <= cur_bound st10 ks10 f).
    { apply cur_bound_mono.
      - intros r0; unfold own_epoch; destruct (Nat.eq_dec r0 k) as [->|Hne1].
        + eapply Nat.le_trans; [apply R9|rewrite <- Hst8_vck; eapply Nat.le_trans; [apply B7|apply X7]].
        + destruct (Nat.eq_dec r0 (env_role rp)) as [->|Hne2]; [unfold st2; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq (env_role rp) k) Hne1), E9 by exact Hne1; eapply Nat.le_trans; [apply B11|apply X11]
                                                              |rewrite X6 by assumption; unfold st2; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq r0 k) Hne1), E9 by exact Hne1; lia].
      - intros r0; apply Hfn_mono.
      - intros m0; unfold phase_of, st2; cbn [es_mbars upd_role]; rewrite E5; apply Hph_mono. }
    assert (Hkb10 : ks_bounded st10 ks10).
    { destruct Hks2_kb as (Ba & Bm & Br).
      assert (Hrg9 : kbound (cur_bound st10 ks10) (learn (FAcc k) (own_epoch st9 k) (learn (FFence k) (kn_fence ks4 k) (kn_lead ks2 k)))).
      { apply kbound_learn; [apply kbound_learn; [eapply kbound_mono; [exact Hcb10|apply Ba]|cbn [cur_bound]; rewrite K10f; lia]|cbn [cur_bound]; unfold own_epoch; apply X7]. }
      assert (Hrg10 : kbound (cur_bound st10 ks10) (learn (FAcc k) (own_epoch st10 k) (learn (FFence k) (kn_fence ks4 k) (kn_lead ks2 k)))).
      { apply kbound_learn; [apply kbound_learn; [eapply kbound_mono; [exact Hcb10|apply Ba]|cbn [cur_bound]; rewrite K10f; lia]|cbn [cur_bound]; lia]. }
      split; [intros r0; rewrite K10a, K10l; destruct (Ba r0); split; eapply kbound_mono; [exact Hcb10|assumption|exact Hcb10|assumption]|].
      split.
      - intros m0.
        destruct (dr && (m0 =? m_empty rp s)) eqn:Ed1.
        + apply andb_prop in Ed1 as [Edr Em0]; apply Nat.eqb_eq in Em0; subst m0; specialize (X16 Edr).
          destruct (S k <? pcr_n_cons rp).
          * destruct X16 as (_ & Hnw & Hdn); rewrite Hnw, Hdn; split; [apply kbound_join; [exact Hrg10|eapply kbound_mono; [exact Hcb10|apply Bm]]|eapply kbound_mono; [exact Hcb10|apply Bm]].
          * destruct X16 as (_ & Hmb & Hnw & Hdn); rewrite Hnw, Hdn; split; [apply kbound_nil|apply kbound_learn; [apply kbound_join; [exact Hrg10|eapply kbound_mono; [exact Hcb10|apply Bm]]|cbn [cur_bound]; unfold phase_of; rewrite Hmb; cbn [mb_phase]; lia]].
        + assert (Hne1 : dr = false \/ m0 <> m_empty rp s) by (destruct dr; [right; intro H0; subst; rewrite Nat.eqb_refl in Ed1; discriminate|left; reflexivity]).
          destruct (K10nd m0 Hne1) as [Hn1 Hd1]; rewrite Hn1, Hd1.
          destruct (has_p && (m0 =? m_empty rp prev)) eqn:Ed2.
          * apply andb_prop in Ed2 as [Ehp Em0]; apply Nat.eqb_eq in Em0; subst m0.
            destruct (Hstg prev Hprev_lt) as (mbfp & mbep & Embfp & Embep & _); specialize (B16 Ehp mbfp mbep Embfp Embep).
            destruct (S k <? pcr_n_cons rp).
            -- destruct B16 as (_ & Hnw & Hdn); rewrite Hnw, Hdn; split; [apply kbound_join; [exact Hrg9|eapply kbound_mono; [exact Hcb10|apply Bm]]|eapply kbound_mono; [exact Hcb10|apply Bm]].
            -- destruct B16 as (_ & Hmb & Hnw & Hdn); rewrite Hnw, Hdn; split; [apply kbound_nil|apply kbound_learn; [apply kbound_join; [exact Hrg9|eapply kbound_mono; [exact Hcb10|apply Bm]]|cbn [cur_bound]; unfold phase_of; rewrite (X15 _ Hne1), Hmb; cbn [mb_phase]; lia]].
          * assert (Hne2 : has_p = false \/ m0 <> m_empty rp prev) by (destruct has_p; [right; intro H0; subst; rewrite Nat.eqb_refl in Ed2; discriminate|left; reflexivity]).
            destruct (K9nd m0 Hne2) as [Hn2 Hd2]; rewrite Hn2, Hd2; split; eapply kbound_mono; [exact Hcb10|apply Bm|exact Hcb10|apply Bm].
      - intros x0; rewrite K10rf; intros f0 n0 Hin; destruct (K4rf x0 f0 n0 Hin) as [Hold|(_ & -> & Hle)].
        + eapply Nat.le_trans; [apply (Br x0 f0 n0 Hold)|apply Hcb10].
        + cbn [cur_bound]; rewrite K10f; exact Hle. }
    assert (Hp10_oth : forall q0, q0 <> k -> p10 q0 = p q0) by (intros q0 Hq0; rewrite Hp10o, Hp9o, Hp8_oth by exact Hq0; reflexivity).
    assert (Henv_env : forall we, we <= rs_vc (es_roles st (env_role rp)) (env_role rp) ->
      find (fun e => fst e =? we) (kn_env ks10) = find (fun e => fst e =? we) (kn_env ks)).
    { intros we Hwe; rewrite K10env by (eapply Nat.le_trans; [exact Hwe|apply B11]); apply K9env; exact Hwe. }
    assert (Hsl10_priv : forall x0, (forall s0, s0 < pcr_R rp -> ~ In x0 (pcr_stage_slots rp s0)) -> es_slots st10 x0 = es_slots st x0).
    { intros x0 Hni; rewrite X12 by (apply Hni; exact Hs); rewrite B12 by (right; apply Hni; exact Hprev_lt); apply Hst8_sl_oth; apply Hni; exact Hs. }
    assert (Hcpk10_k : cons_priv_know g st10 ks10 k).
    { apply (cons_priv_know_frame g g st st10 ks ks10 k ltac:(lia) (Hcpk_r k ltac:(lia) Hk)).
      - intros vs Ev; apply Hsl10_priv; intros s0 Hs0; exact (proj1 (proj2 (pcr_Hvote_ok rp Hwf k vs Hk Ev)) s0 Hs0).
      - intros x Hx; apply Hsl10_priv; intros s0 Hs0; exact (proj1 (proj2 (proj2 (pcr_Hbulk_ok rp Hwf k Hk)) x Hx) s0 Hs0).
      - rewrite X4; reflexivity.
      - exact X10b1.
      - exact X10b2.
      - apply Hvc_mono.
      - rewrite K10a; apply (proj1 (Hks2_al (FAcc k))).
      - exists []; exact X5s. }
    set (p10_post := set_prog p10 k (cons_chunks_from rp P k (S g) ++ role_tail_full rp P k)).
    (* Build cons_loop_inv g (S k) st10 ks10 p10_post *)
    assert (Hpre_epi : cons_loop_inv g (S k) st10 ks10 p10_post).
    { unfold cons_loop_inv; fold s q has_p prev dr.
      split; [exact Hg|split; [lia|split; [exact X1|split; [exact X2|split; [exact X3|]]]]].
      split.
      { split; [rewrite X4; exact Hbr0|split; [intro Ec; rewrite X4; exact (Hpbr Ec)|]].
        split; [rewrite X6 by (unfold prod_role, env_role, n_roles; lia); exact Hpbq|split; [rewrite X6 by (unfold prod_role, env_role, n_roles; lia); exact Hpbp|]].
        split.
        - intros c Hc; destruct (Nat.eq_dec c k) as [->|Hne];
            [apply (cons_priv_know_frame g (S g) st10 st10 ks10 ks10 k ltac:(lia) Hcpk10_k); [intros; reflexivity|intros; reflexivity|reflexivity|reflexivity|reflexivity|lia|lia|exists []; reflexivity]|].
          apply (cons_priv_know_frame (S g) (S g) st st10 ks ks10 c ltac:(lia) (Hcpk_l c ltac:(lia)));
            [intros vs Ev; apply Hsl10_priv; intros s0 Hs0; exact (proj1 (proj2 (pcr_Hvote_ok rp Hwf c vs ltac:(lia) Ev)) s0 Hs0)
            |intros x Hx; apply Hsl10_priv; intros s0 Hs0; exact (proj1 (proj2 (proj2 (pcr_Hbulk_ok rp Hwf c ltac:(lia))) x Hx) s0 Hs0)
            |rewrite X4; reflexivity
            |rewrite X6 by (unfold env_role, n_roles; lia); reflexivity
            |rewrite X6 by (unfold env_role, n_roles; lia); reflexivity
            |apply Hvc_mono
            |rewrite K10a; unfold ks2, aw; cbn [teach set_kn kn_all]; rewrite upd_other by exact Hne; lia
            |exists []; exact X5s].
        - intros c Hc1 Hc2; assert (Hne : c <> k) by lia;
          apply (cons_priv_know_frame g g st st10 ks ks10 c ltac:(lia) (Hcpk_r c ltac:(lia) Hc2));
            [intros vs Ev; apply Hsl10_priv; intros s0 Hs0; exact (proj1 (proj2 (pcr_Hvote_ok rp Hwf c vs Hc2 Ev)) s0 Hs0)
            |intros x Hx; apply Hsl10_priv; intros s0 Hs0; exact (proj1 (proj2 (proj2 (pcr_Hbulk_ok rp Hwf c Hc2)) x Hx) s0 Hs0)
            |rewrite X4; reflexivity
            |rewrite X6 by (unfold env_role, n_roles; lia); reflexivity
            |rewrite X6 by (unfold env_role, n_roles; lia); reflexivity
            |apply Hvc_mono
            |rewrite K10a; unfold ks2, aw; cbn [teach set_kn kn_all]; rewrite upd_other by exact Hne; lia
            |exists []; exact X5s]. }
      split; [exact X5|].
      split.
      { intros x0; destruct (X14 x0) as (_ & P10x & _); destruct (B14 x0) as (_ & P9x & _); rewrite P10x, P9x;
        destruct (nat_in_list x0 (pcr_stage_slots rp s)) eqn:Ein.
        - apply nat_in_list_true_iff in Ein; rewrite J4, P5; unfold st6; cbn [es_slots upd_role]; destruct (I13 x0 Ein) as (_ & _ & _ & P5x);
          rewrite P5x; unfold st4; cbn [es_slots upd_role]; destruct (R15 x0 Ein) as (_ & P3x & _); rewrite P3x; unfold st2; cbn [es_slots upd_role]; rewrite E4; apply Hpx.
        - rewrite Hst8_sl_oth by (intro H0; apply nat_in_list_true_iff in H0; congruence); apply Hpx. }
      split; [exact Hkb10|].
      split.
      { intros r0 f0; rewrite K10a, K10l; unfold ks2, aw; cbn [teach set_kn kn_all kn_lead];
        destruct (Nat.eq_dec r0 k) as [->|Hne]; [rewrite !upd_same; apply count_of_join_le_r; apply Hall_le|rewrite !upd_other by exact Hne; apply Hall_le]. }
      split.
      { intros x0 f0 n0 Hin; rewrite K10rf in Hin; rewrite K10f; destruct (K4rf x0 f0 n0 Hin) as [Hold|(_ & -> & Hle)].
        - destruct (Hrf_gl x0 f0 n0 Hold) as (r0 & -> & Hr0 & Hle); exists r0; split; [reflexivity|split; [exact Hr0|eapply Nat.le_trans; [exact Hle|rewrite <- K10f; apply Hfn_mono]]].
        - exists k; split; [reflexivity|split; [left; exact Hk|exact Hle]]. }
      split; [intros r0 Hr0; unfold p10_post, set_prog; rewrite (proj2 (Nat.eqb_neq r0 k) ltac:(unfold n_roles in *; lia)), Hp10_oth by (unfold n_roles in *; lia); apply Hphi; exact Hr0|].
      split; [unfold p10_post, set_prog; rewrite (proj2 (Nat.eqb_neq (prod_role rp) k) ltac:(unfold prod_role; lia)), Hp10_oth by (unfold prod_role; lia); exact Hpprod|].
      split; [intros c Hc; unfold p10_post, set_prog; destruct (Nat.eqb_spec c k) as [->|Hne]; [reflexivity|rewrite Hp10_oth by exact Hne; apply Hpcl; lia]|].
      split; [intros c Hc1 Hc2; unfold p10_post, set_prog; rewrite (proj2 (Nat.eqb_neq c k) ltac:(lia)), Hp10_oth by lia; apply Hpcr; lia|].
      split; [rewrite X6 by (unfold prod_role, env_role, n_roles; lia); exact Hpq|].
      split.
      { intros c Hc; destruct (Nat.eq_dec c k) as [->|Hne]; [|rewrite X6 by (unfold env_role, n_roles; lia); apply Hcql; lia].
        split; [exact X9|split; [exact X10|destruct (negb dr); [exists grp_s; split; [exact X8|split; [exact I10|exact I11]]|exact X8]]]. }
      split; [intros c Hc1 Hc2; rewrite X6 by (unfold env_role, n_roles; lia); apply Hcqr; lia|].
      split; [intros s0 Hs0; rewrite K10i; apply Hkinit; exact Hs0|].
      split.
      { intros r0 Hr0; split;
          [apply (mbar_init_known_mono ks ks10 (kn_all ks r0) (kn_all ks10 r0)); [intros s0 Hs0; rewrite K10i; repeat split|intros f; rewrite K10a; destruct (Nat.eq_dec r0 k) as [->|Hne]; [apply (proj1 (Hks2_al f))|unfold ks2, aw; cbn [teach set_kn kn_all]; rewrite upd_other by exact Hne; lia]|apply (proj1 (Hmik r0 Hr0))]
          |apply (mbar_init_known_mono ks ks10 (kn_lead ks r0) (kn_lead ks10 r0)); [intros s0 Hs0; rewrite K10i; repeat split|intros f; rewrite K10l; destruct (Nat.eq_dec r0 k) as [->|Hne]; [apply (proj1 (Hks2_ld f))|unfold ks2, aw; cbn [teach set_kn kn_lead]; rewrite upd_other by exact Hne; lia]|apply (proj2 (Hmik r0 Hr0))]]. }
      split.
      { intros m Hm; rewrite X15, B15; [apply Hmnon; exact Hm|right; destruct (Hm prev Hprev_lt) as (_ & A & _); exact A|right; destruct (Hm s Hs) as (_ & A & _); exact A]. }
      split.
      { assert (H1 : dr = false \/ m_full s <> m_empty rp s) by (right; unfold m_full, m_empty; lia);
        assert (H2 : has_p = false \/ m_full s <> m_empty rp prev) by (right; unfold m_full, m_empty; lia);
        destruct (K10nd (m_full s) H1) as [_ Hd1]; destruct (K9nd (m_full s) H2) as [_ Hd2]; rewrite Hd1, Hd2; exact Hdf_f. }
      split.
      { assert (H1 : dr = false \/ m_full s <> m_empty rp s) by (right; unfold m_full, m_empty; lia);
        assert (H2 : has_p = false \/ m_full s <> m_empty rp prev) by (right; unfold m_full, m_empty; lia);
        destruct (K10nd (m_full s) H1) as [_ Hd1]; destruct (K9nd (m_full s) H2) as [_ Hd2]; rewrite Hd1, Hd2; exact Hdf_e. }
      (* Per-stage check for s0 < pcr_R rp *)
      intros s0 Hs0; cbv zeta.
      destruct (Hstg s0 Hs0) as (mbf0 & mbe0 & Embf0 & Embe0 & Fia0 & Fir0 & Ffi0 & Eia0 & Eir0 & Efi0 & Hiv0 &
                                 Fph0 & Far0 & Ftx0 & Fis0 & Fcm0 & Fps0 & Hfcv0 & Hfenv0 & [Hpl0 Hraw0] & Hcl0 &
                                 Etx0 & Eis0 & Ecm0 & Eps0 & Hme0 & Hsl0).
      assert (Embf0_10 : es_mbars st10 (m_full s0) = Some mbf0)
        by (rewrite X15, B15 by (right; unfold m_full, m_empty; lia); exact Embf0).
      assert (Hcfp_ok : forall c, c < pcr_n_cons rp ->
        let cfp := if (c <? S k) || negb (s0 =? s) then full_ph_at (S g) s0 else q in
        count_of (kn_all ks10 c) (FPhase (m_full s0)) = cfp /\
        count_of (kn_all ks10 c) (FPhase (m_empty rp s0)) >= cfp - 1 /\
        (forall ph cvc, ph < cfp -> mb_completed_vcs mbf0 ph = Some cvc -> forall q0, cvc q0 <= rs_vc (es_roles st10 c) q0)).
      { intros c Hc; cbv zeta; destruct (Nat.eq_dec c k) as [->|Hne].
        - rewrite (proj2 (Nat.ltb_lt k (S k)) ltac:(lia)); cbn [orb]; rewrite K10a; destruct (Nat.eq_dec s0 s) as [->|Hsne].
          + assert (Embf_eq : mbf0 = mbfs) by congruence; subst mbf0; rewrite Hfp'_s.
            split; [exact Hks2_fs|split; [replace (S q - 1) with q by lia; exact Hks2_es|]].
            intros ph cvc Hph Hcv q0; destruct (Nat.eq_dec ph q) as [->|Hne_q].
            * assert (cvc = cvcs) by congruence; subst cvc; eapply Nat.le_trans; [apply (proj2 (Hst8_vck_ge q0))|eapply Nat.le_trans; [apply B7|apply X7]].
            * destruct (Hcl0 k Hk) as (_ & _ & Hcv0); rewrite Nat.ltb_irrefl, Nat.eqb_refl in Hcv0; cbn [negb orb] in Hcv0;
              eapply Nat.le_trans; [apply (Hcv0 ph cvc ltac:(lia) Hcv q0)|apply Hvc_mono].
          + destruct (Hcl0 k Hk) as (C1 & C2 & C3); rewrite (proj2 (Nat.eqb_neq s0 s) Hsne) in C1, C2, C3; cbn [negb] in C1, C2, C3; rewrite orb_true_r in C1, C2, C3.
            pose proof (kbound_count_le _ _ (FPhase (m_full s0)) (proj1 (proj1 Hks2_kb k))) as Hle;
            cbn [cur_bound] in Hle; unfold phase_of, st2 in Hle; cbn [es_mbars upd_role] in Hle; rewrite E5, Embf0, Fph0 in Hle;
            split; [pose proof (proj1 (Hks2_al (FPhase (m_full s0)))); lia
                   |split; [eapply Nat.le_trans; [exact C2|apply (proj1 (Hks2_al (FPhase (m_empty rp s0))))]
                           |intros ph cvc Hph Hcv q0; eapply Nat.le_trans; [apply (C3 ph cvc Hph Hcv q0)|apply Hvc_mono]]].
        - assert (Ekn : kn_all ks10 c = kn_all ks c) by (rewrite K10a; unfold ks2, aw; cbn [teach set_kn kn_all]; rewrite upd_other by exact Hne; reflexivity).
          rewrite Ekn; assert (Elt : (c <? S k) = (c <? k)) by (destruct (Nat.ltb_spec c (S k)); destruct (Nat.ltb_spec c k); lia).
          rewrite Elt; destruct (Hcl0 c Hc) as (C1 & C2 & C3); split; [exact C1|split; [exact C2|intros ph cvc Hph Hcv q0; eapply Nat.le_trans; [apply (C3 ph cvc Hph Hcv q0)|apply Hvc_mono]]]. }
      assert (Hpl0_10 : count_of (kn_lead ks10 (prod_role rp)) (FPhase (m_empty rp s0)) >= full_ph_at (S g) s0 - 1 /\
                        stage_mraw_know st10 ks10 s0 (full_ph_at (S g) s0)).
      { split; [rewrite K10l; unfold ks2, aw; cbn [teach set_kn kn_lead]; rewrite upd_other by (unfold prod_role; lia); exact Hpl0|].
        intro Ec; destruct (Hraw0 Ec) as (mbr & Embr & R1r & R2r & R3r & R4r & R5r & R6r & R7r & R8r & R9r & R10r & R11r & R12r & R13r & R14r).
        exists mbr; split; [rewrite X15, B15 by (right; unfold m_raw, m_empty; lia); exact Embr|].
        split; [exact R1r|split; [exact R2r|split; [exact R3r|split; [intros r0 Hr0; eapply Nat.le_trans; [apply (R4r r0 Hr0)|apply Hvc_mono]|]]]].
        split; [exact R5r|split; [exact R6r|split; [exact R7r|split; [exact R8r|split; [exact R9r|split; [exact R10r|split; [exact R11r|split; [intros ph cvc Hcv; eapply Nat.le_trans; [apply (R12r ph cvc Hcv)|apply Hvc_mono]|]]]]]]]].
        rewrite K10a, K10l; unfold ks2, aw; cbn [teach set_kn kn_all kn_lead]; rewrite !upd_other by (unfold prod_role; lia); split; assumption. }
      assert (Hsl_common : forall x, In x (pcr_stage_slots rp s0) ->
        owner_eq_wgmma rp st10 x (sl_owner (es_slots st10 x)) /\
        (forall rr re, In (rr, re) (sl_readers (es_slots st10 x)) -> rr < pcr_n_cons rp /\ re <= own_epoch st10 rr) /\
        (full_ph_at (S g) s0 = 0 -> sl_writer (es_slots st10 x) = None /\ sl_proxy (es_slots st10 x) = VisNone /\
                                    sl_readers (es_slots st10 x) = [] /\ kn_rf ks10 x = []) /\
        (forall ph0, full_ph_at (S g) s0 = S ph0 -> stage_written_know st10 ks10 s0 ph0 mbf0 x)).
      { intros x Hx; destruct (Hsl0 x Hx) as (_ & Srd0 & S0 & Ssucc0 & _).
        assert (Hwp : sl_writer (es_slots st10 x) = sl_writer (es_slots st x) /\ sl_proxy (es_slots st10 x) = sl_proxy (es_slots st x) /\
                      (forall rr re, In (rr, re) (sl_readers (es_slots st10 x)) ->
                        (rr = k /\ re <= own_epoch st10 k /\ ((dr = true /\ s0 = s) \/ (has_p = true /\ s0 = prev) \/ s0 = s)) \/ In (rr, re) (sl_readers (es_slots st x)))).
        { destruct (X14 x) as (W10 & P10x & Rd10); destruct (B14 x) as (W9 & P9x & Rd9).
          destruct (Nat.eq_dec s0 s) as [->|Hsne].
          - rewrite J4, P5 in W9, P9x, Rd9; unfold st6 in W9, P9x, Rd9; cbn [es_slots upd_role] in W9, P9x, Rd9;
            destruct (I13 x Hx) as (_ & W5 & Rd5 & P5x); rewrite W5 in W9; rewrite Rd5 in Rd9; rewrite P5x in P9x;
            unfold st4 in W9, P9x, Rd9; cbn [es_slots upd_role] in W9, P9x, Rd9;
            destruct (R15 x Hx) as (W3 & P3x & _ & Rd3 & Rd3o); unfold st2 in W3, P3x, Rd3o; cbn [es_slots upd_role] in W3, P3x, Rd3o; rewrite E4 in W3, P3x, Rd3o;
            split; [congruence|split; [congruence|intros rr re Hin; destruct (Rd10 rr re Hin) as [(_ & _ & -> & ->)|H9]; [left; repeat split; [lia|right; right; reflexivity]|];
              destruct (Rd9 rr re H9) as [(_ & _ & -> & ->)|H8]; [left; split; [reflexivity|split; [unfold own_epoch; apply X7|right; right; reflexivity]]|];
              destruct (Nat.eq_dec rr k) as [->|Hne]; [left; split; [reflexivity|split; [destruct (Rd3 k re H8) as [_ Hle]; unfold own_epoch in *; rewrite <- Hst8_vck in Hle; eapply Nat.le_trans; [exact Hle|eapply Nat.le_trans; [apply B7|apply X7]]|right; right; reflexivity]]
                                                      |right; apply Rd3o; assumption]]].
          - assert (Hni : ~ In x (pcr_stage_slots rp s)) by (intro Hin; exact (pcr_Hslots_disj rp Hwf s0 s x Hs0 Hs Hsne Hx Hin)).
            rewrite (Hst8_sl_oth x Hni) in W9, P9x, Rd9; split; [congruence|split; [congruence|]];
            intros rr re Hin; destruct (Rd10 rr re Hin) as [(_ & Hin_s & _)|H9]; [contradiction|];
            destruct (Rd9 rr re H9) as [(Ehp & Hin_p & -> & ->)|H8]; [|right; exact H8];
            left; split; [reflexivity|split; [unfold own_epoch; apply X7|right; left; split; [exact Ehp|destruct (Nat.eq_dec s0 prev); [assumption|exfalso; exact (pcr_Hslots_disj rp Hwf s0 prev x Hs0 Hprev_lt n Hx Hin_p)]]]]. }
        destruct Hwp as (Ww & Wp & Wr).
        split; [apply (X13 s0 Hs0 x Hx)|].
        split; [intros rr re Hin; destruct (Wr rr re Hin) as [(-> & Hle & _)|Hold]; [split; assumption|destruct (Srd0 rr re Hold) as [H1 H2]; split; [exact H1|eapply Nat.le_trans; [exact H2|apply Hown_mono]]]|].
        split.
        { intros Hf0; assert (Hnes : s0 <> s) by (intro; subst; rewrite Hfp'_s in Hf0; lia);
          assert (Hni_s : ~ In x (pcr_stage_slots rp s)) by (intro Hin; exact (pcr_Hslots_disj rp Hwf s0 s x Hs0 Hs Hnes Hx Hin));
          assert (Hnep : has_p = true -> s0 <> prev).
          { intros Ehp Heq; subst s0; pose proof Ehp as Ehp'; unfold has_p, has_prev_of in Ehp'; apply andb_prop in Ehp' as [Hg0 _]; apply negb_true_iff, Nat.eqb_neq in Hg0;
            unfold full_ph_at in Hf0; rewrite rev_of_succ in Hf0 by assumption; fold s in Hf0; rewrite (proj2 (Nat.eqb_neq prev s) (Hprev_neq Ehp)) in Hf0;
            unfold prev in Hf0; rewrite rev_of_prev in Hf0 by lia; lia. }
          destruct (S0 Hf0) as (A1 & A2 & A3 & A4); split; [congruence|split; [congruence|split; [|rewrite K10rf, K4rfo by exact Hni_s; exact A4]]];
          destruct (sl_readers (es_slots st10 x)) as [|[rr re] tl] eqn:Er; [reflexivity|];
          destruct (Wr rr re (or_introl eq_refl)) as [(_ & _ & [[_ Hc]|[[Hhp Hc]|Hc]])|Hold]; [contradiction|exfalso; exact (Hnep Hhp Hc)|contradiction|rewrite A3 in Hold; contradiction]. }
        intros ph0 Hph0; specialize (Ssucc0 ph0 Hph0); unfold stage_written_know in *; rewrite Wp, Ww, K10px.
        destruct (pcr_conv_mode rp) eqn:Ecm_rp.
        - destruct Ssucc0 as (Spx & we & pf & cvc & Sw & Hpxx & Hcv & Hwe & Hdfw & Hdff & Hrf_p & Hcl_w).
          assert (Hdn_f0 : kn_done ks10 (m_full s0) = kn_done ks (m_full s0)).
          { assert (H1 : dr = false \/ m_full s0 <> m_empty rp s) by (right; unfold m_full, m_empty; lia);
            assert (H2 : has_p = false \/ m_full s0 <> m_empty rp prev) by (right; unfold m_full, m_empty; lia);
            destruct (K10nd (m_full s0) H1) as [_ Hd1]; destruct (K9nd (m_full s0) H2) as [_ Hd2]; rewrite Hd1, Hd2; reflexivity. }
          assert (Hrf_p10 : forall n0, In (FFence (prod_role rp), n0) (kn_rf ks10 x) -> In (FFence (prod_role rp), n0) (kn_rf ks x)).
          { intros n0 Hin; rewrite K10rf in Hin; destruct (K4rf x (FFence (prod_role rp)) n0 Hin) as [Hold|(_ & Heq & _)]; [exact Hold|injection Heq; lia]. }
          split; [exact Spx|exists we, pf, cvc; rewrite Hdn_f0; split; [exact Sw|split; [exact Hpxx|split; [exact Hcv|split; [exact Hwe|split; [exact Hdfw|split; [exact Hdff|split]]]]]]].
          + intros n0 Hin; apply Hrf_p; apply Hrf_p10; exact Hin.
          + intros c Hc Hlt; destruct (Nat.eq_dec c k) as [->|Hne].
            * rewrite K10a in Hlt |- *; destruct (Nat.eq_dec s0 s) as [->|Hsne].
              -- split; [eapply Nat.le_trans; [exact Hdfw|apply (proj2 (Hks2_al (FAcc (prod_role rp))))]
                        |split; [eapply Nat.le_trans; [exact Hdff|apply (proj2 (Hks2_al (FFence (prod_role rp))))]
                                |intros n0 Hin; eapply Nat.le_trans; [apply Hrf_p; apply Hrf_p10; exact Hin|apply (proj2 (Hks2_al (FFence (prod_role rp))))]]].
              -- destruct (Hcfp_ok k Hk) as [Ck1 _]; rewrite (proj2 (Nat.ltb_lt k (S k)) ltac:(lia)) in Ck1; cbn [orb] in Ck1; rewrite K10a in Ck1;
                 destruct (Hcl0 k Hk) as [Ck0 _]; rewrite (proj2 (Nat.eqb_neq s0 s) Hsne) in Ck0; cbn [negb] in Ck0; rewrite orb_true_r in Ck0;
                 destruct (Hcl_w k Hk ltac:(lia)) as (A1 & A2 & A3);
                 split; [eapply Nat.le_trans; [exact A1|apply (proj1 (Hks2_al _))]|split; [eapply Nat.le_trans; [exact A2|apply (proj1 (Hks2_al _))]|intros n0 Hin; eapply Nat.le_trans; [apply (A3 n0 (Hrf_p10 n0 Hin))|apply (proj1 (Hks2_al _))]]].
            * assert (Ekn : kn_all ks10 c = kn_all ks c) by (rewrite K10a; unfold ks2, aw; cbn [teach set_kn kn_all]; rewrite upd_other by exact Hne; reflexivity);
              rewrite Ekn in Hlt |- *; destruct (Hcl_w c Hc Hlt) as (A1 & A2 & A3);
              split; [exact A1|split; [exact A2|intros n0 Hin; apply A3; apply Hrf_p10; exact Hin]].
        - destruct Ssucc0 as (Spx & we & cvc & Sw & Hcv & Hwe & Henv);
          split; [exact Spx|exists we, cvc; split; [exact Sw|split; [exact Hcv|split; [exact Hwe|]]]];
          rewrite Henv_env by (pose proof (Hfenv0 ph0 cvc Hcv); lia); exact Henv. }
      (* Now split on whether adv_empty g s0 = true *)
      destruct (adv_empty g s0) eqn:Eadv.
      - (* Stage s0 advances m_empty during chunk g: either (has_p /\ s0 = prev) or (dr /\ s0 = s) *)
        rewrite (proj2 (Nat.ltb_lt k (pcr_n_cons rp)) Hk) in Hme0, Hsl0; cbn [andb] in Hme0, Hsl0.
        destruct Hme0 as (Eph0 & Ear0 & Hecv0 & Hed0 & Hcv_e0 & Hpart0).
        assert (Hcases : (has_p = true /\ s0 = prev) \/ (dr = true /\ s0 = s)).
        { unfold adv_empty in Eadv; fold has_p prev s dr in Eadv; apply orb_prop in Eadv as [H1|H2];
            [apply andb_prop in H1 as [H1a H1b]; apply Nat.eqb_eq in H1b; left; split; assumption
            |apply andb_prop in H2 as [H2a H2b]; apply Nat.eqb_eq in H2b; right; split; assumption]. }
        assert (Hfp_eq : full_ph_at (S g) s0 = S (empty_ph_at g s0)).
        { destruct Hcases as [[Ehp ->]|[Edr ->]].
          - pose proof Ehp as Ehp'; unfold has_p, has_prev_of in Ehp'; apply andb_prop in Ehp' as [Hg0 Hdrp]; apply negb_true_iff, Nat.eqb_neq in Hg0; apply negb_true_iff in Hdrp;
            unfold full_ph_at, empty_ph_at, has_prev_of; rewrite (proj2 (Nat.eqb_neq g 0) Hg0), Hdrp; cbn [negb andb];
            rewrite rev_of_succ by assumption; fold s; rewrite (proj2 (Nat.eqb_neq prev s) (Hprev_neq Ehp));
            unfold prev; rewrite rev_of_prev, rev_of_at by lia; reflexivity.
          - rewrite Hfp'_s, Hep_s; reflexivity. }
        assert (Hep'_eq : empty_ph_at (S g) s0 = S (empty_ph_at g s0)) by (rewrite empty_ph_step, Eadv by exact Hs0; reflexivity).
        (* Extract unified updated mbe and kn_now/kn_done facts for stage s0 *)
        assert (Hupd_e :
          let ep0 := empty_ph_at g s0 in
          exists vc_at_arr,
            (forall q0, rs_vc (es_roles st10 k) q0 >= vc_at_arr q0 /\
              (forall cvc, mb_completed_vcs mbf0 ep0 = Some cvc -> cvc q0 <= vc_at_arr q0)) /\
            (forall x, In x (pcr_stage_slots rp s0) -> forall rr re, In (rr, re) (sl_readers (es_slots st10 x)) ->
              (rr < k -> knows (kn_now ks (m_empty rp s0)) (FAcc rr) re = true /\ re <= mb_phase_vc mbe0 rr) /\
              (rr = k -> re <= vc_at_arr k)) /\
            (forall x, In x (pcr_stage_slots rp s0) -> forall f0 n0, In (f0, n0) (kn_rf ks10 x) ->
              exists r0, f0 = FFence r0 /\
                ((r0 < pcr_n_cons rp /\ (r0 < k -> knows (kn_now ks (m_empty rp s0)) (FFence r0) n0 = true) /\ (r0 = k -> n0 <= kn_fence ks4 k)) \/
                 (pcr_conv_mode rp = true /\ r0 = prod_role rp /\ n0 <= count_of (kn_lead ks2 k) (FFence (prod_role rp))))) /\
            let mvc' := vc_join (mb_phase_vc mbe0) vc_at_arr in
            let now' := know_join (learn (FAcc k) (vc_at_arr k) (learn (FFence k) (kn_fence ks4 k) (kn_lead ks2 k))) (kn_now ks (m_empty rp s0)) in
            if S k <? pcr_n_cons rp then
              es_mbars st10 (m_empty rp s0) = Some (mk_mbar_record (mb_init_arrivals mbe0) (mb_init_role mbe0) (mb_init_vc mbe0) (mb_fenced_init mbe0)
                ep0 (128 * S k) 0 0 0 mvc' [] (mb_completed_vcs mbe0)) /\
              kn_now ks10 (m_empty rp s0) = now' /\ kn_done ks10 (m_empty rp s0) = kn_done ks (m_empty rp s0)
            else
              exists env_e, S (rs_vc (es_roles st (env_role rp)) (env_role rp)) <= env_e /\
                let cvce := vc_set (env_role rp) env_e mvc' in
                es_mbars st10 (m_empty rp s0) = Some (mk_mbar_record (mb_init_arrivals mbe0) (mb_init_role mbe0) (mb_init_vc mbe0) (mb_fenced_init mbe0)
                  (S ep0) 0 0 0 0 vc_empty [] (fun ph => if ph =? ep0 then Some cvce else mb_completed_vcs mbe0 ph)) /\
                kn_now ks10 (m_empty rp s0) = [] /\
                kn_done ks10 (m_empty rp s0) = learn (FPhase (m_empty rp s0)) (S ep0) now').
        { assert (Hprod_rf_k : forall x n0, In x (pcr_stage_slots rp s0) -> pcr_conv_mode rp = true ->
            In (FFence (prod_role rp), n0) (kn_rf ks10 x) -> n0 <= count_of (kn_lead ks2 k) (FFence (prod_role rp))).
          { intros x n0 Hx Ec Hin; destruct (Hsl_common x Hx) as (_ & _ & _ & Hsw);
            specialize (Hsw (empty_ph_at g s0) Hfp_eq); unfold stage_written_know in Hsw; rewrite Ec in Hsw;
            destruct Hsw as (_ & we & pf & cvc & _ & _ & _ & _ & _ & _ & _ & Hcl_w);
            destruct (Hcfp_ok k Hk) as [Ck1 _]; rewrite (proj2 (Nat.ltb_lt k (S k)) ltac:(lia)) in Ck1; cbn [orb] in Ck1;
            destruct (Hcl_w k Hk ltac:(lia)) as (_ & _ & Hrf_k); specialize (Hrf_k n0 Hin); rewrite K10a in Hrf_k;
            assert (Hal : count_of (kn_all ks2 k) (FFence (prod_role rp)) <= count_of (kn_lead ks2 k) (FFence (prod_role rp)))
              by (unfold ks2, aw; cbn [teach set_kn kn_all kn_lead]; rewrite !upd_same; apply count_of_join_le_r; apply Hall_le); lia. }
          destruct Hcases as [[Ehp ->]|[Edr ->]].
          - (* s0 = prev, has_p = true *)
            assert (Hne_sp : dr = false \/ m_empty rp prev <> m_empty rp s)
              by (right; unfold m_empty; pose proof (Hprev_neq Ehp); lia).
            assert (Hni_s : forall x, In x (pcr_stage_slots rp prev) -> ~ In x (pcr_stage_slots rp s))
              by (intros x Hx Hin; exact (pcr_Hslots_disj rp Hwf prev s x Hprev_lt Hs (Hprev_neq Ehp) Hx Hin)).
            exists (rs_vc (es_roles st9 k)).
            split.
            + intros q0; split; [pose proof (X7 q0); lia|intros cvc Hcv; destruct (Hcl0 k Hk) as (_ & _ & Hcv0);
                rewrite (proj2 (Nat.eqb_neq prev s) (Hprev_neq Ehp)) in Hcv0; cbn [negb] in Hcv0; rewrite orb_true_r in Hcv0;
                eapply Nat.le_trans; [apply (Hcv0 (empty_ph_at g prev) cvc ltac:(lia) Hcv q0)|eapply Nat.le_trans; [apply (proj1 (Hst8_vck_ge q0))|apply B7]]].
            + split.
              * intros x Hx rr re Hin; rewrite (X12 x (Hni_s x Hx)) in Hin; destruct (B14 x) as (_ & _ & Rd9);
                destruct (Rd9 rr re Hin) as [(_ & _ & -> & ->)|H8]; [split; [lia|intros _; unfold own_epoch; lia]|];
                rewrite (Hst8_sl_oth x (Hni_s x Hx)) in H8; destruct (Hsl0 x Hx) as (_ & Srd0 & _ & _ & (Hp1 & _ & _));
                split; [apply Hp1; exact H8|intros ->; destruct (Srd0 k re H8) as [_ Hle]; unfold own_epoch in *; eapply Nat.le_trans; [exact Hle|eapply Nat.le_trans; [apply (proj1 (Hst8_vck_ge k))|apply B7]]].
              * split.
                -- intros x Hx f0 n0 Hin; pose proof Hin as Hin10; rewrite K10rf, K4rfo in Hin by (apply Hni_s; exact Hx);
                   destruct (Hsl0 x Hx) as (_ & _ & _ & _ & (_ & Hp2 & _)); destruct (Hp2 f0 n0 Hin) as (r0 & -> & [[Hr0 Hlt]|[Ec [-> _]]]).
                   ++ exists r0; split; [reflexivity|left; split; [exact Hr0|split; [exact Hlt|intros ->; destruct (Hrf_gl x (FFence k) n0 Hin) as (r1 & Heq & _ & Hle); injection Heq as <-; assert (Ef2 : kn_fence ks2 k = kn_fence ks k) by reflexivity; lia]]].
                   ++ exists (prod_role rp); split; [reflexivity|right; split; [exact Ec|split; [reflexivity|apply (Hprod_rf_k x n0 Hx Ec Hin10)]]].
                -- specialize (B16 Ehp mbf0 mbe0 Embf0 Embe0); rewrite (X15 _ Hne_sp); destruct (K10nd _ Hne_sp) as [Hn10 Hd10]; rewrite Hn10, Hd10, Eph0 in *.
                   destruct (S k <? pcr_n_cons rp); [exact B16|destruct B16 as (He9 & Hm9 & Hn9 & Hd9); exists (S (rs_vc (es_roles st (env_role rp)) (env_role rp))); split; [lia|split; [exact Hm9|split; [exact Hn9|exact Hd9]]]].
          - (* s0 = s, dr = true *)
            assert (Embf_eq : mbf0 = mbfs) by congruence; subst mbf0;
            assert (Embe_eq : mbe0 = mbes) by congruence; subst mbe0.
            exists (rs_vc (es_roles st10 k)).
            split.
            + intros q0; split; [lia|intros cvc Hcv; rewrite Hep_s in Hcv; assert (cvc = cvcs) by congruence; subst cvc;
                eapply Nat.le_trans; [apply (proj2 (Hst8_vck_ge q0))|eapply Nat.le_trans; [apply B7|apply X7]]].
            + split.
              * intros x Hx rr re Hin; destruct (X14 x) as (_ & _ & Rd10); destruct (Rd10 rr re Hin) as [(_ & _ & -> & ->)|H9]; [split; [lia|intros _; unfold own_epoch; lia]|].
                assert (Hni_p : has_p = true -> ~ In x (pcr_stage_slots rp prev)) by (intros Ehp Hin'; exact (pcr_Hslots_disj rp Hwf s prev x Hs Hprev_lt (Nat.neq_sym _ _ (Hprev_neq Ehp)) Hx Hin')).
                destruct (B14 x) as (_ & _ & Rd9); destruct (Rd9 rr re H9) as [(Ehp & Hin' & _)|H8]; [exfalso; exact (Hni_p Ehp Hin')|].
                rewrite J4, P5 in H8; unfold st6 in H8; cbn [es_slots upd_role] in H8; destruct (I13 x Hx) as (_ & _ & Rd5 & _); rewrite Rd5 in H8;
                unfold st4 in H8; cbn [es_slots upd_role] in H8; destruct (R15 x Hx) as (_ & _ & _ & Rd3 & Rd3o).
                destruct (Nat.eq_dec rr k) as [->|Hne]; [split; [lia|intros _; destruct (Rd3 k re H8) as [_ Hle]; unfold own_epoch in *; rewrite <- Hst8_vck in Hle; eapply Nat.le_trans; [exact Hle|eapply Nat.le_trans; [apply B7|apply X7]]]|].
                specialize (Rd3o rr re Hne H8); unfold st2 in Rd3o; cbn [es_slots upd_role] in Rd3o; rewrite E4 in Rd3o;
                destruct (Hsl0 x Hx) as (_ & _ & _ & _ & (Hp1 & _ & _)); split; [apply Hp1; exact Rd3o|lia].
              * split.
                -- intros x Hx f0 n0 Hin; pose proof Hin as Hin10; rewrite K10rf in Hin; destruct (K4rf x f0 n0 Hin) as [Hold|(_ & -> & Hle)].
                   ++ destruct (Hsl0 x Hx) as (_ & _ & _ & _ & (_ & Hp2 & _)); destruct (Hp2 f0 n0 Hold) as (r0 & -> & [[Hr0 Hlt]|[Ec [-> _]]]).
                      ** exists r0; split; [reflexivity|left; split; [exact Hr0|split; [exact Hlt|intros ->; destruct (Hrf_gl x (FFence k) n0 Hold) as (r1 & Heq & _ & Hle); injection Heq as <-; assert (Ef2 : kn_fence ks2 k = kn_fence ks k) by reflexivity; lia]]].
                      ** exists (prod_role rp); split; [reflexivity|right; split; [exact Ec|split; [reflexivity|apply (Hprod_rf_k x n0 Hx Ec Hin10)]]].
                   ++ exists k; split; [reflexivity|left; split; [exact Hk|split; [lia|intros _; exact Hle]]].
                -- specialize (X16 Edr); rewrite Eph0 in *.
                   destruct (S k <? pcr_n_cons rp); [exact X16|destruct X16 as (He10 & Hm10 & Hn10 & Hd10); exists (S (rs_vc (es_roles st9 (env_role rp)) (env_role rp))); split; [pose proof (B11 (env_role rp)); lia|split; [exact Hm10|split; [exact Hn10|exact Hd10]]]]. }
        destruct Hupd_e as (vc_arr & Hvc_arr & Hrd_arr & Hrf_arr & Hres_e).
        assert (Hkn_lead_f : count_of (kn_lead ks2 k) (FPhase (m_full s0)) = full_ph_at (S g) s0).
        { pose proof (kbound_count_le _ _ (FPhase (m_full s0)) (proj2 (proj1 Hks2_kb k))) as Hle;
          cbn [cur_bound] in Hle; unfold phase_of, st2 in Hle; cbn [es_mbars upd_role] in Hle; rewrite E5, Embf0, Fph0 in Hle;
          destruct (Hcfp_ok k Hk) as [C1 _]; rewrite (proj2 (Nat.ltb_lt k (S k)) ltac:(lia)) in C1; cbn [orb] in C1; rewrite K10a in C1;
          assert (Hal : count_of (kn_all ks2 k) (FPhase (m_full s0)) <= count_of (kn_lead ks2 k) (FPhase (m_full s0)))
            by (unfold ks2, aw; cbn [teach set_kn kn_all kn_lead]; rewrite !upd_same; apply count_of_join_le_r; apply Hall_le); lia. }
        assert (Hconv_lead_k : forall x ph0, In x (pcr_stage_slots rp s0) -> pcr_conv_mode rp = true -> full_ph_at (S g) s0 = S ph0 ->
          exists we pf, sl_writer (es_slots st10 x) = Some (prod_role rp, we) /\ kn_px ks10 x = Some (prod_role rp, pf) /\
            we <= count_of (kn_lead ks2 k) (FAcc (prod_role rp)) /\ pf <= count_of (kn_lead ks2 k) (FFence (prod_role rp))).
        { intros x ph0 Hx Ec Hph0; destruct (Hsl_common x Hx) as (_ & _ & _ & Hsw); specialize (Hsw ph0 Hph0); unfold stage_written_know in Hsw; rewrite Ec in Hsw;
          destruct Hsw as (_ & we & pf & cvc & Sw & Hpxx & _ & _ & _ & _ & _ & Hcl_w);
          destruct (Hcfp_ok k Hk) as [Ck1 _]; rewrite (proj2 (Nat.ltb_lt k (S k)) ltac:(lia)) in Ck1; cbn [orb] in Ck1;
          destruct (Hcl_w k Hk ltac:(lia)) as (Aw & Af & _); rewrite K10a in Aw, Af;
          assert (Hal1 : count_of (kn_all ks2 k) (FAcc (prod_role rp)) <= count_of (kn_lead ks2 k) (FAcc (prod_role rp)))
            by (unfold ks2, aw; cbn [teach set_kn kn_all kn_lead]; rewrite !upd_same; apply count_of_join_le_r; apply Hall_le);
          assert (Hal2 : count_of (kn_all ks2 k) (FFence (prod_role rp)) <= count_of (kn_lead ks2 k) (FFence (prod_role rp)))
            by (unfold ks2, aw; cbn [teach set_kn kn_all kn_lead]; rewrite !upd_same; apply count_of_join_le_r; apply Hall_le);
          exists we, pf; repeat split; try assumption; lia. }
        destruct (Nat.ltb_spec (S k) (pcr_n_cons rp)) as [Hlt|Hge].
        + (* Still partial: S k < pcr_n_cons rp *)
          destruct Hres_e as (Hmbe10 & Hnw10 & Hdn10).
          eexists mbf0, _. split; [exact Embf0_10|split; [exact Hmbe10|]].
          cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs].
          split; [exact Fia0|split; [exact Fir0|split; [exact Ffi0|split; [exact Eia0|split; [exact Eir0|split; [exact Efi0|]]]]]].
          split; [intros r0 Hr0; destruct (Hiv0 r0 Hr0) as [Iv1 Iv2]; split; eapply Nat.le_trans; [exact Iv1|apply Hvc_mono|exact Iv2|apply Hvc_mono]|].
          split; [exact Fph0|split; [exact Far0|split; [exact Ftx0|split; [exact Fis0|split; [exact Fcm0|split; [exact Fps0|]]]]]].
          split; [exact Hfcv0|split; [intros ph cvc Hcv; eapply Nat.le_trans; [apply (Hfenv0 ph cvc Hcv)|apply Hvc_mono]|]].
          split; [exact Hpl0_10|split; [exact Hcfp_ok|]].
          split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]].
          split.
          * split; [reflexivity|split; [reflexivity|split; [exact Hecv0|]]].
            split; [rewrite Hdn10; exact Hed0|split; [exact Hcv_e0|]].
            intros _; rewrite Hnw10; split;
              [eapply Nat.le_trans; [|apply count_of_join_ge_l]; rewrite count_of_learn_other by discriminate; rewrite count_of_learn_other by discriminate; lia
              |intros cvc Hcv q0; eapply Nat.le_trans; [apply (proj2 (Hvc_arr q0) cvc Hcv)|apply vc_join_ge_r]].
          * intros x Hx; destruct (Hsl_common x Hx) as (C1 & C2 & C3 & C4).
            split; [exact C1|split; [exact C2|split; [exact C3|split; [exact C4|]]]].
            split.
            -- intros rr re Hin Hlt_rr; rewrite Hnw10; destruct (Hrd_arr x Hx rr re Hin) as [Hlt0 Heq0].
               destruct (Nat.eq_dec rr k) as [->|Hne].
               ++ specialize (Heq0 eq_refl); split; [apply knows_iff; eapply Nat.le_trans; [|apply count_of_join_ge_l]; rewrite count_of_learn_same; lia|eapply Nat.le_trans; [exact Heq0|apply vc_join_ge_r]].
               ++ destruct (Hlt0 ltac:(lia)) as [Hkn Hvc]; split; [apply knows_iff; apply knows_iff in Hkn; eapply Nat.le_trans; [exact Hkn|apply count_of_join_ge_r]|eapply Nat.le_trans; [exact Hvc|apply vc_join_ge_l]].
            -- split.
               ++ intros f0 n0 Hin; destruct (Hrf_arr x Hx f0 n0 Hin) as (r0 & -> & [[Hr0 [Hlt0 Heq0]]|[Ec [-> Hle_p]]]).
                  ** exists r0; split; [reflexivity|left; split; [exact Hr0|intros Hlt_r0; rewrite Hnw10]].
                     destruct (Nat.eq_dec r0 k) as [->|Hne];
                       [specialize (Heq0 eq_refl); apply knows_iff; eapply Nat.le_trans; [|apply count_of_join_ge_l]; rewrite count_of_learn_other by discriminate; rewrite count_of_learn_same; lia
                       |apply knows_iff; specialize (Hlt0 ltac:(lia)); apply knows_iff in Hlt0; eapply Nat.le_trans; [exact Hlt0|apply count_of_join_ge_r]].
                  ** exists (prod_role rp); split; [reflexivity|right; split; [exact Ec|split; [reflexivity|intros _; rewrite Hnw10; apply knows_iff; eapply Nat.le_trans; [|apply count_of_join_ge_l]; rewrite count_of_learn_other by discriminate; rewrite count_of_learn_other by (intro H0; injection H0; unfold prod_role; lia); exact Hle_p]]].
               ++ intros Ec _ ph0 Hph0; destruct (Hconv_lead_k x ph0 Hx Ec Hph0) as (we & pf & Sw & Hpxx & Hwe & Hpf); rewrite Sw, Hpxx, Hnw10;
                  split; [reflexivity|split; [reflexivity|split;
                    [apply knows_iff; eapply Nat.le_trans; [|apply count_of_join_ge_l]; rewrite count_of_learn_other by (intro H0; injection H0; unfold prod_role; lia); rewrite count_of_learn_other by discriminate; exact Hwe
                    |apply knows_iff; eapply Nat.le_trans; [|apply count_of_join_ge_l]; rewrite count_of_learn_other by discriminate; rewrite count_of_learn_other by (intro H0; injection H0; unfold prod_role; lia); exact Hpf]]].
        + (* Final consumer: S k = pcr_n_cons rp -> phase completes! *)
          destruct Hres_e as (env_e & Henv_le & Hmbe10 & Hnw10 & Hdn10).
          eexists mbf0, _. split; [exact Embf0_10|split; [exact Hmbe10|]].
          cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs].
          split; [exact Fia0|split; [exact Fir0|split; [exact Ffi0|split; [exact Eia0|split; [exact Eir0|split; [exact Efi0|]]]]]].
          split; [intros r0 Hr0; destruct (Hiv0 r0 Hr0) as [Iv1 Iv2]; split; eapply Nat.le_trans; [exact Iv1|apply Hvc_mono|exact Iv2|apply Hvc_mono]|].
          split; [exact Fph0|split; [exact Far0|split; [exact Ftx0|split; [exact Fis0|split; [exact Fcm0|split; [exact Fps0|]]]]]].
          split; [exact Hfcv0|split; [intros ph cvc Hcv; eapply Nat.le_trans; [apply (Hfenv0 ph cvc Hcv)|apply Hvc_mono]|]].
          split; [exact Hpl0_10|split; [exact Hcfp_ok|]].
          split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]].
          split.
          * rewrite Hep'_eq; split; [reflexivity|split; [reflexivity|]].
            split; [intros ph Hph; destruct (Nat.eqb_spec ph (empty_ph_at g s0)) as [->|Hne]; [eexists; reflexivity|apply Hecv0; lia]|].
            split.
            -- intros _; rewrite Hdn10; split.
               ++ rewrite count_of_learn_same; pose proof (kbound_count_le _ _ (FPhase (m_empty rp s0)) (proj2 (proj1 (proj2 Hkb10) (m_empty rp s0)))) as Hle;
                  cbn [cur_bound] in Hle; unfold phase_of in Hle; rewrite Hmbe10, Hdn10 in Hle; cbn [mb_phase] in Hle; rewrite count_of_learn_same in Hle; lia.
               ++ rewrite count_of_learn_other by (intro H0; injection H0; unfold m_full, m_empty; lia);
                  eapply Nat.le_trans; [|apply count_of_join_ge_l]; rewrite count_of_learn_other by discriminate; rewrite count_of_learn_other by discriminate; lia.
            -- intros ph cvc Hph Hcv; destruct (Nat.eqb_spec ph (empty_ph_at g s0)) as [->|Hne]; [|apply Hcv_e0; [lia|exact Hcv]].
               eexists; split; [reflexivity|intros q0; unfold vc_set; destruct (Nat.eqb_spec q0 (env_role rp)) as [->|Hne_e];
                 [pose proof (Hfenv0 _ cvc Hcv); lia|eapply Nat.le_trans; [apply (proj2 (Hvc_arr q0) cvc Hcv)|apply vc_join_ge_r]]].
          * intros x Hx; destruct (Hsl_common x Hx) as (C1 & C2 & C3 & C4).
            split; [exact C1|split; [exact C2|split; [exact C3|split; [exact C4|]]]].
            intros _; rewrite Hep'_eq; split.
            -- intros rr re Hin; destruct (C2 rr re Hin) as [Hrr _]; destruct (Hrd_arr x Hx rr re Hin) as [Hlt0 Heq0].
               split; [exact Hrr|split; [lia|]].
               destruct (Nat.eq_dec rr k) as [->|Hne].
               ++ specialize (Heq0 eq_refl); split.
                  ** rewrite Hdn10; apply knows_iff; rewrite count_of_learn_other by discriminate;
                     eapply Nat.le_trans; [|apply count_of_join_ge_l]; rewrite count_of_learn_same; lia.
                  ** eexists; replace (S (empty_ph_at g s0) - 1) with (empty_ph_at g s0) by lia; rewrite Nat.eqb_refl; split; [reflexivity|unfold vc_set; rewrite (proj2 (Nat.eqb_neq k (env_role rp)) Hk_ne_env); eapply Nat.le_trans; [exact Heq0|apply vc_join_ge_r]].
               ++ destruct (Hlt0 ltac:(lia)) as [Hkn Hvc]; split.
                  ** rewrite Hdn10; apply knows_iff; apply knows_iff in Hkn; rewrite count_of_learn_other by discriminate;
                     eapply Nat.le_trans; [exact Hkn|apply count_of_join_ge_r].
                  ** eexists; replace (S (empty_ph_at g s0) - 1) with (empty_ph_at g s0) by lia; rewrite Nat.eqb_refl; split; [reflexivity|unfold vc_set; rewrite (proj2 (Nat.eqb_neq rr (env_role rp)) ltac:(unfold env_role, n_roles; lia)); eapply Nat.le_trans; [exact Hvc|apply vc_join_ge_l]].
            -- split.
               ++ intros f0 n0 Hin; destruct (Hrf_arr x Hx f0 n0 Hin) as (r0 & -> & [[Hr0 [Hlt0 Heq0]]|[Ec [-> Hle_p]]]).
                  ** split; [lia|rewrite Hdn10; apply knows_iff; rewrite count_of_learn_other by discriminate].
                     destruct (Nat.eq_dec r0 k) as [->|Hne];
                       [specialize (Heq0 eq_refl); eapply Nat.le_trans; [|apply count_of_join_ge_l]; rewrite count_of_learn_other by discriminate; rewrite count_of_learn_same; lia
                       |specialize (Hlt0 ltac:(lia)); apply knows_iff in Hlt0; eapply Nat.le_trans; [exact Hlt0|apply count_of_join_ge_r]].
                  ** split; [lia|rewrite Hdn10; apply knows_iff; rewrite count_of_learn_other by discriminate; eapply Nat.le_trans; [|apply count_of_join_ge_l]; rewrite count_of_learn_other by discriminate; rewrite count_of_learn_other by (intro H0; injection H0; unfold prod_role; lia); exact Hle_p].
               ++ intros Ec ph0 Hph0; destruct (Hconv_lead_k x ph0 Hx Ec Hph0) as (we & pf & Sw & Hpxx & Hwe & Hpf); rewrite Sw, Hpxx, Hdn10;
                  split; [reflexivity|split; [reflexivity|split;
                    [apply knows_iff; rewrite count_of_learn_other by discriminate; eapply Nat.le_trans; [|apply count_of_join_ge_l]; rewrite count_of_learn_other by (intro H0; injection H0; unfold prod_role; lia); rewrite count_of_learn_other by discriminate; exact Hwe
                    |apply knows_iff; rewrite count_of_learn_other by discriminate; eapply Nat.le_trans; [|apply count_of_join_ge_l]; rewrite count_of_learn_other by discriminate; rewrite count_of_learn_other by (intro H0; injection H0; unfold prod_role; lia); exact Hpf]]].
      - (* Stage s0 does NOT advance m_empty during chunk g *)
        cbn [andb] in Hme0, Hsl0; destruct Hme0 as (Eph0 & Ear0 & Hecv0 & Hed0 & Hcv_e0).
        assert (Hne_es : dr = false \/ m_empty rp s0 <> m_empty rp s).
        { destruct dr eqn:Edr; [|left; reflexivity]; right; unfold m_empty; intro Heq;
          assert (s0 = s) by lia; subst s0; unfold adv_empty in Eadv; fold s dr in Eadv; rewrite Edr, Nat.eqb_refl, orb_true_r in Eadv; discriminate. }
        assert (Hne_ep : has_p = false \/ m_empty rp s0 <> m_empty rp prev).
        { destruct has_p eqn:Ehp; [|left; reflexivity]; right; unfold m_empty; intro Heq;
          assert (s0 = prev) by lia; subst s0; unfold adv_empty in Eadv; fold has_p prev in Eadv; rewrite Ehp, Nat.eqb_refl in Eadv; discriminate. }
        assert (Embe0_10 : es_mbars st10 (m_empty rp s0) = Some mbe0) by (rewrite (X15 _ Hne_es), (B15 _ Hne_ep); exact Embe0).
        destruct (K10nd _ Hne_es) as [_ Hd10]; destruct (K9nd _ Hne_ep) as [_ Hd9].
        eexists mbf0, mbe0; split; [exact Embf0_10|split; [exact Embe0_10|]].
        split; [exact Fia0|split; [exact Fir0|split; [exact Ffi0|split; [exact Eia0|split; [exact Eir0|split; [exact Efi0|]]]]]].
        split; [intros r0 Hr0; destruct (Hiv0 r0 Hr0) as [Iv1 Iv2]; split; eapply Nat.le_trans; [exact Iv1|apply Hvc_mono|exact Iv2|apply Hvc_mono]|].
        split; [exact Fph0|split; [exact Far0|split; [exact Ftx0|split; [exact Fis0|split; [exact Fcm0|split; [exact Fps0|]]]]]].
        split; [exact Hfcv0|split; [intros ph cvc Hcv; eapply Nat.le_trans; [apply (Hfenv0 ph cvc Hcv)|apply Hvc_mono]|]].
        split; [exact Hpl0_10|split; [exact Hcfp_ok|]].
        split; [exact Etx0|split; [exact Eis0|split; [exact Ecm0|split; [exact Eps0|]]]].
        split; [split; [exact Eph0|split; [exact Ear0|split; [exact Hecv0|split; [rewrite Hd10, Hd9; exact Hed0|exact Hcv_e0]]]]|].
        intros x Hx; destruct (Hsl_common x Hx) as (C1 & C2 & C3 & C4).
        split; [exact C1|split; [exact C2|split; [exact C3|split; [exact C4|]]]].
        intros Heq.
        assert (Hne_s0 : s0 <> s).
        { intro Heqs; subst s0; rewrite Hfp'_s, empty_ph_step, Eadv, Hep_s in Heq by exact Hs; lia. }
        assert (Hne_p0 : has_p = true -> s0 <> prev).
        { intros Ehp Heqp; subst s0; unfold adv_empty in Eadv; fold has_p prev in Eadv; rewrite Ehp, Nat.eqb_refl in Eadv; discriminate. }
        assert (Hni_s : ~ In x (pcr_stage_slots rp s)) by (intro Hin; exact (pcr_Hslots_disj rp Hwf s0 s x Hs0 Hs Hne_s0 Hx Hin)).
        assert (Hni_p : has_p = true -> ~ In x (pcr_stage_slots rp prev)) by (intros Ehp Hin; exact (pcr_Hslots_disj rp Hwf s0 prev x Hs0 Hprev_lt (Hne_p0 Ehp) Hx Hin)).
        assert (Hsl_eq : es_slots st10 x = es_slots st x).
        { rewrite (X12 x Hni_s), B12, (Hst8_sl_oth x Hni_s); [reflexivity|destruct has_p eqn:Ehp; [right; apply Hni_p; reflexivity|left; reflexivity]]. }
        rewrite Hsl_eq, K10rf, (K4rfo x Hni_s), K10px, Hd10, Hd9; destruct (Hsl0 x Hx) as (_ & _ & _ & _ & Hsl5); apply Hsl5; exact Heq. }
    (* Now run pcc_epi_acts when dr = true *)
    destruct dr eqn:Edr.
    - destruct (cons_loop_inv_after_epi g k st10 ks10 p10 Hg Hk Edr Hp10k Hcpk10_k Hpre_epi) as (tr_e & st_e & ks_e & p_e & Hk_e & Hinv_e).
      exists ((tr1 ++ [(aw, act_phase st1 aw)] ++ tr3 ++ [(awf, act_phase st3 awf)] ++ tr5 ++ [(awc, act_phase st5 awc)] ++ tr7 ++ tr8 ++ tr9 ++ tr10) ++ tr_e), st_e, ks_e, p_e.
      split; [eapply ksched_trans; [exact Hk_pre|exact Hk_e]|exact Hinv_e].
    - assert (Hinv10 : cons_loop_inv g (S k) st10 ks10 p10).
      { destruct Hpre_epi as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 &
                              Aphi & Aprod & Apcl & Apcr & Arest).
        assert (Hp10_ext : forall r0, p10_post r0 = p10 r0)
          by (intros r0; unfold p10_post, set_prog; destruct (Nat.eqb_spec r0 k) as [->|]; [rewrite Hp10k; reflexivity|reflexivity]).
        unfold cons_loop_inv;
        split; [exact A1|split; [exact A2|split; [exact A3|split; [exact A4|split; [exact A5|split; [exact A6|split; [exact A7|split; [exact A8|split; [exact A9|split; [exact A10|split; [exact A11|]]]]]]]]]]].
        split; [intros r0 Hr0; rewrite <- Hp10_ext; apply Aphi; exact Hr0|].
        split; [rewrite <- Hp10_ext; exact Aprod|].
        split; [intros c Hc; rewrite <- Hp10_ext; apply Apcl; exact Hc|].
        split; [intros c Hc1 Hc2; rewrite <- Hp10_ext; apply Apcr; assumption|exact Arest]. }
      exists (tr1 ++ [(aw, act_phase st1 aw)] ++ tr3 ++ [(awf, act_phase st3 awf)] ++ tr5 ++ [(awc, act_phase st5 awc)] ++ tr7 ++ tr8 ++ tr9 ++ tr10), st10, ks10, p10.
      split; [exact Hk_pre|exact Hinv10].
  Qed.

  (** ** Full chunk loop, tail, and main theorems *)

  Lemma ksched_cons_loop : forall n g k st ks p,
    n = pcr_n_cons rp - k -> k <= pcr_n_cons rp ->
    cons_loop_inv g k st ks p ->
    exists tr st1 ks1 p1,
      ksched st ks p tr st1 ks1 p1 /\
      cons_loop_inv g (pcr_n_cons rp) st1 ks1 p1.
  Proof.
    induction n as [|n IH]; intros g k st ks p Hn Hk Hinv.
    - replace k with (pcr_n_cons rp) in * by lia; exists [], st, ks, p; split; [apply KSNil|exact Hinv].
    - destruct (ksched_cons_one g k st ks p ltac:(lia) Hinv) as (tr1 & st1 & ks1 & p1 & Hk1 & Hinv1).
      destruct (IH g (S k) st1 ks1 p1 ltac:(lia) ltac:(lia) Hinv1) as (tr2 & st2 & ks2 & p2 & Hk2 & Hinv2).
      exists (tr1 ++ tr2), st2, ks2, p2; split; [eapply ksched_trans; [exact Hk1|exact Hk2]|exact Hinv2].
  Qed.

  Lemma ksched_chunk_step : forall g st ks p,
    g < pcp_total P ->
    lock_inv g st ks p ->
    exists tr st1 ks1 p1,
      ksched st ks p tr st1 ks1 p1 /\
      lock_inv (S g) st1 ks1 p1.
  Proof.
    intros g st ks p Hg Hinv.
    destruct (ksched_prod_chunk g st ks p Hg Hinv) as (tr1 & st1 & ks1 & p1 & Hk1 & Hc0).
    destruct (ksched_cons_loop (pcr_n_cons rp) g 0 st1 ks1 p1 ltac:(lia) ltac:(lia) Hc0) as (tr2 & st2 & ks2 & p2 & Hk2 & Hcn).
    exists (tr1 ++ tr2), st2, ks2, p2; split; [eapply ksched_trans; [exact Hk1|exact Hk2]|apply cons_loop_done; exact Hcn].
  Qed.

  Lemma ksched_chunks : forall g,
    g <= pcp_total P ->
    exists tr st ks p,
      ksched (pc_st0 rp) kstate0 (pc_progs rp P) tr st ks p /\
      lock_inv g st ks p.
  Proof.
    induction g as [|g IH]; intros Hg.
    - exact ksched_init_to_lock0.
    - destruct (IH ltac:(lia)) as (tr1 & st1 & ks1 & p1 & Hk1 & Hinv1).
      destruct (ksched_chunk_step g st1 ks1 p1 ltac:(lia) Hinv1) as (tr2 & st2 & ks2 & p2 & Hk2 & Hinv2).
      exists (tr1 ++ tr2), st2, ks2, p2; split; [eapply ksched_trans; [exact Hk1|exact Hk2]|exact Hinv2].
  Qed.

  (** ** Phase 3: Tail schedule ([lock_inv (pcp_total P)] -> all programs empty & [quiet]) *)

  Lemma ksched_tail_from_lock : forall st ks p,
    lock_inv (pcp_total P) st ks p ->
    exists tr st' ks' p',
      ksched st ks p tr st' ks' p' /\
      (forall r, p' r = []) /\
      quiet st' = true.
  Proof.
    intros st ks p Hinv.
    destruct Hinv as (_ & Hnr & Hns & Hth & (Hbr0 & _) & _ & _ & _ & _ & _ &
                      Hphi & Hpprod & Hpcons & (Hpq & _ & Hppr) & Hcq &
                      _ & _ & Hmnon & Hstg).
    destruct Hpok as (_ & _ & _ & _ & _ & Htp_ok & Htq_ok).
    rewrite prod_chunks_from_done in Hpprod.
    assert (Hp_tail : forall r, r < n_roles rp -> p r = role_tail_full rp P r).
    { intros r Hr; destruct (Nat.lt_ge_cases r (pcr_n_cons rp)) as [Hlt|Hge].
      - rewrite (Hpcons r Hlt), cons_chunks_from_done; reflexivity.
      - replace r with (prod_role rp) by (unfold prod_role, n_roles in *; lia); exact Hpprod. }
    assert (Hq_empty : forall r, r < n_roles rp -> rs_wgmma_queue (es_roles st r) = [] /\ rs_wgmma_pending_regs (es_roles st r) = []).
    { intros r Hr; destruct (Nat.lt_ge_cases r (pcr_n_cons rp)) as [Hlt|Hge].
      - destruct (Hcq r Hlt) as (_ & Hpr & Hq); rewrite Nat.ltb_irrefl in Hq; cbn [andb] in Hq; split; assumption.
      - replace r with (prod_role rp) by (unfold prod_role, n_roles in *; lia); split; assumption. }
    (* Step 1: all roles execute pcp_tail_pre *)
    set (mid_tail := fun r => (if pcr_trailing_bar rp then [pc_bar0 rp] else []) ++ pcp_tail_post P r).
    destruct (ksched_all_roles_sc (pcp_tail_pre P) mid_tail (n_roles rp) st ks p ltac:(lia) Hnr Hth)
      as (tr1 & st1 & p1 & Hk1 & Hp1l & Hp1h & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & _ & _).
    { intros r Hr; split; [apply Htp_ok; exact Hr|split; [rewrite Hp_tail by exact Hr; reflexivity|apply Hq_empty; exact Hr]]. }
    (* Step 2: optional trailing pc_bar0 rp *)
    assert (Hbar : exists tr2 st2 ks2 p2,
      ksched st1 ks p1 tr2 st2 ks2 p2 /\
      (forall r, r < n_roles rp -> p2 r = pcp_tail_post P r) /\
      (forall r, n_roles rp <= r -> p2 r = []) /\
      es_n_roles st2 = n_roles rp /\ es_role_threads st2 = pc_threads rp /\
      es_mbars st2 = es_mbars st /\
      (forall r, r < n_roles rp -> rs_wgmma_queue (es_roles st2 r) = [] /\ rs_wgmma_pending_regs (es_roles st2 r) = [])).
    { destruct (pcr_trailing_bar rp) eqn:Etb.
      - assert (Hp1_bar : forall r, In r (all_roles rp) -> exists rest, p1 r = pc_bar0 rp :: rest).
        { intros r Hin; unfold all_roles in Hin; apply in_seq in Hin; exists (pcp_tail_post P r); rewrite Hp1l by lia; unfold mid_tail; reflexivity. }
        assert (Hwf_b : act_wf st1 (pc_bar0 rp) = true) by (apply (act_wf_bar0 rp Hwf st1); congruence).
        set (st2 := bar_sync_apply st1 (all_roles rp)).
        assert (Hs2 : epoch_step st1 (pc_bar0 rp) = Some st2).
        { rewrite epoch_step_unfold_wf by exact Hwf_b; unfold pc_bar0; cbn [epoch_step_core].
          assert (Hb0 : es_bars st1 0 = Some (all_roles rp, total_threads rp)) by (rewrite E6; exact Hbr0).
          rewrite (bar_ok_bound_same st1 0 _ _ Hb0), (bar_bind_bound st1 0 _ _ _ Hb0); reflexivity. }
        pose proof (bar_sync_keeps_queues st1 (all_roles rp)) as Hbk.
        destruct (Hbk 0) as (_ & _ & _ & _ & Bmb & _ & _ & _ & Bnr & _ & Bth).
        exists [(pc_bar0 rp, act_phase st1 (pc_bar0 rp))], st2, (teach st1 st2 ks (pc_bar0 rp)), (pass_barrier p1 (all_roles rp)).
        split; [eapply ksched_one; [eapply ReadyBar; [unfold all_roles, n_roles; discriminate|exact Hp1_bar]|exact Hs2|reflexivity]|].
        split. { intros r Hr; unfold pass_barrier, all_roles; rewrite (proj2 (nat_in_list_true_iff _ _) (proj2 (in_seq (n_roles rp) 0 r) ltac:(lia))), Hp1l by exact Hr; unfold mid_tail; reflexivity. }
        split. { intros r Hr; unfold pass_barrier, all_roles; destruct (nat_in_list r (seq 0 (n_roles rp))) eqn:Ein; [apply nat_in_list_true_iff, in_seq in Ein; lia|rewrite Hp1h by exact Hr; apply Hphi; exact Hr]. }
        split; [unfold st2; rewrite Bnr; congruence|split; [unfold st2; rewrite Bth; congruence|split; [unfold st2; rewrite Bmb; exact E5|]]].
        intros r Hr; destruct (Hbk r) as (Q1 & _ & Q3 & _); destruct (E8 r) as (_ & A1 & _ & A3); destruct (Hq_empty r Hr); unfold st2; split; congruence.
      - exists [], st1, ks, p1; split; [apply KSNil|].
        split; [intros r Hr; rewrite Hp1l by exact Hr; unfold mid_tail; reflexivity|].
        split; [intros r Hr; rewrite Hp1h by exact Hr; apply Hphi; exact Hr|].
        split; [congruence|split; [congruence|split; [exact E5|]]].
        intros r Hr; destruct (E8 r) as (_ & A1 & _ & A3); destruct (Hq_empty r Hr); split; congruence. }
    destruct Hbar as (tr2 & st2 & ks2 & p2 & Hk2 & Hp2l & Hp2h & B1 & B2 & B3 & B4).
    (* Step 3: all roles execute pcp_tail_post *)
    destruct (ksched_all_roles_sc (pcp_tail_post P) (fun _ => []) (n_roles rp) st2 ks2 p2 ltac:(lia) B1 B2)
      as (tr3 & st3 & p3 & Hk3 & Hp3l & Hp3h & _ & _ & _ & _ & F5 & _ & _ & _ & _ & _).
    { intros r Hr; split; [apply Htq_ok; exact Hr|split; [rewrite app_nil_r; apply Hp2l; exact Hr|apply B4; exact Hr]]. }
    exists (tr1 ++ tr2 ++ tr3), st3, ks2, p3.
    split; [eapply ksched_trans; [exact Hk1|eapply ksched_trans; [exact Hk2|exact Hk3]]|].
    split; [intros r; destruct (Nat.lt_ge_cases r (n_roles rp)) as [Hlt|Hge]; [apply Hp3l; exact Hlt|rewrite Hp3h by exact Hge; apply Hp2h; exact Hge]|].
    unfold quiet, tma_quiet; apply forallb_forall; intros m _; rewrite F5, B3.
    destruct (Nat.lt_ge_cases m (pcr_R rp)) as [Hlt|Hge].
    - destruct (Hstg m Hlt) as (mbf & _ & Embf & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fis & Fcm & _).
      unfold m_full in Embf; rewrite Embf, Fcm, Fis; reflexivity.
    - destruct (Nat.lt_ge_cases m (pcr_R rp + pcr_R rp)) as [Hlt2|Hge2].
      + set (s0 := m - pcr_R rp).
        assert (Hs0 : s0 < pcr_R rp) by lia.
        assert (Em : m = m_empty rp s0) by (unfold m_empty, s0; lia).
        destruct (Hstg s0 Hs0) as (_ & mbe & _ & Embe & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Eis & Ecm & _).
        rewrite Em, Embe, Ecm, Eis; reflexivity.
      + destruct (pcr_conv_mode rp) eqn:Ecm_rp.
        * destruct (Nat.lt_ge_cases m (3 * pcr_R rp)) as [Hlt3|Hge3].
          -- set (s0 := m - 2 * pcr_R rp).
             assert (Hs0 : s0 < pcr_R rp) by lia.
             assert (Em : m = m_raw rp s0) by (unfold m_raw, s0; lia).
             destruct (Hstg s0 Hs0) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [_ Hraw] & _).
             destruct (Hraw Ecm_rp) as (mbr & Embr & _ & _ & _ & _ & _ & _ & _ & Ris & Rcm & _).
             rewrite Em, Embr, Rcm, Ris; reflexivity.
          -- rewrite Hmnon; [reflexivity|intros s0 Hs0; unfold m_full, m_empty, m_raw; repeat split; lia].
        * rewrite Hmnon; [reflexivity|intros s0 Hs0; unfold m_full, m_empty; repeat split; [lia|lia|intro Ec; rewrite Ecm_rp in Ec; discriminate]].
  Qed.

  (** ** Main theorems: [pc_program_phased] and [pc_program_sound] *)

  Theorem pc_program_phased :
    thread_phased (pc_st0 rp) (pc_progs rp P).
  Proof.
    destruct (ksched_chunks (pcp_total P) ltac:(lia)) as (tr1 & st1 & ks1 & p1 & Hk1 & Hinv1).
    destruct (ksched_tail_from_lock st1 ks1 p1 Hinv1) as (tr2 & st2 & ks2 & p2 & Hk2 & Hp2 & Hq2).
    exists (tr1 ++ tr2), st2, p2.
    split; [apply ksched_to_know with (ks1 := ks2); eapply ksched_trans; [exact Hk1|exact Hk2]|split; assumption].
  Qed.

End PhasedProof.

Theorem pc_program_sound : forall rp P,
  pc_ring_wf rp ->
  pc_program_ok rp P ->
  bridge_safe (pc_st0 rp) (pc_progs rp P) /\
  thread_phased (pc_st0 rp) (pc_progs rp P).
Proof.
  intros rp P Hwf Hpok; split.
  - apply pc_program_safe; assumption.
  - apply pc_program_phased; assumption.
Qed.
