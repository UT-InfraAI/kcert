(** * Consumer safety transitions and [pc_program_safe] (KCert #1706 Wave 3)

    Completes the [bridge_safe] proof for parameterized multi-role S3 producer/consumer rings
    by proving [main_inv_step_cons] (covering all consumer PCs including Option A generic
    reads + [fence.proxy.async], [wgmma] fence/issue/commit/wait, [mbarrier] wait/arrive,
    consumer-private 4-warp vote, and consumer-private folded TMA bulk-store epilogues)
    and combining with [PhasedSafe] + [PhasedSafeSteps] into [pc_program_safe]. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge.
From Kcert.Analyses.staged Require Import PhasedRingDef PhasedSafe PhasedSafeSteps.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Arguments Nat.mul _ _ : simpl never.

Section SafeCons.
  Variable rp : pc_ring_params.
  Variable P : pc_program.
  Hypothesis Hwf : pc_ring_wf rp.
  Hypothesis Hpok : pc_program_ok rp P.

  Let HR := pcr_HR rp Hwf.
  Let Hcons := pcr_Hcons rp Hwf.

  (** ** Shared helper 0: mode-specific stage invariant preservation *)

  Lemma stage_mode_ext : forall st1 st2 ppc mbf s,
    s < pcr_R rp ->
    prod_pc_wf rp P ppc ->
    p_full_of rp P ppc s <= p_raw_pass_of rp P ppc s ->
    (pcr_conv_mode rp = true -> es_mbars st2 (m_raw rp s) = es_mbars st1 (m_raw rp s)) ->
    (forall x, In x (pcr_stage_slots rp s) ->
      sl_writer (es_slots st2 x) = sl_writer (es_slots st1 x) /\
      sl_proxy (es_slots st2 x) = sl_proxy (es_slots st1 x) /\
      (owner_eq_wgmma rp st1 x (sl_owner (es_slots st1 x)) ->
       owner_eq_wgmma rp st2 x (sl_owner (es_slots st2 x)))) ->
    (forall x, In x (pcr_stage_slots rp s) -> mb_phase mbf < p_exp_of rp P ppc s -> es_slots st2 x = es_slots st1 x) ->
    (forall r q0, r <= env_role rp -> rs_vc (es_roles st1 r) q0 <= rs_vc (es_roles st2 r) q0) ->
    (if pcr_conv_mode rp then
       mb_phase mbf = p_full_of rp P ppc s /\
       mb_arrived mbf = 0 /\ mb_pending_tx mbf = 0 /\ mb_issued_tmas mbf = 0 /\ mb_completed_tmas mbf = 0 /\ mb_phase_slots mbf = [] /\
       exists mbr,
         es_mbars st1 (m_raw rp s) = Some mbr /\
         mb_init_arrivals mbr = 1 /\ mb_init_role mbr = pcr_init_role rp /\ mb_fenced_init mbr = true /\
         (forall r, r < n_roles rp -> mb_init_vc mbr (pcr_init_role rp) <= rs_vc (es_roles st1 r) (pcr_init_role rp)) /\
         p_raw_pass_of rp P ppc s <= mb_phase mbr /\ mb_phase mbr <= p_exp_of rp P ppc s /\
         (forall ph, ph < mb_phase mbr -> exists cvc, mb_completed_vcs mbr ph = Some cvc) /\
         (forall ph cvc, mb_completed_vcs mbr ph = Some cvc -> cvc (env_role rp) <= rs_vc (es_roles st1 (env_role rp)) (env_role rp)) /\
         (forall ph cvc, ph < p_raw_pass_of rp P ppc s -> mb_completed_vcs mbr ph = Some cvc ->
           forall q, cvc q <= rs_vc (es_roles st1 (prod_role rp)) q) /\
         (match ppc with PTma g _ _ _ _ => g mod pcr_R rp = s -> mb_phase mbr < p_exp_of rp P ppc s | _ => True end) /\
         (mb_phase mbr = p_exp_of rp P ppc s ->
           mb_arrived mbr = 0 /\ mb_pending_tx mbr = 0 /\ mb_issued_tmas mbr = 0 /\ mb_completed_tmas mbr = 0 /\ mb_phase_slots mbr = [] /\
           (mb_phase mbf = mb_phase mbr -> stage_closed_slots rp st1 mbf s) /\
           (mb_phase mbf < mb_phase mbr -> conv_slot_inv rp st1 ppc mbf mbr s)) /\
         (mb_phase mbr < p_exp_of rp P ppc s ->
           stage_tma_open_inv rp st1 ppc mbf mbr s /\
           (forall x, In x (pcr_stage_slots rp s) -> ~ In x (pcr_raw_slots rp s) ->
             sl_owner (es_slots st1 x) = OwnerNone /\
             (mb_phase mbf = 0 -> sl_writer (es_slots st1 x) = None /\ sl_proxy (es_slots st1 x) = VisNone) /\
             (forall ph0, mb_phase mbf = S ph0 ->
               sl_proxy (es_slots st1 x) = VisBoth /\
               exists we cvc, sl_writer (es_slots st1 x) = Some (prod_role rp, we) /\
                 mb_completed_vcs mbf ph0 = Some cvc /\ we <= cvc (prod_role rp))))
     else
       (match ppc with PTma g _ _ _ _ => g mod pcr_R rp = s -> mb_phase mbf < p_exp_of rp P ppc s | _ => True end) /\
       (mb_phase mbf = p_exp_of rp P ppc s ->
          mb_arrived mbf = 0 /\ mb_pending_tx mbf = 0 /\ mb_issued_tmas mbf = 0 /\ mb_completed_tmas mbf = 0 /\
          stage_closed_slots rp st1 mbf s) /\
       (mb_phase mbf < p_exp_of rp P ppc s ->
          stage_tma_open_inv rp st1 ppc mbf mbf s)) ->
    (if pcr_conv_mode rp then
       mb_phase mbf = p_full_of rp P ppc s /\
       mb_arrived mbf = 0 /\ mb_pending_tx mbf = 0 /\ mb_issued_tmas mbf = 0 /\ mb_completed_tmas mbf = 0 /\ mb_phase_slots mbf = [] /\
       exists mbr,
         es_mbars st2 (m_raw rp s) = Some mbr /\
         mb_init_arrivals mbr = 1 /\ mb_init_role mbr = pcr_init_role rp /\ mb_fenced_init mbr = true /\
         (forall r, r < n_roles rp -> mb_init_vc mbr (pcr_init_role rp) <= rs_vc (es_roles st2 r) (pcr_init_role rp)) /\
         p_raw_pass_of rp P ppc s <= mb_phase mbr /\ mb_phase mbr <= p_exp_of rp P ppc s /\
         (forall ph, ph < mb_phase mbr -> exists cvc, mb_completed_vcs mbr ph = Some cvc) /\
         (forall ph cvc, mb_completed_vcs mbr ph = Some cvc -> cvc (env_role rp) <= rs_vc (es_roles st2 (env_role rp)) (env_role rp)) /\
         (forall ph cvc, ph < p_raw_pass_of rp P ppc s -> mb_completed_vcs mbr ph = Some cvc ->
           forall q, cvc q <= rs_vc (es_roles st2 (prod_role rp)) q) /\
         (match ppc with PTma g _ _ _ _ => g mod pcr_R rp = s -> mb_phase mbr < p_exp_of rp P ppc s | _ => True end) /\
         (mb_phase mbr = p_exp_of rp P ppc s ->
           mb_arrived mbr = 0 /\ mb_pending_tx mbr = 0 /\ mb_issued_tmas mbr = 0 /\ mb_completed_tmas mbr = 0 /\ mb_phase_slots mbr = [] /\
           (mb_phase mbf = mb_phase mbr -> stage_closed_slots rp st2 mbf s) /\
           (mb_phase mbf < mb_phase mbr -> conv_slot_inv rp st2 ppc mbf mbr s)) /\
         (mb_phase mbr < p_exp_of rp P ppc s ->
           stage_tma_open_inv rp st2 ppc mbf mbr s /\
           (forall x, In x (pcr_stage_slots rp s) -> ~ In x (pcr_raw_slots rp s) ->
             sl_owner (es_slots st2 x) = OwnerNone /\
             (mb_phase mbf = 0 -> sl_writer (es_slots st2 x) = None /\ sl_proxy (es_slots st2 x) = VisNone) /\
             (forall ph0, mb_phase mbf = S ph0 ->
               sl_proxy (es_slots st2 x) = VisBoth /\
               exists we cvc, sl_writer (es_slots st2 x) = Some (prod_role rp, we) /\
                 mb_completed_vcs mbf ph0 = Some cvc /\ we <= cvc (prod_role rp))))
     else
       (match ppc with PTma g _ _ _ _ => g mod pcr_R rp = s -> mb_phase mbf < p_exp_of rp P ppc s | _ => True end) /\
       (mb_phase mbf = p_exp_of rp P ppc s ->
          mb_arrived mbf = 0 /\ mb_pending_tx mbf = 0 /\ mb_issued_tmas mbf = 0 /\ mb_completed_tmas mbf = 0 /\
          stage_closed_slots rp st2 mbf s) /\
       (mb_phase mbf < p_exp_of rp P ppc s ->
          stage_tma_open_inv rp st2 ppc mbf mbf s)).
  Proof.
    intros st1 st2 ppc mbf s Hs Hpwf Hfr_le Emr Hsl_m Hsl_lt Hvc Hmode.
    assert (Hclosed : stage_closed_slots rp st1 mbf s -> stage_closed_slots rp st2 mbf s).
    { intros Hcl x Hx; destruct (Hcl x Hx) as (Ho & Hz & Hs1); destruct (Hsl_m x Hx) as (Ew & Ep & Eo).
      rewrite Ew, Ep; split; [exact (Eo Ho)|split; [exact Hz|exact Hs1]]. }
    assert (Hopen : forall mbt, mb_phase mbf < p_exp_of rp P ppc s ->
      stage_tma_open_inv rp st1 ppc mbf mbt s -> stage_tma_open_inv rp st2 ppc mbf mbt s).
    { intros mbt Hlt Ho.
      eapply stage_tma_open_frame with (st1 := st1) (ppc1 := ppc);
        try exact Hwf; try exact Hs; try exact Hpwf; try exact Ho; try (intros H; exact H);
        try (intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
      intros x Hx; exact (Hsl_lt x Hx Hlt). }
    destruct (pcr_conv_mode rp) eqn:Ecm.
    - destruct Hmode as (Efp & F1 & F2 & F3 & F4 & F5 & mbr & Emr1 & R1 & R2 & R3 & Rvis & Rle1 & Rle2 & Rcv & Renv & Rvc & Rpt & Req & Rlt).
      split; [exact Efp|split; [exact F1|split; [exact F2|split; [exact F3|split; [exact F4|split; [exact F5|]]]]]].
      exists mbr; split; [rewrite (Emr eq_refl); exact Emr1|].
      split; [exact R1|split; [exact R2|split; [exact R3|]]].
      split; [intros r Hr; eapply Nat.le_trans; [exact (Rvis r Hr)|apply Hvc; unfold env_role; lia]|].
      split; [exact Rle1|split; [exact Rle2|split; [exact Rcv|]]].
      split; [intros ph cvc Hcv; eapply Nat.le_trans; [exact (Renv ph cvc Hcv)|apply Hvc; lia]|].
      split; [intros ph cvc Hlt Hcv q0; eapply Nat.le_trans; [exact (Rvc ph cvc Hlt Hcv q0)|apply Hvc; unfold prod_role, env_role, n_roles; lia]|].
      split; [exact Rpt|split].
      + intros Heq; destruct (Req Heq) as (A1 & A2 & A3 & A4 & A5 & Acl & Acv).
        split; [exact A1|split; [exact A2|split; [exact A3|split; [exact A4|split; [exact A5|]]]]].
        split; [intros Hfe; exact (Hclosed (Acl Hfe))|intros Hfl].
        pose proof (Acv Hfl) as Hcv; destruct ppc as [| | |g cpc| | |]; try exact Hcv.
        destruct Hcv as [Eg Hcv]; split; [exact Eg|].
        assert (Hmf_lt : mb_phase mbf < p_exp_of rp P (PConv g cpc) s) by lia.
        destruct cpc as [|vis dr dw wr rsc steps| |]; intros x Hx; rewrite (Hsl_lt x Hx Hmf_lt).
        * exact (Hcv x Hx).
        * destruct (Hcv x Hx) as (C1 & C2 & C3 & C4 & C5).
          split; [exact C1|split; [|split; [exact C3|split]]].
          -- destruct (sl_writer (es_slots st1 x)) as [[wq we]|]; [|exact C2].
             destruct C2 as [(W1 & W2 & W3 & W4 & W5)|(W1 & W2 & W3)];
               [left; repeat split; try assumption; eapply Nat.le_trans; [exact W5|apply Hvc; unfold prod_role, env_role, n_roles; lia]
               |right; repeat split; try assumption; eapply Nat.le_trans; [exact W2|apply Hvc; unfold prod_role, env_role, n_roles; lia]].
          -- intros Hin; destruct (C4 Hin) as (P1 & R1' & we & W1 & Hwe); repeat split; try assumption;
               exists we; split; [exact W1|eapply Nat.le_trans; [exact Hwe|apply Hvc; unfold prod_role, env_role, n_roles; lia]].
          -- intros rr re Hin; destruct (C5 rr re Hin) as [[H1 H2]|[H1 H2]];
               [left; split; [exact H1|eapply Nat.le_trans; [exact H2|apply Hvc; unfold prod_role, env_role, n_roles; lia]]
               |right; split; [exact H1|eapply Nat.le_trans; [exact H2|apply Hvc; unfold prod_role, env_role, n_roles; lia]]].
        * destruct (Hcv x Hx) as (C1 & C2 & C3 & we & W1 & Hwe); repeat split; try assumption;
            exists we; split; [exact W1|eapply Nat.le_trans; [exact Hwe|apply Hvc; unfold prod_role, env_role, n_roles; lia]].
        * destruct (Hcv x Hx) as (C1 & C2 & C3 & we & W1 & Hwe); repeat split; try assumption;
            exists we; split; [exact W1|eapply Nat.le_trans; [exact Hwe|apply Hvc; unfold prod_role, env_role, n_roles; lia]].
      + intros Hlt; destruct (Rlt Hlt) as [Ho Hnr].
        assert (Hmf_lt : mb_phase mbf < p_exp_of rp P ppc s) by lia.
        split; [exact (Hopen mbr Hmf_lt Ho)|intros x Hx Hxnr; rewrite (Hsl_lt x Hx Hmf_lt); exact (Hnr x Hx Hxnr)].
    - destruct Hmode as (Hptlt & Hfeq & Hflt).
      split; [exact Hptlt|split].
      + intros Heq; destruct (Hfeq Heq) as (A1 & A2 & A3 & A4 & Acl).
        split; [exact A1|split; [exact A2|split; [exact A3|split; [exact A4|exact (Hclosed Acl)]]]].
      + intros Hlt; exact (Hopen mbf Hlt (Hflt Hlt)).
  Qed.

  (** ** Shared helper 0b: consumer [ActFenceProxyAsync c false] slot preservation *)

  Lemma cons_fence_proxy_slots_eq : forall st ppc cpcs c,
    c < pcr_n_cons rp ->
    es_n_slots st = pcr_n_slots rp ->
    stage_no_generic rp st ppc ->
    (forall s, s < pcr_R rp -> stage_inv rp P st ppc cpcs s) ->
    (forall c0, c0 < pcr_n_cons rp -> cons_priv_ok rp P st c0 (cpcs c0)) ->
    let st1 := fold_left (fun acc s =>
      let sl := es_slots acc s in
      match sl_proxy sl, sl_writer sl with
      | VisGeneric, Some (wr, we) =>
          if Nat.eqb wr c && vc_happens_after (rs_vc (es_roles st c)) wr we then
            upd_slot acc s (mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl))
          else acc
      | _, _ => acc
      end) (seq 0 (es_n_slots st)) st in
    (forall s x, s < pcr_R rp -> In x (pcr_stage_slots rp s) -> es_slots st1 x = es_slots st x) /\
    (forall c0 vs, c0 < pcr_n_cons rp -> pcr_vote_slot rp c0 = Some vs -> es_slots st1 vs = es_slots st vs) /\
    (forall c0 x, c0 < pcr_n_cons rp -> c0 <> c -> In x (pcr_bulk_slots rp c0) -> es_slots st1 x = es_slots st x) /\
    (forall x, In x (pcr_bulk_slots rp c) ->
      (sl_proxy (es_slots st x) <> VisGeneric -> es_slots st1 x = es_slots st x) /\
      (bulk_slot_written st c x VisGeneric OwnerNone -> bulk_slot_written st1 c x VisBoth OwnerNone) /\
      (bulk_slot_scratch_rd st c x -> bulk_slot_idle st1 c x)).
  Proof.
    intros st ppc cpcs c Hc Hns Hng Hst Hpr st1.
    assert (Hnd_seq : NoDup (seq 0 (es_n_slots st))) by apply seq_NoDup.
    assert (Hslot : forall x, es_slots st1 x =
      if nat_in_list x (seq 0 (es_n_slots st)) then
        let sl := es_slots st x in
        match sl_proxy sl, sl_writer sl with
        | VisGeneric, Some (wr, we) =>
            if Nat.eqb wr c && vc_happens_after (rs_vc (es_roles st c)) wr we then
              mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl)
            else sl
        | _, _ => sl
        end
      else es_slots st x) by (intro x; apply fold_fence_proxy_slot_gen; exact Hnd_seq).
    assert (Hno_chg : forall x, (sl_proxy (es_slots st x) <> VisGeneric \/ forall we, sl_writer (es_slots st x) <> Some (c, we)) -> es_slots st1 x = es_slots st x).
    { intros x Hcond; rewrite Hslot; destruct (nat_in_list x (seq 0 (es_n_slots st))); [cbv zeta|reflexivity].
      destruct (sl_proxy (es_slots st x)) eqn:Ep; try reflexivity.
      destruct (sl_writer (es_slots st x)) as [[wr we]|] eqn:Ew; try reflexivity.
      destruct Hcond as [Hnp|Hnw]; [exfalso; exact (Hnp eq_refl)|].
      destruct (Nat.eqb_spec wr c) as [->|]; [exfalso; exact (Hnw we eq_refl)|reflexivity]. }
    split; [|split; [|split]].
    - intros s x Hs Hx; apply Hno_chg.
      destruct (sl_proxy (es_slots st x)) eqn:Ep; try (left; discriminate).
      right; intros we Ew.
      destruct (Hng s x Hs Hx Ep) as [Hcm Hpc].
      destruct (Hst s Hs) as (mbf & mbe & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hch & _ & _ & _ & _ & _ & _ & _ & _ & Hmode & _).
      rewrite Hcm in Hmode; destruct Hmode as (Efp & _ & _ & _ & _ & _ & mbr & _ & _ & _ & _ & _ & Rle1 & Rle2 & _ & _ & _ & _ & Req & _).
      destruct ppc as [| | |g cpc| | |]; cbn in Hpc; try contradiction.
      destruct cpc as [|vis dr dw wr rsc steps| |]; cbn in Hpc; try contradiction.
      + assert (Hmb_eq : mb_phase mbr = p_exp_of rp P (PConv g (PCConv vis dr dw wr rsc steps)) s).
        { unfold p_raw_pass_of, p_exp_of in Rle1, Rle2 |- *; rewrite Hcm in Rle1; cbn in Rle1, Rle2 |- *; lia. }
        assert (Hmf_lt : mb_phase mbf < mb_phase mbr).
        { rewrite Efp, Hmb_eq; unfold p_full_of, p_exp_of; rewrite Hcm; cbn; rewrite rev_of_succ by assumption; rewrite (proj2 (Nat.eqb_eq s (g mod pcr_R rp)) (eq_sym Hpc)); lia. }
        destruct (Req Hmb_eq) as (_ & _ & _ & _ & _ & _ & Hcv); destruct (Hcv Hmf_lt) as [_ Hx_inv].
        destruct (Hx_inv x Hx) as (_ & Hw_inv & _); rewrite Ew in Hw_inv.
        destruct Hw_inv as [(Heq & _)|(Heq & _)]; unfold env_role, prod_role, n_roles in Heq; lia.
      + assert (Hmb_eq : mb_phase mbr = p_exp_of rp P (PConv g PCFence) s).
        { unfold p_raw_pass_of, p_exp_of in Rle1, Rle2 |- *; rewrite Hcm in Rle1; cbn in Rle1, Rle2 |- *; lia. }
        assert (Hmf_lt : mb_phase mbf < mb_phase mbr).
        { rewrite Efp, Hmb_eq; unfold p_full_of, p_exp_of; rewrite Hcm; cbn; rewrite rev_of_succ by assumption; rewrite (proj2 (Nat.eqb_eq s (g mod pcr_R rp)) (eq_sym Hpc)); lia. }
        destruct (Req Hmb_eq) as (_ & _ & _ & _ & _ & _ & Hcv); destruct (Hcv Hmf_lt) as [_ Hx_inv].
        destruct (Hx_inv x Hx) as (_ & _ & _ & we0 & Hw0 & _); rewrite Ew in Hw0; injection Hw0 as Heq _; unfold prod_role in Heq; lia.
    - intros c0 vs Hc0 Ev; apply Hno_chg; left.
      destruct (Hpr c0 Hc0) as (Hv & _).
      unfold cons_vote_ok in Hv; rewrite Ev in Hv.
      destruct (cpcs c0) as [| | | | | | | | | |g epc erest| |];
        try (destruct Hv as (_ & _ & Hpx & _); rewrite Hpx; discriminate).
      destruct epc as [|vs0 gen stg| | | | | | |];
        try (destruct Hv as (_ & _ & Hpx & _); rewrite Hpx; discriminate).
      destruct stg as [|[|[|[|stg']]]];
        try (destruct Hv as (_ & _ & Hpx & _); rewrite Hpx; discriminate);
        destruct Hv as (_ & _ & _ & Hpx & _); rewrite Hpx; discriminate.
    - intros c0 x Hc0 Hne Hx; apply Hno_chg.
      destruct (Hpr c0 Hc0) as (_ & Hb & _).
      unfold cons_bulk_ok in Hb.
      destruct (cpcs c0) as [| | | | | | | | | |g epc erest| |];
        try (destruct Hb as (_ & _ & Hbi); destruct (Hbi x Hx) as (_ & Hnp & _); left; exact Hnp).
      destruct epc as [| |ds rsc cs rw psc|sls stg psc|s rsc rds msc psc|s rds msc psc|s csc rrds msc psc|s rsc psc|s psc].
      + destruct Hb as (_ & _ & Hbi); destruct (Hbi x Hx) as (_ & Hnp & _); left; exact Hnp.
      + destruct Hb as (_ & _ & Hbi); destruct (Hbi x Hx) as (_ & Hnp & _); left; exact Hnp.
      + destruct Hb as (_ & _ & Hbi); specialize (Hbi x Hx); destruct (nat_in_list x ds);
          [destruct Hbi as (_ & _ & [we [Ew _]] & _); right; intros we0 E0; rewrite Ew in E0; injection E0 as E1 _; congruence
          |destruct Hbi as (_ & Hnp & _); left; exact Hnp].
      + destruct stg as [|[|[|[|[|stg']]]]];
          try (destruct Hb as (_ & _ & Hbi); destruct (Hbi x Hx) as (_ & Hnp & _); left; exact Hnp);
          destruct Hb as (_ & _ & Hbi); specialize (Hbi x Hx); destruct (nat_in_list x sls);
          try (destruct Hbi as (_ & _ & [we [Ew _]] & _); right; intros we0 E0; rewrite Ew in E0; injection E0 as E1 _; congruence);
          destruct Hbi as (_ & Hnp & _); left; exact Hnp.
      + destruct Hb as (_ & _ & Hbi); destruct (Hbi x Hx) as (_ & Hnp & _); left; exact Hnp.
      + destruct Hb as (_ & _ & Hbi); specialize (Hbi x Hx); destruct (x =? s);
          [destruct Hbi as (_ & _ & [we [Ew _]] & _); right; intros we0 E0; rewrite Ew in E0; injection E0 as E1 _; congruence
          |destruct Hbi as (_ & Hnp & _); left; exact Hnp].
      + destruct Hb as (_ & _ & Hbi); specialize (Hbi x Hx); destruct (x =? s);
          [destruct Hbi as (_ & _ & [we [Ew _]] & _); right; intros we0 E0; rewrite Ew in E0; injection E0 as E1 _; congruence
          |destruct Hbi as (_ & Hnp & _); left; exact Hnp].
      + destruct Hb as (_ & _ & Hbi); specialize (Hbi x Hx); destruct (x =? s);
          [destruct Hbi as (_ & _ & [we [Ew _]] & _); right; intros we0 E0; rewrite Ew in E0; injection E0 as E1 _; congruence
          |destruct Hbi as (_ & Hnp & _); left; exact Hnp].
      + destruct Hb as (_ & _ & Hbi); destruct (Hbi x Hx) as (_ & Hnp & _); left; exact Hnp.
    - intros x Hx; split; [intros Hnp; apply Hno_chg; left; exact Hnp|split].
      + intros (Ho & Hp & [we [Ew Hwe]] & Hrd).
        destruct (pcr_Hbulk_ok rp Hwf c Hc) as (_ & Hbd & _); rewrite Forall_forall in Hbd; pose proof (Hbd x Hx) as Hxlt.
        assert (Hxin : nat_in_list x (seq 0 (es_n_slots st)) = true)
          by (apply nat_in_list_true_iff, in_seq; lia).
        unfold bulk_slot_written; rewrite Hslot, Hxin; cbv zeta; rewrite Hp, Ew, Nat.eqb_refl, (proj2 (vc_happens_after_iff _ _ _) Hwe); cbn [andb sl_owner sl_proxy sl_writer sl_readers].
        destruct (fold_fence_proxy_meta_gen c (rs_vc (es_roles st c)) (seq 0 (es_n_slots st)) st) as (_ & _ & _ & Mro & _).
        split; [exact Ho|split; [reflexivity|split; [exists we; split; [reflexivity|fold st1 in Mro; rewrite Mro; exact Hwe]|exact Hrd]]].
      + intros (Ho & Hp & [we [Ew Hwe]] & Hrd).
        destruct (pcr_Hbulk_ok rp Hwf c Hc) as (_ & Hbd & _); rewrite Forall_forall in Hbd; pose proof (Hbd x Hx) as Hxlt.
        assert (Hxin : nat_in_list x (seq 0 (es_n_slots st)) = true)
          by (apply nat_in_list_true_iff, in_seq; lia).
        unfold bulk_slot_idle; rewrite Hslot, Hxin; cbv zeta; rewrite Hp, Ew, Nat.eqb_refl, (proj2 (vc_happens_after_iff _ _ _) Hwe); cbn [andb sl_owner sl_proxy sl_writer sl_readers].
        destruct (fold_fence_proxy_meta_gen c (rs_vc (es_roles st c)) (seq 0 (es_n_slots st)) st) as (_ & _ & _ & Mro & _).
        fold st1 in Mro; rewrite Mro; split; [exact Ho|split; [discriminate|split; [split; [reflexivity|exact Hwe]|exact Hrd]]].
  Qed.

  (** ** Shared helper 1: consumer [ActMbarArrive c (m_empty rp s) 1 false] *)

  Lemma cons_step_mbar_arrive : forall st p ppc cpcs c s cpc' rest,
    c < pcr_n_cons rp -> s < pcr_R rp ->
    es_n_roles st = n_roles rp -> es_n_slots st = pcr_n_slots rp -> es_role_threads st = pc_threads rp ->
    es_bars st 0 = Some (all_roles rp, total_threads rp) ->
    prod_bar_ok rp st ->
    (forall r, n_roles rp <= r -> p r = []) ->
    (rs_wgmma_queue (es_roles st (prod_role rp)) = [] /\
     rs_wgmma_pending_smem (es_roles st (prod_role rp)) = [] /\
     rs_wgmma_pending_regs (es_roles st (prod_role rp)) = [] /\
     rs_bulk_queue (es_roles st (prod_role rp)) = [] /\
     rs_bulk_pending (es_roles st (prod_role rp)) = []) ->
    (forall m, mbar_not_in_prefix rp (pcr_R rp) m -> es_mbars st m = None) ->
    stage_no_generic rp st ppc ->
    (forall r x, In (r, x) (es_unfenced st) ->
      r < pcr_n_cons rp \/
      (pcr_conv_mode rp = true /\ r = prod_role rp /\
       match ppc with
       | PConv g (PCConv _ _ _ _ _ _) | PConv g PCFence => In x (pcr_stage_slots rp (g mod pcr_R rp))
       | _ => False
       end)) ->
    p (prod_role rp) = prod_pc_prog rp P ppc ->
    prod_pc_wf rp P ppc ->
    (forall c0, c0 < pcr_n_cons rp -> p c0 = cons_pc_prog rp P c0 (cpcs c0) /\ cons_pc_wf rp P c0 (cpcs c0) /\
                                      cons_queue_ok rp P st c0 (cpcs c0) /\ cons_unfenced_ok rp st c0 (cpcs c0) /\
                                      cons_priv_ok rp P st c0 (cpcs c0)) ->
    (forall c0, c0 < pcr_n_cons rp -> cons_is_tail_post rp (cpcs c0) = prod_is_tail_post rp ppc) ->
    (forall s0, s0 < pcr_R rp -> stage_inv rp P st ppc cpcs s0) ->
    rest = cons_pc_prog rp P c cpc' ->
    cons_pc_wf rp P c cpc' ->
    cons_queue_ok rp P st c cpc' ->
    cons_unfenced_ok rp st c cpc' ->
    cons_priv_ok rp P st c cpc' ->
    cons_is_tail_post rp cpc' = cons_is_tail_post rp (cpcs c) ->
    c_pass_of rp P (cpcs c) s = S (c_arr_of rp P (cpcs c) s) ->
    c_pass_of rp P cpc' s = c_pass_of rp P (cpcs c) s ->
    c_arr_of rp P cpc' s = S (c_arr_of rp P (cpcs c) s) ->
    (forall s0, s0 < pcr_R rp -> s0 <> s ->
      c_pass_of rp P cpc' s0 = c_pass_of rp P (cpcs c) s0 /\
      c_arr_of rp P cpc' s0 = c_arr_of rp P (cpcs c) s0) ->
    epoch_step_outcome st (ActMbarArrive c (m_empty rp s) 1 false) <> StepErr /\
    (forall st', epoch_step st (ActMbarArrive c (m_empty rp s) 1 false) = Some st' -> main_inv rp P st' (set_prog p c rest)).
  Proof.
    intros st p ppc cpcs c s cpc' rest Hc Hs Hnr Hns Hth Hbr Hpbr Hhi Hpq Hmn Hng Huf Hpp Hpwf Hcs Htp Hst
           Erest Hcwf' Hcq' Hcuf' Hcpr' Htp' Hcp_eq Hcp_s Hca_s Hoth_s.
    assert (Hcr : c < n_roles rp) by (unfold n_roles; lia).
    pose proof (Hst s Hs) as Hsis.
    destruct Hsis as (mbf & mbe & Emf & Eme & If1 & If2 & If3 & Ie1 & Ie2 & Ie3 & Hvis &
                      Hch & Hcvf & Henvf & Hcve & Hea & Hep & Hei & Hec & Hesl & Hmode &
                      Hvc1 & Hvc2 & Hvc3 & Hvc4 & Hrd).
    destruct (Hch c Hc) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
    assert (Hph_eq : c_arr_of rp P (cpcs c) s = mb_phase mbe) by lia.
    assert (Hcnt_lt : count_cons_arr rp P cpcs s (mb_phase mbe) (pcr_n_cons rp) < pcr_n_cons rp)
      by (eapply count_cons_arr_lt_if; [exact Hc|lia]).
    assert (Hth_c : es_role_threads st c = 128)
      by (rewrite Hth; unfold pc_threads; rewrite (proj2 (Nat.ltb_lt c (pcr_n_cons rp)) Hc); reflexivity).
    assert (Hawf : act_wf st (ActMbarArrive c (m_empty rp s) 1 false) = true).
    { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok; rewrite Hnr, Hth, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hcr. }
    assert (Hvis_e : mbar_visible_to (rs_vc (es_roles st c)) c mbe = true)
      by (apply (mbar_vis_of_bounds rp); [exact Ie2|exact Ie3|exact (proj2 (Hvis c Hcr))]).
    assert (Hdelta : es_role_threads st c * 1 = 128) by (rewrite Hth_c; lia).
    assert (Harr_le : (mb_arrived mbe + 128 <=? mb_init_arrivals mbe) = true) by (apply Nat.leb_le; lia).
    split.
    { unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core].
      rewrite Eme, Hdelta, Hvis_e, Harr_le; discriminate. }
    intros st' Hst'. rewrite epoch_step_unfold_wf in Hst' by exact Hawf.
    cbn [epoch_step_core] in Hst'. rewrite Eme, Hdelta, Hvis_e, Harr_le in Hst'; cbn [andb] in Hst'.
    injection Hst' as <-.
    set (cpcs' := fun c0 => if c0 =? c then cpc' else cpcs c0).
    assert (Hcnt_inc : count_cons_arr rp P cpcs' s (mb_phase mbe) (pcr_n_cons rp) =
                       S (count_cons_arr rp P cpcs s (mb_phase mbe) (pcr_n_cons rp))).
    { eapply count_cons_arr_inc with (c0 := c); try exact Hc; unfold cpcs'; rewrite ?Nat.eqb_refl; try lia.
      intros c0 _ Hne; rewrite (proj2 (Nat.eqb_neq c0 c) Hne); reflexivity. }
    unfold mbar_maybe_complete; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas mb_phase_slots].
    destruct (Nat.eq_dec (S (count_cons_arr rp P cpcs s (mb_phase mbe) (pcr_n_cons rp))) (pcr_n_cons rp)) as [Hfull|Hpart].
    - (* Last consumer arrives: phase [mb_phase mbe] of [m_empty rp s] completes! *)
      assert (Hcond : (mb_arrived mbe + 128 =? mb_init_arrivals mbe) && (mb_pending_tx mbe =? 0) && (mb_completed_tmas mbe =? mb_issued_tmas mbe) = true)
        by (rewrite Hea, Ie1, Hep, Hei, Hec, (proj2 (Nat.eqb_eq (128 * count_cons_arr rp P cpcs s (mb_phase mbe) (pcr_n_cons rp) + 128) (128 * pcr_n_cons rp)) ltac:(lia)), !Nat.eqb_refl; reflexivity).
      rewrite Hcond, Hesl; cbv iota; cbn [fold_left].
      assert (Hall_arr : forall c0, c0 < pcr_n_cons rp -> c_arr_of rp P (cpcs' c0) s = S (mb_phase mbe)).
      { intros c0 Hc0.
        pose proof (proj1 (count_cons_arr_full_iff rp P cpcs' s (mb_phase mbe) (pcr_n_cons rp)) ltac:(lia) c0 Hc0) as Hgt.
        unfold cpcs' in *; destruct (Nat.eqb_spec c0 c) as [->|]; [lia|destruct (Hch c0 Hc0) as (? & ? & ? & ? & ? & ? & ? & ?); lia]. }
      set (env_r := role_env st).
      set (env_e := S (rs_vc (es_roles st env_r) env_r)).
      set (cvce_new := vc_set env_r env_e (vc_join (mb_phase_vc mbe) (rs_vc (es_roles st c)))).
      set (mbe' := mk_mbar_record (mb_init_arrivals mbe) (mb_init_role mbe) (mb_init_vc mbe) (mb_fenced_init mbe)
                     (S (mb_phase mbe)) 0 0 0 0 vc_empty []
                     (fun p' => if p' =? mb_phase mbe then Some cvce_new else mb_completed_vcs mbe p')).
      set (st1 := upd_mbar (upd_role st env_r (set_role_vc (es_roles st env_r) (vc_set env_r env_e (rs_vc (es_roles st env_r))))) (m_empty rp s) mbe').
      assert (Henv_eq : env_r = env_role rp) by (unfold env_r, role_env, env_role; exact Hnr).
      assert (Hroles_user : forall r, r < n_roles rp -> es_roles st1 r = es_roles st r).
      { intros r Hr; unfold st1; cbn [es_roles upd_mbar upd_role];
        rewrite (proj2 (Nat.eqb_neq r env_r) ltac:(rewrite Henv_eq; unfold env_role; lia)); reflexivity. }
      assert (Hvc_mono : forall r q0, r <= env_role rp -> rs_vc (es_roles st r) q0 <= rs_vc (es_roles st1 r) q0).
      { intros r q0 Hr; destruct (Nat.eq_dec r env_r) as [->|Hne].
        - unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc];
          unfold vc_set; destruct (Nat.eqb_spec q0 env_r) as [->|]; [unfold env_e; lia|lia].
        - rewrite Hroles_user by (rewrite Henv_eq in Hne; unfold env_role in *; lia); lia. }
      change (main_inv rp P st1 (set_prog p c rest)). unfold main_inv.
      split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
      split; [exact Hpbr|].
      split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r c); [lia|apply Hhi; exact Hr]|].
      split; [rewrite Hroles_user by (unfold prod_role, n_roles; lia); exact Hpq|].
      split; [intros m Hm; unfold st1; cbn [es_mbars upd_mbar upd_role]; destruct (Nat.eqb_spec m (m_empty rp s)) as [->|]; [destruct (Hm s Hs) as (_ & Hne & _); congruence|apply Hmn; exact Hm]|].
      exists ppc, cpcs'.
      split; [exact Hng|split; [exact Huf|]].
      split; [unfold set_prog; destruct (Nat.eqb_spec (prod_role rp) c); [unfold prod_role in *; lia|exact Hpp]|].
      split; [exact Hpwf|].
      split.
      { intros c0 Hc0. assert (Hrc0 : es_roles st1 c0 = es_roles st c0) by (apply Hroles_user; unfold n_roles; lia).
        unfold set_prog, cpcs'; destruct (Nat.eqb_spec c0 c) as [->|Hne].
        - split; [exact Erest|split; [exact Hcwf'|split; [destruct cpc'; cbn [cons_queue_ok] in *; rewrite Hrc0; exact Hcq'|split; [exact Hcuf'|]]]].
          eapply cons_priv_ok_frame with (st1 := st); try exact Hcpr'; try exact Hc; try reflexivity;
            try (intros; reflexivity); try (rewrite Hrc0; reflexivity); try (rewrite Hrc0; lia); left; reflexivity.
        - destruct (Hcs c0 Hc0) as (Hp0 & Hwf0 & Hq0 & Huf0 & Hpr0);
          split; [exact Hp0|split; [exact Hwf0|split; [destruct (cpcs c0); cbn [cons_queue_ok] in *; rewrite Hrc0; exact Hq0|split; [exact Huf0|]]]].
          eapply cons_priv_ok_frame with (st1 := st); try exact Hpr0; try exact Hc0; try reflexivity;
            try (intros; reflexivity); try (rewrite Hrc0; reflexivity); try (rewrite Hrc0; lia); left; reflexivity. }
      split. { intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Htp'|]; apply Htp; exact Hc0. }
      intros s0 Hs0. destruct (Nat.eq_dec s0 s) as [->|Hne_s].
      + exists mbf, mbe'. unfold st1; cbn [es_mbars upd_mbar upd_role].
        rewrite (proj2 (Nat.eqb_neq (m_full s) (m_empty rp s)) ltac:(unfold m_full, m_empty; lia)), Emf, Nat.eqb_refl.
        split; [reflexivity|split; [reflexivity|]].
        unfold mbe'; cbn [mb_init_arrivals mb_init_role mb_fenced_init mb_init_vc mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs].
        split; [exact If1|split; [exact If2|split; [exact If3|]]].
        split; [exact Ie1|split; [exact Ie2|split; [exact Ie3|]]].
        split. { intros r Hr; rewrite Hroles_user by exact Hr; exact (Hvis r Hr). }
        split. { intros c0 Hc0; pose proof (Hall_arr c0 Hc0); unfold cpcs' in *; destruct (Nat.eqb_spec c0 c) as [->|]; [lia|destruct (Hch c0 Hc0) as (? & ? & ? & ? & ? & ? & ? & ?); lia]. }
        split; [exact Hcvf|].
        split. { intros ph cvc Hcv; eapply Nat.le_trans; [exact (Henvf ph cvc Hcv)|apply Hvc_mono; lia]. }
        split. { intros ph Hph; destruct (Nat.eqb_spec ph (mb_phase mbe)) as [->|Hne]; [eexists; reflexivity|apply Hcve; lia]. }
        split. { rewrite count_cons_arr_zero; [lia|intros c0 Hc0; rewrite (Hall_arr c0 Hc0); lia]. }
        split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]].
        split.
        { eapply stage_mode_ext with (st1 := st) (st2 := st1); try exact Hs; try exact Hpwf; try exact C5; try exact Hvc_mono; try exact Hmode.
          - intros _; unfold st1; cbn [es_mbars upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq (m_raw rp s) (m_empty rp s)) ltac:(unfold m_raw, m_empty; lia)); reflexivity.
          - intros x _; split; [reflexivity|split; [reflexivity|intro Ho; eapply owner_eq_wgmma_ext; [intros c0 Hc0; rewrite Hroles_user by (unfold n_roles; lia); reflexivity|exact Ho]]].
          - intros x _ _; reflexivity. }
        split. { intros c0 ph cvc Hc0 Hlt Hcv q0; rewrite Hroles_user by (unfold n_roles; lia).
                 unfold cpcs' in Hlt; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Hcp_s in Hlt; exact (Hvc1 c ph cvc Hc Hlt Hcv q0)|exact (Hvc1 c0 ph cvc Hc0 Hlt Hcv q0)]. }
        split.
        { intros ph cvc Hph Hcv. destruct (Nat.eqb_spec ph (mb_phase mbe)) as [->|Hne].
          - exists cvce_new; split; [reflexivity|].
            intros q0; unfold cvce_new, vc_set; destruct (Nat.eqb_spec q0 env_r) as [->|].
            + pose proof (Henvf (mb_phase mbe) cvc Hcv); rewrite <- Henv_eq in *; unfold env_e; lia.
            + eapply Nat.le_trans; [exact (Hvc1 c (mb_phase mbe) cvc Hc ltac:(lia) Hcv q0)|apply vc_join_ge_r].
          - exact (Hvc2 ph cvc ltac:(lia) Hcv). }
        split. { intros c0 ph cvc Hc0 -> Hca0; pose proof (Hall_arr c0 Hc0); lia. }
        split. { intros ph cvce Hlt Hcv q0; rewrite Hroles_user by (unfold prod_role, n_roles; lia).
                 rewrite (proj2 (Nat.eqb_neq ph (mb_phase mbe)) ltac:(lia)) in Hcv. exact (Hvc4 ph cvce Hlt Hcv q0). }
        intros Hfr x rr re Hx Hin. destruct (Hrd Hfr x rr re Hx Hin) as (Hrr & Hre & Hid).
        split; [exact Hrr|split; [rewrite Hroles_user by (unfold n_roles; lia); exact Hre|]].
        intros _. pose proof (Hall_arr rr Hrr) as Harr_rr.
        split; [lia|split; [intros E; lia|]].
        intros _. replace (S (mb_phase mbe) - 1) with (mb_phase mbe) by lia.
        rewrite Nat.eqb_refl. exists cvce_new; split; [reflexivity|].
        unfold cvce_new, vc_set; rewrite (proj2 (Nat.eqb_neq rr env_r) ltac:(rewrite Henv_eq; unfold env_role, n_roles; lia)).
        destruct (Nat.eq_dec rr c) as [->|Hne].
        * eapply Nat.le_trans; [exact Hre|apply vc_join_ge_r].
        * unfold cpcs' in Harr_rr; rewrite (proj2 (Nat.eqb_neq rr c) Hne) in Harr_rr.
          destruct (Hch rr Hrr) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8).
          destruct (Hid ltac:(lia)) as (_ & Hpv & _).
          eapply Nat.le_trans; [exact (Hpv Harr_rr)|apply vc_join_ge_l].
      + eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
          try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0); try reflexivity;
          try (intros; reflexivity); try (intros H; exact H);
          try (intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
        * unfold st1; cbn [es_mbars upd_mbar upd_role]; destruct (Nat.eqb_spec (m_full s0) (m_empty rp s)); [unfold m_full, m_empty in *; lia|reflexivity].
        * unfold st1; cbn [es_mbars upd_mbar upd_role]; destruct (Nat.eqb_spec (m_empty rp s0) (m_empty rp s)); [unfold m_empty in *; lia|reflexivity].
        * intros _; unfold st1; cbn [es_mbars upd_mbar upd_role]; destruct (Nat.eqb_spec (m_raw rp s0) (m_empty rp s)); [unfold m_raw, m_empty in *; lia|reflexivity].
        * intros c0 x Hc0 _; rewrite Hroles_user by (unfold n_roles; lia); reflexivity.
        * exact Hvc_mono.
        * intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [exact (proj1 (Hoth_s s0 Hs0 Hne_s))|reflexivity].
        * intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [exact (proj2 (Hoth_s s0 Hs0 Hne_s))|reflexivity].
        * destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
    - (* Partial arrival: phase [mb_phase mbe] stays open *)
      assert (Hcond : (mb_arrived mbe + 128 =? mb_init_arrivals mbe) && (mb_pending_tx mbe =? 0) && (mb_completed_tmas mbe =? mb_issued_tmas mbe) = false)
        by (rewrite Hea, Ie1, (proj2 (Nat.eqb_neq (128 * count_cons_arr rp P cpcs s (mb_phase mbe) (pcr_n_cons rp) + 128) (128 * pcr_n_cons rp)) ltac:(lia)); reflexivity).
      rewrite Hcond; cbv iota.
      set (mbe1 := mk_mbar_record (mb_init_arrivals mbe) (mb_init_role mbe) (mb_init_vc mbe) (mb_fenced_init mbe)
                     (mb_phase mbe) (mb_arrived mbe + 128) (mb_pending_tx mbe) (mb_issued_tmas mbe)
                     (mb_completed_tmas mbe) (vc_join (mb_phase_vc mbe) (rs_vc (es_roles st c)))
                     (mb_phase_slots mbe) (mb_completed_vcs mbe)).
      unfold main_inv.
      split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
      split; [exact Hpbr|].
      split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r c); [lia|apply Hhi; exact Hr]|].
      split; [exact Hpq|].
      split; [intros m Hm; cbn [es_mbars upd_mbar]; destruct (Nat.eqb_spec m (m_empty rp s)) as [->|]; [destruct (Hm s Hs) as (_ & Hne & _); congruence|apply Hmn; exact Hm]|].
      exists ppc, cpcs'.
      split; [exact Hng|split; [exact Huf|]].
      split; [unfold set_prog; destruct (Nat.eqb_spec (prod_role rp) c); [unfold prod_role in *; lia|exact Hpp]|].
      split; [exact Hpwf|].
      split.
      { intros c0 Hc0; unfold set_prog, cpcs'; destruct (Nat.eqb_spec c0 c) as [->|Hne];
          [split; [exact Erest|split; [exact Hcwf'|split; [exact Hcq'|split; [exact Hcuf'|exact Hcpr']]]]|exact (Hcs c0 Hc0)]. }
      split.
      { intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|Hne]; [rewrite Htp'|]; apply Htp; exact Hc0. }
      intros s0 Hs0. destruct (Nat.eq_dec s0 s) as [->|Hne_s].
      + exists mbf, mbe1. cbn [es_mbars upd_mbar].
        rewrite (proj2 (Nat.eqb_neq (m_full s) (m_empty rp s)) ltac:(unfold m_full, m_empty; lia)), Emf, Nat.eqb_refl.
        split; [reflexivity|split; [reflexivity|]].
        unfold mbe1; cbn [mb_init_arrivals mb_init_role mb_fenced_init mb_init_vc mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs].
        split; [exact If1|split; [exact If2|split; [exact If3|]]].
        split; [exact Ie1|split; [exact Ie2|split; [exact Ie3|]]].
        split; [exact Hvis|].
        split. { intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [lia|exact (Hch c0 Hc0)]. }
        split; [exact Hcvf|split; [exact Henvf|split; [exact Hcve|]]].
        split; [rewrite Hcnt_inc; lia|split; [exact Hep|split; [exact Hei|split; [exact Hec|split; [exact Hesl|]]]]].
        split.
        { eapply stage_mode_ext with (st1 := st) (st2 := upd_mbar st (m_empty rp s) mbe1); try exact Hs; try exact Hpwf; try exact C5; try exact Hmode; try (intros r q0 _; cbn [es_roles upd_mbar]; lia).
          - intros _; cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq (m_raw rp s) (m_empty rp s)) ltac:(unfold m_raw, m_empty; lia)); reflexivity.
          - intros x _; split; [reflexivity|split; [reflexivity|intro Ho; exact Ho]].
          - intros x _ _; reflexivity. }
        split. { intros c0 ph cvc Hc0 Hlt Hcv q0; unfold cpcs' in Hlt; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Hcp_s in Hlt; exact (Hvc1 c ph cvc Hc Hlt Hcv q0)|exact (Hvc1 c0 ph cvc Hc0 Hlt Hcv q0)]. }
        split; [exact Hvc2|].
        split.
        { intros c0 ph cvc Hc0 -> Hca0 Hcv q0; unfold cpcs' in Hca0; destruct (Nat.eqb_spec c0 c) as [->|Hne].
          - eapply Nat.le_trans; [exact (Hvc1 c (mb_phase mbe) cvc Hc ltac:(lia) Hcv q0)|apply vc_join_ge_r].
          - eapply Nat.le_trans; [exact (Hvc3 c0 (mb_phase mbe) cvc Hc0 eq_refl Hca0 Hcv q0)|apply vc_join_ge_l]. }
        split; [exact Hvc4|].
        intros Hfr x rr re Hx Hin. destruct (Hrd Hfr x rr re Hx Hin) as (Hrr & Hre & Hid).
        split; [exact Hrr|split; [exact Hre|]].
        unfold cpcs'; destruct (Nat.eqb_spec rr c) as [->|Hne].
        * intros _. split; [lia|split; [intros _; eapply Nat.le_trans; [exact Hre|apply vc_join_ge_r]|intros E; lia]].
        * intros Hid0; destruct (Hid Hid0) as (A1 & A2 & A3); split; [exact A1|split; [intros E; eapply Nat.le_trans; [exact (A2 E)|apply vc_join_ge_l]|exact A3]].
      + eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
          try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0); try reflexivity;
          try (intros; reflexivity); try (intros; lia); try (intros H; exact H);
          try (intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
        * cbn [es_mbars upd_mbar]; destruct (Nat.eqb_spec (m_full s0) (m_empty rp s)); [unfold m_full, m_empty in *; lia|reflexivity].
        * cbn [es_mbars upd_mbar]; destruct (Nat.eqb_spec (m_empty rp s0) (m_empty rp s)); [unfold m_empty in *; lia|reflexivity].
        * intros _; cbn [es_mbars upd_mbar]; destruct (Nat.eqb_spec (m_raw rp s0) (m_empty rp s)); [unfold m_raw, m_empty in *; lia|reflexivity].
        * intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [exact (proj1 (Hoth_s s0 Hs0 Hne_s))|reflexivity].
        * intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [exact (proj2 (Hoth_s s0 Hs0 Hne_s))|reflexivity].
        * destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
  Qed.

  (** ** Shared helper 2: consumer [ActWgmmaWait c keep] *)

  Lemma cons_step_wgmma_wait : forall st p ppc cpcs c keep s_ret grp_ret kept_q cpc' rest,
    c < pcr_n_cons rp -> s_ret < pcr_R rp ->
    es_n_roles st = n_roles rp -> es_n_slots st = pcr_n_slots rp -> es_role_threads st = pc_threads rp ->
    es_bars st 0 = Some (all_roles rp, total_threads rp) ->
    prod_bar_ok rp st ->
    (forall r, n_roles rp <= r -> p r = []) ->
    (rs_wgmma_queue (es_roles st (prod_role rp)) = [] /\
     rs_wgmma_pending_smem (es_roles st (prod_role rp)) = [] /\
     rs_wgmma_pending_regs (es_roles st (prod_role rp)) = [] /\
     rs_bulk_queue (es_roles st (prod_role rp)) = [] /\
     rs_bulk_pending (es_roles st (prod_role rp)) = []) ->
    (forall m, mbar_not_in_prefix rp (pcr_R rp) m -> es_mbars st m = None) ->
    stage_no_generic rp st ppc ->
    (forall r x, In (r, x) (es_unfenced st) ->
      r < pcr_n_cons rp \/
      (pcr_conv_mode rp = true /\ r = prod_role rp /\
       match ppc with
       | PConv g (PCConv _ _ _ _ _ _) | PConv g PCFence => In x (pcr_stage_slots rp (g mod pcr_R rp))
       | _ => False
       end)) ->
    p (prod_role rp) = prod_pc_prog rp P ppc ->
    prod_pc_wf rp P ppc ->
    (forall c0, c0 < pcr_n_cons rp -> p c0 = cons_pc_prog rp P c0 (cpcs c0) /\ cons_pc_wf rp P c0 (cpcs c0) /\
                                      cons_queue_ok rp P st c0 (cpcs c0) /\ cons_unfenced_ok rp st c0 (cpcs c0) /\
                                      cons_priv_ok rp P st c0 (cpcs c0)) ->
    (forall c0, c0 < pcr_n_cons rp -> cons_is_tail_post rp (cpcs c0) = prod_is_tail_post rp ppc) ->
    (forall s0, s0 < pcr_R rp -> stage_inv rp P st ppc cpcs s0) ->
    rs_wgmma_queue (es_roles st c) = grp_ret :: kept_q ->
    length kept_q = keep ->
    rs_wgmma_pending_smem (es_roles st c) = [] ->
    rs_wgmma_pending_regs (es_roles st c) = [] ->
    Forall (fun x => In x (pcr_stage_slots rp s_ret)) (wg_smem_slots grp_ret) ->
    c_arr_of rp P (cpcs c) s_ret < c_pass_of rp P (cpcs c) s_ret ->
    rest = cons_pc_prog rp P c cpc' ->
    cons_pc_wf rp P c cpc' ->
    cons_is_tail_post rp cpc' = cons_is_tail_post rp (cpcs c) ->
    (forall s0, c_pass_of rp P cpc' s0 = c_pass_of rp P (cpcs c) s0 /\ c_arr_of rp P cpc' s0 = c_arr_of rp P (cpcs c) s0) ->
    (forall st',
      rs_wgmma_queue (es_roles st' c) = kept_q ->
      rs_wgmma_pending_smem (es_roles st' c) = [] ->
      rs_wgmma_pending_regs (es_roles st' c) = [] ->
      es_unfenced st' = es_unfenced st ->
      es_bars st' = es_bars st ->
      es_syncs st' = es_syncs st ->
      rs_bulk_queue (es_roles st' c) = rs_bulk_queue (es_roles st c) ->
      rs_bulk_pending (es_roles st' c) = rs_bulk_pending (es_roles st c) ->
      (forall q0, rs_vc (es_roles st c) q0 <= rs_vc (es_roles st' c) q0) ->
      (forall vs, pcr_vote_slot rp c = Some vs -> es_slots st' vs = es_slots st vs) ->
      (forall x, In x (pcr_bulk_slots rp c) -> es_slots st' x = es_slots st x) ->
      cons_queue_ok rp P st' c cpc' /\ cons_unfenced_ok rp st' c cpc' /\ cons_priv_ok rp P st' c cpc') ->
    epoch_step_outcome st (ActWgmmaWait c keep) <> StepErr /\
    (forall st', epoch_step st (ActWgmmaWait c keep) = Some st' -> main_inv rp P st' (set_prog p c rest)).
  Proof.
    intros st p ppc cpcs c keep s_ret grp_ret kept_q cpc' rest Hc Hsret Hnr Hns Hth Hbr Hpbr Hhi Hpq Hmn Hng Huf Hpp Hpwf Hcs Htp Hst
           Hq_eq Hkl Hps_nil Hpr_nil Hret_sub Hact Erest Hcwf' Htp' Hcnt Hquf.
    assert (Hcr : c < n_roles rp) by (unfold n_roles; lia).
    assert (Hawf : act_wf st (ActWgmmaWait c keep) = true).
    { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok; rewrite Hnr, Hth, layout_ok_pc by exact Hwf;
      rewrite (proj2 (Nat.ltb_lt c (n_roles rp)) Hcr), (role_wg_ok_cons rp st c Hnr Hth Hc); reflexivity. }
    split; [unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; discriminate|].
    intros st' Hst'. rewrite epoch_step_unfold_wf in Hst' by exact Hawf.
    cbn [epoch_step_core] in Hst'. rewrite Hq_eq in Hst'.
    replace (length (grp_ret :: kept_q) - keep) with 1 in Hst' by (cbn [length]; lia).
    cbn [firstn skipn map concat] in Hst'; rewrite app_nil_r in Hst'.
    injection Hst' as <-.
    set (rs := es_roles st c). set (vc' := vc_inc c (rs_vc rs)).
    set (rs' := mk_role_state vc' (rs_cp_queue rs) (rs_cp_pending rs) kept_q (rs_wgmma_pending_smem rs)
                  (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs) (rs_bulk_queue rs) (rs_bulk_pending rs)).
    set (st1 := upd_role st c rs').
    set (ss := wg_smem_slots grp_ret).
    set (st2 := fold_left (fun acc s => let sl := es_slots acc s in
                  upd_slot acc s (mk_slot_record (sl_writer sl) (epoch_pair_add c (vc' c) (sl_readers sl))
                                    (sl_proxy sl) (release_wgmma_owner c (sl_owner sl)))) ss st1).
    assert (Hfm : es_mbars st2 = es_mbars st /\ es_n_roles st2 = n_roles rp /\ es_n_slots st2 = pcr_n_slots rp /\
                  es_role_threads st2 = pc_threads rp /\ es_roles st2 = es_roles st1 /\ es_bars st2 = es_bars st /\
                  es_syncs st2 = es_syncs st /\ es_unfenced st2 = es_unfenced st).
    { assert (Hf : forall l0 acc,
        let a' := fold_left (fun a s => let sl := es_slots a s in upd_slot a s (mk_slot_record (sl_writer sl) (epoch_pair_add c (vc' c) (sl_readers sl)) (sl_proxy sl) (release_wgmma_owner c (sl_owner sl)))) l0 acc in
        es_mbars a' = es_mbars acc /\ es_n_roles a' = es_n_roles acc /\ es_n_slots a' = es_n_slots acc /\
        es_role_threads a' = es_role_threads acc /\ es_roles a' = es_roles acc /\ es_bars a' = es_bars acc /\
        es_syncs a' = es_syncs acc /\ es_unfenced a' = es_unfenced acc).
      { induction l0 as [|z l0 IH]; intros acc; [repeat split|cbn [fold_left]; exact (IH _)]. }
      destruct (Hf ss st1) as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8); unfold st2, st1 in *; cbn in *; repeat split; congruence. }
    destruct Hfm as (Fm1 & Fm2 & Fm3 & Fm4 & Fm5 & Fm6 & Fm7 & Fm8).
    assert (Hdec : (forall x, owner_eq_wgmma rp st x (sl_owner (es_slots st x)) -> owner_eq_wgmma rp st2 x (sl_owner (es_slots st2 x))) /\
                   (forall x, sl_writer (es_slots st2 x) = sl_writer (es_slots st x) /\
                              sl_proxy (es_slots st2 x) = sl_proxy (es_slots st x) /\
                              (forall rr re, In (rr, re) (sl_readers (es_slots st2 x)) ->
                                (In x ss /\ rr = c /\ re = vc' c) \/ In (rr, re) (sl_readers (es_slots st x))))).
    { apply (fold_wgmma_dec rp ss c vc' st st1 Hc).
      - intros x _; unfold wgq_of; rewrite Hq_eq, Hps_nil; cbn [map concat]; rewrite app_nil_r, occ_app; unfold ss; lia.
      - intros q Hq; unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq q c) Hq); reflexivity.
      - intros x; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; unfold wgq_of, rs', rs; cbn [rs_wgmma_queue rs_wgmma_pending_smem].
        rewrite Hq_eq, Hps_nil; cbn [map concat]; rewrite !app_nil_r, occ_app; unfold ss; reflexivity.
      - reflexivity. }
    destruct Hdec as (Hdec_own & Hdec_meta).
    assert (Hsl_other : forall x, ~ In x ss -> es_slots st2 x = es_slots st x).
    { intros x Hni; change (es_slots st x) with (es_slots st1 x); unfold st2; apply fold_left_slots_other with (P := fun y => ~ In y ss); [|exact Hni].
      intros acc y Hy Hny; cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq x y) ltac:(intro E; subst; contradiction)); reflexivity. }
    assert (Hroles_oth : forall q, q <> c -> es_roles st2 q = es_roles st q).
    { intros q Hq; rewrite Fm5; unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq q c) Hq); reflexivity. }
    assert (Hvc_mono : forall r q0, rs_vc (es_roles st r) q0 <= rs_vc (es_roles st2 r) q0).
    { intros r q0; rewrite Fm5; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec r c) as [->|]; [apply vc_inc_ge|lia]. }
    assert (Hpriv_v : forall c0, c0 < pcr_n_cons rp -> forall vs, pcr_vote_slot rp c0 = Some vs -> es_slots st2 vs = es_slots st vs).
    { intros c0 Hc0 vs Ev; apply Hsl_other; intro Hin; rewrite Forall_forall in Hret_sub;
      destruct (pcr_Hvote_ok rp Hwf c0 vs Hc0 Ev) as (_ & Hns0 & _); exact (Hns0 s_ret Hsret (Hret_sub vs Hin)). }
    assert (Hpriv_b : forall c0, c0 < pcr_n_cons rp -> forall x, In x (pcr_bulk_slots rp c0) -> es_slots st2 x = es_slots st x).
    { intros c0 Hc0 x Hx; apply Hsl_other; intro Hin; rewrite Forall_forall in Hret_sub;
      destruct (pcr_Hbulk_ok rp Hwf c0 Hc0) as (_ & _ & Hbd); exact (proj1 (Hbd x Hx) s_ret Hsret (Hret_sub x Hin)). }
    set (cpcs' := fun c0 => if c0 =? c then cpc' else cpcs c0).
    change (main_inv rp P st2 (set_prog p c rest)). unfold main_inv.
    split; [exact Fm2|split; [exact Fm3|split; [exact Fm4|split; [rewrite Fm6; exact Hbr|]]]].
    split; [intro Ec; rewrite Fm6; exact (Hpbr Ec)|].
    split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r c); [lia|apply Hhi; exact Hr]|].
    split; [rewrite Hroles_oth by (unfold prod_role; lia); exact Hpq|].
    split; [intros m Hm; rewrite Fm1; apply Hmn; exact Hm|].
    exists ppc, cpcs'.
    split; [intros s0 x Hs0 Hx Hpx; destruct (Hdec_meta x) as (_ & Ep & _); rewrite Ep in Hpx; exact (Hng s0 x Hs0 Hx Hpx)|].
    split; [intros r x Hin; rewrite Fm8 in Hin; exact (Huf r x Hin)|].
    split; [unfold set_prog; destruct (Nat.eqb_spec (prod_role rp) c); [unfold prod_role in *; lia|exact Hpp]|].
    split; [exact Hpwf|].
    split.
    { intros c0 Hc0; unfold set_prog, cpcs'; destruct (Nat.eqb_spec c0 c) as [->|Hne].
      - destruct (Hquf st2 ltac:(rewrite Fm5; unfold st1; cbn; rewrite Nat.eqb_refl; reflexivity)
                           ltac:(rewrite Fm5; unfold st1; cbn; rewrite Nat.eqb_refl; exact Hps_nil)
                           ltac:(rewrite Fm5; unfold st1; cbn; rewrite Nat.eqb_refl; exact Hpr_nil)
                           Fm8 Fm6 Fm7
                           ltac:(rewrite Fm5; unfold st1; cbn; rewrite Nat.eqb_refl; reflexivity)
                           ltac:(rewrite Fm5; unfold st1; cbn; rewrite Nat.eqb_refl; reflexivity)
                           (Hvc_mono c) (Hpriv_v c Hc) (Hpriv_b c Hc)) as (Hq' & Huf' & Hpr').
        split; [exact Erest|split; [exact Hcwf'|split; [exact Hq'|split; [exact Huf'|exact Hpr']]]].
      - destruct (Hcs c0 Hc0) as (Hp0 & Hwf0 & Hq0 & Huf0 & Hpr0).
        split; [exact Hp0|split; [exact Hwf0|]].
        split; [destruct (cpcs c0); cbn [cons_queue_ok] in *; rewrite (Hroles_oth c0 Hne); exact Hq0|].
        split; [intros x Hin; rewrite Fm8 in Hin; exact (Huf0 x Hin)|].
        eapply cons_priv_ok_frame with (st1 := st); try exact Hpr0; try exact Hc0;
          try (exact (Hpriv_v c0 Hc0)); try (exact (Hpriv_b c0 Hc0)); try (rewrite Fm6; reflexivity);
          try (rewrite (Hroles_oth c0 Hne); reflexivity); try (rewrite (Hroles_oth c0 Hne); lia); left; exact Fm7. }
    split; [intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Htp'|]; apply Htp; exact Hc0|].
    intros s0 Hs0. destruct (Nat.eq_dec s0 s_ret) as [->|Hne_s].
    - pose proof (Hst s_ret Hsret) as Hsis.
      destruct Hsis as (mbf & mbe & Emf & Eme & If1 & If2 & If3 & Ie1 & Ie2 & Ie3 & Hvis &
                        Hch & Hcvf & Henvf & Hcve & Hea & Hep & Hei & Hec & Hesl & Hmode &
                        Hvc1 & Hvc2 & Hvc3 & Hvc4 & Hrd).
      destruct (Hch c Hc) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
      assert (Hfeq_ph : mb_phase mbf = p_exp_of rp P ppc s_ret) by lia.
      exists mbf, mbe.
      split; [rewrite Fm1; exact Emf|split; [rewrite Fm1; exact Eme|]].
      split; [exact If1|split; [exact If2|split; [exact If3|]]].
      split; [exact Ie1|split; [exact Ie2|split; [exact Ie3|]]].
      split. { intros r Hr; destruct (Hvis r Hr); pose proof (Hvc_mono r (pcr_init_role rp)); lia. }
      split. { intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [destruct (Hcnt s_ret) as [-> ->]; exact (Hch c Hc)|exact (Hch c0 Hc0)]. }
      split; [exact Hcvf|split; [intros ph cvc Hcv; eapply Nat.le_trans; [exact (Henvf ph cvc Hcv)|apply Hvc_mono]|split; [exact Hcve|]]].
      split. { rewrite Hea; f_equal; apply count_cons_arr_ext; intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [symmetry; exact (proj2 (Hcnt s_ret))|reflexivity]. }
      split; [exact Hep|split; [exact Hei|split; [exact Hec|split; [exact Hesl|]]]].
      split.
      { eapply stage_mode_ext with (st1 := st) (st2 := st2); try exact Hsret; try exact Hpwf; try exact C5; try exact Hmode;
          try (intros r q0 _; apply Hvc_mono); try (intros _; rewrite Fm1; reflexivity).
        - intros x _; destruct (Hdec_meta x) as (Ew & Ep & _); split; [exact Ew|split; [exact Ep|apply Hdec_own]].
        - intros x _ Hlt; lia. }
      split. { intros c0 ph cvc Hc0 Hlt Hcv q0; unfold cpcs' in Hlt; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite (proj1 (Hcnt s_ret)) in Hlt; eapply Nat.le_trans; [exact (Hvc1 c ph cvc Hc Hlt Hcv q0)|apply Hvc_mono]|eapply Nat.le_trans; [exact (Hvc1 c0 ph cvc Hc0 Hlt Hcv q0)|apply Hvc_mono]]. }
      split; [exact Hvc2|].
      split. { intros c0 ph cvc Hc0 He Hca0 Hcv q0; unfold cpcs' in Hca0; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite (proj2 (Hcnt s_ret)) in Hca0; exact (Hvc3 c ph cvc Hc He Hca0 Hcv q0)|exact (Hvc3 c0 ph cvc Hc0 He Hca0 Hcv q0)]. }
      split. { intros ph cvce Hlt Hcv q0; eapply Nat.le_trans; [exact (Hvc4 ph cvce Hlt Hcv q0)|apply Hvc_mono]. }
      intros Hfr x rr re Hx Hin. destruct (Hdec_meta x) as (_ & _ & Rds).
      destruct (Rds rr re Hin) as [(_ & -> & ->)|Hin0].
      + split; [exact Hc|split; [rewrite Fm5; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc rs']; lia|]].
        unfold cpcs'; rewrite Nat.eqb_refl; destruct (Hcnt s_ret) as [-> ->]; intro; lia.
      + destruct (Hrd Hfr x rr re Hx Hin0) as (Hrr & Hre & Hid).
        split; [exact Hrr|split; [eapply Nat.le_trans; [exact Hre|apply Hvc_mono]|]].
        unfold cpcs'; destruct (Nat.eqb_spec rr c) as [->|]; [destruct (Hcnt s_ret) as [-> ->]|]; exact Hid.
    - eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
        try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0); try (intros; rewrite Fm1; reflexivity); try reflexivity;
        try (intros r q0 _; apply Hvc_mono); try (intros H; exact H);
        try (intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
      + intros x Hx; apply Hsl_other; intro Hxs; rewrite Forall_forall in Hret_sub;
        exact (Hne_s (stage_slot_unique rp Hwf s0 s_ret x Hs0 Hsret Hx (Hret_sub x Hxs))).
      + intros c0 x Hc0 Hx; destruct (Nat.eq_dec c0 c) as [->|Hne]; [|rewrite (Hroles_oth c0 Hne); reflexivity].
        rewrite Fm5; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; unfold wgq_of, rs', rs; cbn [rs_wgmma_queue rs_wgmma_pending_smem].
        rewrite Hq_eq, Hps_nil; cbn [map concat]; rewrite !app_nil_r, occ_app.
        rewrite (occ_zero_notin (wg_smem_slots grp_ret) x); [lia|intro Hxs; rewrite Forall_forall in Hret_sub; exact (Hne_s (stage_slot_unique rp Hwf s0 s_ret x Hs0 Hsret Hx (Hret_sub x Hxs)))].
      + intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [exact (proj1 (Hcnt s0))|reflexivity].
      + intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [exact (proj2 (Hcnt s0))|reflexivity].
      + destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
  Qed.

  (** ** Consumer transitions in [main_inv] *)

  Lemma main_inv_step_cons : forall st p c a rest,
    main_inv rp P st p ->
    c < pcr_n_cons rp ->
    p c = a :: rest ->
    act_role a = Some c ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> main_inv rp P st' (set_prog p c rest)).
  Proof.
    intros st p c a rest Hinv Hc Hpr Har.
    destruct Hinv as (Hnr & Hns & Hth & Hbr & Hpbr & Hhi & Hpq & Hmn & ppc & cpcs & Hng & Huf & Hpp & Hpwf & Hcs & Htp & Hst).
    assert (Hcr : c < n_roles rp) by (unfold n_roles; lia).
    destruct (Hcs c Hc) as (Hpc & Hcwf & Hcq & Hcuf & Hcpr).
    rewrite Hpc in Hpr.
    destruct (cpcs c) as [g rem|g rem|g|g|g rem|g rem|g|g|g|g|g epc erest|rem|rem] eqn:Ecpc;
      cbn [cons_pc_prog cons_pc_wf cons_queue_ok cons_unfenced_ok] in Hpr, Hcwf, Hcq, Hcuf.
    - (* CPre *)
      destruct rem as [|a1 rem]; cbn [app] in Hpr.
      + (* ActMbarTryWait c (m_full s) (odd q) false *)
        destruct Hcwf as [Hg _]. injection Hpr as Ea Erest; subst a rest.
        set (s := g mod pcr_R rp). set (q := g / pcr_R rp).
        assert (Hs : s < pcr_R rp) by (apply Nat.mod_upper_bound; lia).
        pose proof (Hst s Hs) as Hsis.
        destruct Hsis as (mbf & mbe & Emf & Eme & If1 & If2 & If3 & Ie1 & Ie2 & Ie3 & Hvis &
                          Hch & Hcvf & Henvf & Hcve & Hea & Hep & Hei & Hec & Hesl & Hmode &
                          Hvc1 & Hvc2 & Hvc3 & Hvc4 & Hrd).
        assert (Hawf : act_wf st (ActMbarTryWait c (m_full s) (Nat.odd q) false) = true).
        { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok; rewrite Hnr, Hth, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hcr. }
        assert (Hvis_f : mbar_visible_to (rs_vc (es_roles st c)) c mbf = true)
          by (apply (mbar_vis_of_bounds rp); [exact If2|exact If3|exact (proj1 (Hvis c Hcr))]).
        assert (Hcp_q : c_pass_of rp P (cpcs c) s = q) by (rewrite Ecpc; cbn; unfold s, q; apply rev_of_at; exact HR).
        destruct (Hch c Hc) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        assert (Hph_cases : mb_phase mbf = q \/ mb_phase mbf = S q).
        { assert (Hca_eq_q : c_arr_of rp P (cpcs c) s = q).
          { rewrite Ecpc; cbn [c_arr_of]. destruct (has_prev_of (pcp_drain P) g) eqn:Ehp; [|unfold s, q; apply rev_of_at; exact HR].
            assert (Hgpos : 0 < g) by (unfold has_prev_of in Ehp; apply andb_prop in Ehp as [E1 _]; apply negb_true_iff, Nat.eqb_neq in E1; lia).
            pose proof (prev_stage_neq (pcr_R rp) g HR Hgpos) as Hneq.
            pose proof (rev_of_succ (pcr_R rp) (g - 1) s HR Hs) as Hsuc.
            replace (S (g - 1)) with g in Hsuc by lia.
            rewrite (proj2 (Nat.eqb_neq s ((g - 1) mod pcr_R rp)) ltac:(unfold s; congruence)) in Hsuc.
            rewrite <- Hsuc; unfold s, q; apply rev_of_at; exact HR. }
          lia. }
        split.
        * unfold epoch_step_outcome; rewrite Hawf; cbn [negb].
          rewrite Emf, Hvis_f.
          destruct (Bool.eqb (Nat.odd (mb_phase mbf)) (Nat.odd q)) eqn:Epar; [discriminate|].
          destruct (mb_phase mbf) as [|prev] eqn:Eph; [discriminate|].
          destruct (Hcvf prev ltac:(lia)) as (cvcf & ->); discriminate.
        * intros st' Hst'. rewrite epoch_step_unfold_wf in Hst' by exact Hawf.
          cbn [epoch_step_core] in Hst'. rewrite Emf, Hvis_f in Hst'.
          destruct (Bool.eqb (Nat.odd (mb_phase mbf)) (Nat.odd q)) eqn:Epar; [discriminate|].
          assert (Hph_eq : mb_phase mbf = S q).
          { destruct Hph_cases as [Heq|Heq]; [rewrite Heq, Bool.eqb_reflx in Epar; discriminate|exact Heq]. }
          rewrite Hph_eq in Hst'. destruct (mb_completed_vcs mbf q) as [cvcf|] eqn:Ecvf; [|discriminate].
          injection Hst' as <-.
          destruct Hpok as (_ & _ & _ & Hco & _). destruct (Hco c g Hc Hg) as (_ & Hrd_sc & _).
          set (cpcs' := fun c0 => if c0 =? c then CRd g (pcc_rd (pcp_cons P c g)) else cpcs c0).
          set (st1 := upd_role st c (set_role_vc (es_roles st c) (vc_join (rs_vc (es_roles st c)) cvcf))).
          assert (Hvc_mono : forall r q0, rs_vc (es_roles st r) q0 <= rs_vc (es_roles st1 r) q0).
          { intros r q0; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec r c) as [->|]; [apply vc_join_ge_l|lia]. }
          unfold main_inv.
          split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
          split; [exact Hpbr|].
          split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r c); [lia|apply Hhi; exact Hr]|].
          split; [unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpq|].
          split; [exact Hmn|].
          exists ppc, cpcs'.
          split; [exact Hng|split; [exact Huf|]].
          split; [unfold set_prog; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpp|].
          split; [exact Hpwf|].
          split.
          { intros c0 Hc0; unfold set_prog, cpcs'; destruct (Nat.eqb_spec c0 c) as [->|Hne].
            - split; [reflexivity|split; [split; assumption|]].
              split; [cbn [cons_queue_ok]; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; exact Hcq|].
              split; [intros x Hin; exfalso; exact (Hcuf x Hin)|].
              eapply cons_priv_ok_frame with (st1 := st) (cpc := CRd g (pcc_rd (pcp_cons P c g))); try exact Hc; try reflexivity; try (intros; reflexivity);
                try (unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity);
                try (exact (Hvc_mono c c)); [exact Hcpr|left; reflexivity].
            - destruct (Hcs c0 Hc0) as (Hp0 & Hwf0 & Hq0 & Huf0 & Hpr0).
              split; [exact Hp0|split; [exact Hwf0|]].
              assert (Hrc0 : es_roles st1 c0 = es_roles st c0) by (unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq c0 c) Hne); reflexivity).
              split; [destruct (cpcs c0); cbn [cons_queue_ok] in *; rewrite Hrc0; exact Hq0|split; [exact Huf0|]].
              eapply cons_priv_ok_frame with (st1 := st); try exact Hpr0; try exact Hc0; try reflexivity; try (intros; reflexivity);
                try (rewrite Hrc0; reflexivity); try (rewrite Hrc0; lia); left; reflexivity. }
          split; [intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [cbn; pose proof (Htp c Hc); rewrite Ecpc in H; exact H|apply Htp; exact Hc0]|].
          intros s0 Hs0. destruct (Nat.eq_dec s0 s) as [->|Hne_s].
          -- exists mbf, mbe.
             split; [exact Emf|split; [exact Eme|]].
             split; [exact If1|split; [exact If2|split; [exact If3|]]].
             split; [exact Ie1|split; [exact Ie2|split; [exact Ie3|]]].
             split. { intros r Hr; destruct (Hvis r Hr); pose proof (Hvc_mono r (pcr_init_role rp)); lia. }
             assert (Hcp' : c_pass_of rp P (cpcs' c) s = S q).
             { unfold cpcs'; rewrite Nat.eqb_refl; cbn [c_pass_of]; rewrite rev_of_succ by assumption; unfold s, q; rewrite Nat.eqb_refl, rev_of_at by exact HR; reflexivity. }
             assert (Hca' : c_arr_of rp P (cpcs' c) s = c_arr_of rp P (cpcs c) s)
               by (unfold cpcs'; rewrite Nat.eqb_refl, Ecpc; reflexivity).
             split. { intros c0 Hc0; destruct (Nat.eq_dec c0 c) as [->|Hne]; [rewrite Hcp', Hca'; lia|unfold cpcs'; rewrite (proj2 (Nat.eqb_neq c0 c) Hne); exact (Hch c0 Hc0)]. }
             split; [exact Hcvf|split; [intros ph cvc Hcv; eapply Nat.le_trans; [exact (Henvf ph cvc Hcv)|apply Hvc_mono]|split; [exact Hcve|]]].
             split. { rewrite Hea; f_equal; apply count_cons_arr_ext; intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity]. }
             split; [exact Hep|split; [exact Hei|split; [exact Hec|split; [exact Hesl|]]]].
             split.
             { eapply stage_mode_ext with (st1 := st) (st2 := st1); try exact Hs; try exact Hpwf; try exact C5; try exact Hmode;
                 try (intros r q0 _; apply Hvc_mono); try (intros _; reflexivity).
               - intros x _; split; [reflexivity|split; [reflexivity|intro Ho; eapply owner_eq_wgmma_ext; [intros c0 _; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec c0 c) as [->|]; reflexivity|exact Ho]]].
               - intros x _ _; reflexivity. }
             split.
             { intros c0 ph cvc Hc0 Hlt Hcv q0. destruct (Nat.eq_dec c0 c) as [->|Hne].
               - rewrite Hcp' in Hlt; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc].
                 destruct (Nat.eq_dec ph q) as [->|Hnep].
                 + rewrite Ecvf in Hcv; injection Hcv as <-; apply vc_join_ge_r.
                 + eapply Nat.le_trans; [exact (Hvc1 c ph cvc Hc ltac:(lia) Hcv q0)|apply vc_join_ge_l].
               - unfold cpcs' in Hlt; rewrite (proj2 (Nat.eqb_neq c0 c) Hne) in Hlt.
                 unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq c0 c) Hne); exact (Hvc1 c0 ph cvc Hc0 Hlt Hcv q0). }
             split; [exact Hvc2|].
             split. { intros c0 ph cvc Hc0 He Hca0 Hcv q0; unfold cpcs' in Hca0; destruct (Nat.eqb_spec c0 c) as [->|]; [change (c_arr_of rp P (CRd g (pcc_rd (pcp_cons P c g))) s) with (c_arr_of rp P (CPre g []) s) in Hca0; rewrite <- Ecpc in Hca0; exact (Hvc3 c ph cvc Hc He Hca0 Hcv q0)|exact (Hvc3 c0 ph cvc Hc0 He Hca0 Hcv q0)]. }
             split. { intros ph cvce Hlt Hcv q0; unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact (Hvc4 ph cvce Hlt Hcv q0). }
             intros Hfr x rr re Hx Hin. destruct (Hrd Hfr x rr re Hx Hin) as (Hrr & Hre & Hid).
             split; [exact Hrr|split; [eapply Nat.le_trans; [exact Hre|apply Hvc_mono]|]].
             destruct (Nat.eq_dec rr c) as [->|Hne]; [rewrite Hcp', Hca'; lia|unfold cpcs'; rewrite (proj2 (Nat.eqb_neq rr c) Hne); exact Hid].
          -- eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
               try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0); try reflexivity;
               try (intros; reflexivity); try (intros r q0 _; apply Hvc_mono);
               try (intros H; exact H); try (intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
             ++ intros c0 x _ _; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec c0 c) as [->|]; reflexivity.
             ++ intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [|reflexivity].
                rewrite Ecpc; cbn [c_pass_of]; rewrite rev_of_succ by assumption;
                destruct (Nat.eqb_spec s0 (g mod pcr_R rp)); [unfold s in *; lia|reflexivity].
             ++ intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
             ++ destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
      + (* Scalar step in CPre *)
        destruct Hcwf as [Hg Hsc]; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha Hrem].
        injection Hpr as Ea Erest; subst a1 rest.
        assert (Has : is_sc_r c a = true) by (destruct (has_prev_of (pcp_drain P) g); [apply (is_scx_imp_sc rp); exact Ha|exact Ha]).
        eapply main_inv_step_sc_cons with (c := c) (cpc' := CPre g rem); try eassumption; try reflexivity;
          try (split; assumption); try (rewrite Ecpc; reflexivity); try (intros s; rewrite Ecpc; split; reflexivity).
        * intros rg Hrg; destruct (has_prev_of (pcp_drain P) g) eqn:Ehp.
          -- eapply (cons_reg_not_in_flight rp P) with (cpc := cpcs c); [exact (proj1 (proj2 (proj2 (Hcs c Hc))))|].
             destruct Hrg as [->| ->]; cbn [is_scx_r] in Ha; apply andb_prop in Ha as [_ Hnr0];
             apply negb_true_iff in Hnr0; intro Hin; apply (proj2 (nat_in_list_true_iff rg (pcr_AR rp))) in Hin; congruence.
          -- destruct Hcq as (H1 & H2 & H3); apply reg_in_flight_nil; assumption.
        * intros st' Esl Ebr Esy Euf Evc Eq1 Eq2 Eq3 Ebq Ebp _;
          split; [cbn [cons_queue_ok]; rewrite Eq1, Eq2, Eq3; exact Hcq|split; [intros x Hin; rewrite Euf in Hin; exact (Hcuf x Hin)|]].
          eapply cons_priv_ok_frame with (st1 := st) (cpc := CPre g rem); try exact Hc; try (intros; rewrite Esl; reflexivity);
            try (rewrite Ebr; reflexivity); try exact Ebq; try exact Ebp; try (rewrite Evc; lia); [exact Hcpr|left; exact Esy].
    - (* CRd *)
      destruct rem as [|a1 rem]; cbn [app] in Hpr.
      + (* Empty rem: ActWgmmaFence c *)
        destruct Hcwf as [Hg _].
        injection Hpr as Ea Erest; subst a rest.
        assert (Hawf : act_wf st (ActWgmmaFence c) = true).
        { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok; rewrite Hnr, Hth, layout_ok_pc by exact Hwf;
          rewrite (proj2 (Nat.ltb_lt c (n_roles rp)) Hcr), (role_wg_ok_cons rp st c Hnr Hth Hc); reflexivity. }
        split; [unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; discriminate|].
        intros st' Hst'; rewrite epoch_step_unfold_wf in Hst' by exact Hawf; cbn [epoch_step_core] in Hst'; injection Hst' as <-.
        destruct Hpok as (_ & _ & _ & Hco & _); destruct (Hco c g Hc Hg) as (_ & _ & Hiss_sc & _).
        set (cpcs' := fun c0 => if c0 =? c then CIss g (pcc_iss (pcp_cons P c g)) else cpcs c0).
        unfold main_inv.
        split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
        split; [exact Hpbr|].
        split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r c); [lia|apply Hhi; exact Hr]|].
        split; [cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpq|].
        split; [exact Hmn|].
        exists ppc, cpcs'.
        split; [exact Hng|split; [exact Huf|]].
        split; [unfold set_prog; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpp|].
        split; [exact Hpwf|].
        split.
        { intros c0 Hc0; unfold set_prog, cpcs'; destruct (Nat.eqb_spec c0 c) as [->|Hne].
          - split; [reflexivity|split; [split; assumption|]].
            destruct Hcq as (Q1 & Q2 & Q3).
            split; [cbn [cons_queue_ok es_roles upd_role]; rewrite Nat.eqb_refl; cbn; rewrite Q1, Q2; split; [constructor|split; [constructor|split; [constructor|exact Q3]]]|].
            split; [exact Hcuf|].
            eapply cons_priv_ok_frame with (st1 := st) (cpc := CIss g (pcc_iss (pcp_cons P c g))); try exact Hc; try reflexivity;
              try (intros; reflexivity); try (cbn; rewrite Nat.eqb_refl; reflexivity); try (cbn; rewrite Nat.eqb_refl; lia);
              [exact Hcpr|left; reflexivity].
          - destruct (Hcs c0 Hc0) as (Hp0 & Hwf0 & Hq0 & Huf0 & Hpr0).
            split; [exact Hp0|split; [exact Hwf0|]].
            assert (Hrc0 : forall rs0, es_roles (upd_role st c rs0) c0 = es_roles st c0) by (intros; cbn; rewrite (proj2 (Nat.eqb_neq c0 c) Hne); reflexivity).
            split; [destruct (cpcs c0); cbn [cons_queue_ok] in *; rewrite Hrc0; exact Hq0|split; [exact Huf0|]].
            eapply cons_priv_ok_frame with (st1 := st); try exact Hpr0; try exact Hc0; try reflexivity;
              try (intros; reflexivity); try (rewrite Hrc0; reflexivity); try (rewrite Hrc0; lia); left; reflexivity. }
        split; [intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [cbn; pose proof (Htp c Hc); rewrite Ecpc in H; exact H|apply Htp; exact Hc0]|].
        intros s0 Hs0; eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
          try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0); try reflexivity; try (intros; reflexivity);
          try (intros H; exact H); try (intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
        * intros c0 x _ _; cbn [es_roles upd_role]; destruct (Nat.eqb_spec c0 c) as [->|]; reflexivity.
        * intros r q0 _; cbn [es_roles upd_role]; destruct (Nat.eqb_spec r c) as [->|]; cbn [rs_vc]; lia.
        * intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
        * intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
        * destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
      + (* Non-empty rem in CRd: either scalar (is_scx_r) or ActGenericRead (if read_mode = true) *)
        destruct Hcwf as [Hg Hsc]; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha Hrem].
        injection Hpr as Ea Erest; subst a1 rest.
        destruct (is_scx_r (pcr_AR rp) c a) eqn:Escx.
        * eapply main_inv_step_sc_cons with (c := c) (cpc' := CRd g rem); try eassumption; try reflexivity;
            try (apply (is_scx_imp_sc rp); exact Escx); try (split; assumption); try (rewrite Ecpc; reflexivity);
            try (intros s; rewrite Ecpc; split; reflexivity).
          -- intros rg Hrg; eapply (cons_reg_not_in_flight rp P) with (cpc := cpcs c); [exact (proj1 (proj2 (proj2 (Hcs c Hc))))|].
             destruct Hrg as [->| ->]; cbn [is_scx_r] in Escx; apply andb_prop in Escx as [_ Hnr0];
             apply negb_true_iff in Hnr0; intro Hin; apply (proj2 (nat_in_list_true_iff rg (pcr_AR rp))) in Hin; congruence.
          -- intros st' Esl Ebr Esy Euf Evc Eq1 Eq2 Eq3 Ebq Ebp _;
             split; [cbn [cons_queue_ok]; rewrite Eq1, Eq2, Eq3; exact Hcq|split; [intros x Hin; rewrite Euf in Hin; exact (Hcuf x Hin)|]].
             eapply cons_priv_ok_frame with (st1 := st) (cpc := CRd g rem); try exact Hc; try (intros; rewrite Esl; reflexivity);
               try (rewrite Ebr; reflexivity); try exact Ebq; try exact Ebp; try (rewrite Evc; lia); [exact Hcpr|left; exact Esy].
        * destruct (pcr_read_mode rp) eqn:Erm; [|congruence].
          unfold is_rd_r in Ha; rewrite Escx in Ha; cbn [orb] in Ha.
          destruct a; try discriminate; rename s into slot; apply andb_prop in Ha as [Hcq0 Hxin]; apply Nat.eqb_eq in Hcq0; subst r.
          apply nat_in_list_true_iff in Hxin.
          set (s := g mod pcr_R rp). assert (Hs : s < pcr_R rp) by (apply Nat.mod_upper_bound; lia).
          destruct (pcr_Hslots_ok rp Hwf s Hs) as (_ & _ & Hsl_lt).
          assert (Hslt : slot < pcr_n_slots rp) by (rewrite Forall_forall in Hsl_lt; exact (Hsl_lt slot Hxin)).
          assert (Hawf : act_wf st (ActGenericRead c slot) = true).
          { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, slot_ok; rewrite Hnr, Hns, Hth, layout_ok_pc by exact Hwf;
            rewrite (proj2 (Nat.ltb_lt c (n_roles rp)) Hcr), (proj2 (Nat.ltb_lt slot (pcr_n_slots rp)) Hslt); reflexivity. }
          pose proof (Hst s Hs) as Hsis.
          destruct Hsis as (mbf & mbe & Emf & Eme & If1 & If2 & If3 & Ie1 & Ie2 & Ie3 & Hvis &
                            Hch & Hcvf & Henvf & Hcve & Hea & Hep & Hei & Hec & Hesl & Hmode &
                            Hvc1 & Hvc2 & Hvc3 & Hvc4 & Hrd).
          destruct (Hch c Hc) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
          assert (Hact_s : c_arr_of rp P (cpcs c) s < c_pass_of rp P (cpcs c) s).
          { rewrite Ecpc; cbn [c_arr_of c_pass_of]; rewrite rev_of_succ by assumption; unfold s; rewrite Nat.eqb_refl.
            destruct (has_prev_of (pcp_drain P) g); [pose proof (rev_of_mono (pcr_R rp) (g - 1) g (g mod pcr_R rp) HR Hs ltac:(lia)); lia|lia]. }
          assert (Hfeq_ph : mb_phase mbf = p_exp_of rp P ppc s) by lia.
          assert (Hcl_s : stage_closed_slots rp st mbf s).
          { destruct (pcr_conv_mode rp) eqn:Ecm;
              [destruct Hmode as (Efp & _ & _ & _ & _ & _ & mbr & _ & _ & _ & _ & _ & Rle1 & Rle2 & _ & _ & _ & _ & Req & _);
               destruct (Req ltac:(lia)) as (_ & _ & _ & _ & _ & Acl & _); exact (Acl ltac:(lia))
              |destruct Hmode as (_ & Hfeq & _); destruct (Hfeq Hfeq_ph) as (_ & _ & _ & _ & Acl); exact Acl]. }
          destruct (Hcl_s slot Hxin) as (Ho_sl & _ & Hws_sl).
          assert (Hph_pos : 0 < mb_phase mbf) by lia.
          destruct (mb_phase mbf) as [|ph0] eqn:Eph; [lia|].
          destruct (Hws_sl ph0 eq_refl) as (Hpx_sl & we & cvcf & Ewr & Ecvf & Hwe).
          assert (Hrd_ok : proxy_generic_ok (sl_proxy (es_slots st slot)) &&
                           slot_owner_allows_generic_read (sl_owner (es_slots st slot)) &&
                           slot_has_visible_writer (rs_vc (es_roles st c)) (es_slots st slot) = true).
          { rewrite Hpx_sl, (owner_wgmma_allows_read rp st slot _ Ho_sl); cbn [proxy_generic_ok andb].
            unfold slot_has_visible_writer; rewrite Ewr; apply vc_happens_after_iff.
            eapply Nat.le_trans; [exact Hwe|exact (Hvc1 c ph0 cvcf Hc ltac:(lia) Ecvf (full_writer rp))]. }
          split; [unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; rewrite Hrd_ok; discriminate|].
          intros st' Hst'; rewrite epoch_step_unfold_wf in Hst' by exact Hawf; cbn [epoch_step_core] in Hst'; rewrite Hrd_ok in Hst'; injection Hst' as <-.
          set (vc' := vc_inc c (rs_vc (es_roles st c))).
          set (sl' := mk_slot_record (sl_writer (es_slots st slot)) (epoch_pair_add c (vc' c) (sl_readers (es_slots st slot)))
                        (sl_proxy (es_slots st slot)) (sl_owner (es_slots st slot))).
          set (st1 := upd_slot (upd_role (set_unfenced st (unfenced_add c slot (es_unfenced st))) c (set_role_vc (es_roles st c) vc')) slot sl').
          assert (Hvc_mono : forall r q0, rs_vc (es_roles st r) q0 <= rs_vc (es_roles st1 r) q0).
          { intros r q0; unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; destruct (Nat.eqb_spec r c) as [->|]; [apply vc_inc_ge|lia]. }
          assert (Hpriv_v : forall c0, c0 < pcr_n_cons rp -> forall vs, pcr_vote_slot rp c0 = Some vs -> es_slots st1 vs = es_slots st vs).
          { intros c0 Hc0 vs Ev; unfold st1; cbn [es_slots upd_slot upd_role set_unfenced];
            destruct (Nat.eqb_spec vs slot) as [->|]; [exfalso; destruct (pcr_Hvote_ok rp Hwf c0 slot Hc0 Ev) as (_ & Hns0 & _); exact (Hns0 s Hs Hxin)|reflexivity]. }
          assert (Hpriv_b : forall c0, c0 < pcr_n_cons rp -> forall x, In x (pcr_bulk_slots rp c0) -> es_slots st1 x = es_slots st x).
          { intros c0 Hc0 x Hx; unfold st1; cbn [es_slots upd_slot upd_role set_unfenced];
            destruct (Nat.eqb_spec x slot) as [->|]; [exfalso; destruct (pcr_Hbulk_ok rp Hwf c0 Hc0) as (_ & _ & Hbd); exact (proj1 (Hbd slot Hx) s Hs Hxin)|reflexivity]. }
          set (cpcs' := fun c0 => if c0 =? c then CRd g rem else cpcs c0).
          match goal with |- main_inv rp P ?S ?P0 => change (main_inv rp P st1 P0) end. unfold main_inv.
          split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
          split; [exact Hpbr|].
          split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r c); [lia|apply Hhi; exact Hr]|].
          split; [unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpq|].
          split; [exact Hmn|].
          exists ppc, cpcs'.
          split; [intros s0 x Hs0 Hx Hpx; unfold st1 in Hpx; cbn [es_slots upd_slot upd_role set_unfenced] in Hpx; destruct (Nat.eqb_spec x slot) as [->|]; [cbn in Hpx; exact (Hng s0 slot Hs0 Hx Hpx)|exact (Hng s0 x Hs0 Hx Hpx)]|].
          split; [intros r x Hin; unfold st1 in Hin; cbn [es_unfenced upd_slot upd_role set_unfenced] in Hin; apply unfenced_add_in in Hin as [[-> ->]|Hin]; [left; exact Hc|exact (Huf r x Hin)]|].
          split; [unfold set_prog; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpp|].
          split; [exact Hpwf|].
          split.
          { intros c0 Hc0; unfold set_prog, cpcs'; destruct (Nat.eqb_spec c0 c) as [->|Hne].
            - split; [cbn [cons_pc_prog]; rewrite Erm; reflexivity|split; [split; [exact Hg|rewrite Erm; exact Hrem]|]].
              split; [cbn [cons_queue_ok]; unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; exact Hcq|].
              split; [intros x Hin; unfold st1 in Hin; cbn [es_unfenced upd_slot upd_role set_unfenced] in Hin;
                      apply unfenced_add_in in Hin as [[_ ->]|Hin]; [split; assumption|exact (Hcuf x Hin)]|].
              eapply cons_priv_ok_frame with (st1 := st) (cpc := CRd g rem); try exact Hc;
                try (exact (Hpriv_v c Hc)); try (exact (Hpriv_b c Hc)); try reflexivity;
                try (unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; reflexivity);
                try (exact (Hvc_mono c c)); [exact Hcpr|left; reflexivity].
            - destruct (Hcs c0 Hc0) as (Hp0 & Hwf0 & Hq0 & Huf0 & Hpr0).
              split; [exact Hp0|split; [exact Hwf0|]].
              assert (Hrc0 : es_roles st1 c0 = es_roles st c0) by (unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite (proj2 (Nat.eqb_neq c0 c) Hne); reflexivity).
              split; [destruct (cpcs c0); cbn [cons_queue_ok] in *; rewrite Hrc0; exact Hq0|].
              split; [intros x Hin; unfold st1 in Hin; cbn [es_unfenced upd_slot upd_role set_unfenced] in Hin;
                      apply unfenced_add_in in Hin as [[E _]|Hin]; [congruence|exact (Huf0 x Hin)]|].
              eapply cons_priv_ok_frame with (st1 := st); try exact Hpr0; try exact Hc0;
                try (exact (Hpriv_v c0 Hc0)); try (exact (Hpriv_b c0 Hc0)); try reflexivity;
                try (rewrite Hrc0; reflexivity); try (rewrite Hrc0; lia); left; reflexivity. }
          split; [intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [cbn; pose proof (Htp c Hc); rewrite Ecpc in H; exact H|apply Htp; exact Hc0]|].
          intros s0 Hs0. destruct (Nat.eq_dec s0 s) as [->|Hne_s].
          -- exists mbf, mbe.
             split; [exact Emf|split; [exact Eme|]].
             split; [exact If1|split; [exact If2|split; [exact If3|]]].
             split; [exact Ie1|split; [exact Ie2|split; [exact Ie3|]]].
             split. { intros r Hr; destruct (Hvis r Hr); pose proof (Hvc_mono r (pcr_init_role rp)); lia. }
             split. { intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [pose proof (Hch c Hc) as Hchc; rewrite Ecpc in Hchc; rewrite Eph; exact Hchc|rewrite Eph; exact (Hch c0 Hc0)]. }
             split; [rewrite Eph; exact Hcvf|split; [intros ph cvc Hcv; eapply Nat.le_trans; [exact (Henvf ph cvc Hcv)|apply Hvc_mono]|split; [exact Hcve|]]].
             split. { rewrite Hea; f_equal; apply count_cons_arr_ext; intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity]. }
             split; [exact Hep|split; [exact Hei|split; [exact Hec|split; [exact Hesl|]]]].
             split.
             { eapply stage_mode_ext with (st1 := st) (st2 := st1); try exact Hs; try exact Hpwf; try exact C5;
                 try (intros _; unfold st1; reflexivity); try (intros r q0 _; apply Hvc_mono); [| |rewrite Eph; exact Hmode].
               - intros x _; unfold st1; cbn [es_slots upd_slot upd_role set_unfenced];
                 destruct (Nat.eqb_spec x slot) as [->|];
                 (cbn; split; [reflexivity|split; [reflexivity|intro Ho; eapply owner_eq_wgmma_ext; [intros c0 _; unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; destruct (Nat.eqb_spec c0 c) as [->|]; reflexivity|exact Ho]]]).
               - intros x _ Hlt; lia. }
             split. { intros c0 ph cvc Hc0 Hlt Hcv q0; unfold cpcs' in Hlt; destruct (Nat.eqb_spec c0 c) as [->|]; [change (c_pass_of rp P (CRd g rem) s) with (c_pass_of rp P (CRd g (ActGenericRead c slot :: rem)) s) in Hlt; rewrite <- Ecpc in Hlt; eapply Nat.le_trans; [exact (Hvc1 c ph cvc Hc Hlt Hcv q0)|apply Hvc_mono]|eapply Nat.le_trans; [exact (Hvc1 c0 ph cvc Hc0 Hlt Hcv q0)|apply Hvc_mono]]. }
             split; [exact Hvc2|].
             split. { intros c0 ph cvc Hc0 He Hca0 Hcv q0; unfold cpcs' in Hca0; destruct (Nat.eqb_spec c0 c) as [->|]; [change (c_arr_of rp P (CRd g rem) s) with (c_arr_of rp P (CRd g (ActGenericRead c slot :: rem)) s) in Hca0; rewrite <- Ecpc in Hca0; exact (Hvc3 c ph cvc Hc He Hca0 Hcv q0)|exact (Hvc3 c0 ph cvc Hc0 He Hca0 Hcv q0)]. }
             split. { intros ph cvce Hlt Hcv q0; eapply Nat.le_trans; [exact (Hvc4 ph cvce Hlt Hcv q0)|apply Hvc_mono]. }
             intros Hfr x rr re Hx Hin. unfold st1 in Hin; cbn [es_slots upd_slot upd_role set_unfenced] in Hin.
             destruct (Nat.eqb_spec x slot) as [->|Hnex].
             ++ cbn [sl_readers sl'] in Hin; apply epoch_pair_add_in in Hin as [[-> ->]|Hin0].
                ** split; [exact Hc|split; [unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; lia|unfold cpcs'; rewrite Nat.eqb_refl; rewrite Ecpc in Hact_s; cbn [c_arr_of c_pass_of] in *; intro; lia]].
                ** destruct (Hrd Hfr slot rr re Hx Hin0) as (Hrr & Hre & Hid).
                   split; [exact Hrr|split; [eapply Nat.le_trans; [exact Hre|apply Hvc_mono]|]].
                   unfold cpcs'; destruct (Nat.eqb_spec rr c) as [->|]; [rewrite Ecpc in Hid|]; exact Hid.
             ++ destruct (Hrd Hfr x rr re Hx Hin) as (Hrr & Hre & Hid).
                split; [exact Hrr|split; [eapply Nat.le_trans; [exact Hre|apply Hvc_mono]|]].
                unfold cpcs'; destruct (Nat.eqb_spec rr c) as [->|]; [rewrite Ecpc in Hid|]; exact Hid.
          -- eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
               try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0); try reflexivity; try (intros; reflexivity);
               try (intros r q0 _; apply Hvc_mono); try (intros H; exact H);
               try (intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
             ++ intros x Hx; unfold st1; cbn [es_slots upd_slot upd_role set_unfenced];
                destruct (Nat.eqb_spec x slot) as [->|]; [exfalso; exact (Hne_s (stage_slot_unique rp Hwf s0 s slot Hs0 Hs Hx Hxin))|reflexivity].
             ++ intros c0 x _ _; unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; destruct (Nat.eqb_spec c0 c) as [->|]; reflexivity.
             ++ intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
             ++ intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
             ++ destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
    - (* CFence *)
      destruct Hcwf as [Hg Hrm]. injection Hpr as Ea Erest; subst a rest.
      assert (Hawf : act_wf st (ActFenceProxyAsync c false) = true).
      { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok; rewrite Hnr, Hth, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hcr. }
      split; [unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; discriminate|].
      intros st' Hst'; rewrite epoch_step_unfold_wf in Hst' by exact Hawf; cbn [epoch_step_core] in Hst'; injection Hst' as <-.
      set (st1 := fold_left (fun acc s =>
        let sl := es_slots acc s in
        match sl_proxy sl, sl_writer sl with
        | VisGeneric, Some (wr, we) =>
            if Nat.eqb wr c && vc_happens_after (rs_vc (es_roles st c)) wr we then
              upd_slot acc s (mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl))
            else acc
        | _, _ => acc
        end) (seq 0 (es_n_slots st)) st).
      destruct (fold_fence_proxy_meta_gen c (rs_vc (es_roles st c)) (seq 0 (es_n_slots st)) st)
        as (Mnr & Mns & Mth & Mro & Mmb & Mmi & Mbr & Msy & Muf).
      fold st1 in Mnr, Mns, Mth, Mro, Mmb, Mmi, Mbr, Msy, Muf.
      destruct (cons_fence_proxy_slots_eq st ppc cpcs c Hc Hns Hng Hst
                  (fun c0 Hc0 => proj2 (proj2 (proj2 (proj2 (Hcs c0 Hc0)))))) as (Fstg & Fv & Fbo & Fbc).
      fold st1 in Fstg, Fv, Fbo, Fbc.
      set (st2 := set_unfenced st1 (unfenced_clear c (es_unfenced st))).
      destruct Hpok as (_ & _ & _ & Hco & _); destruct (Hco c g Hc Hg) as (_ & _ & _ & Hmid_sc & _).
      destruct (cons_mid_pc_props rp P Hwf Hpok c g (pcc_mid (pcp_cons P c g)) Hc Hg Hmid_sc) as (M1 & M2 & M3 & M4 & Mv).
      set (cpc' := cons_mid_pc rp P c g (pcc_mid (pcp_cons P c g))).
      set (cpcs' := fun c0 => if c0 =? c then cpc' else cpcs c0).
      change (main_inv rp P st2 (set_prog p c (pcc_mid (pcp_cons P c g) ++
        (if has_prev_of (pcp_drain P) g then [ActWgmmaWait c 1; ActMbarArrive c (m_empty rp ((g - 1) mod pcr_R rp)) 1 false] else []) ++
        (if pcp_drain P g then [ActWgmmaWait c 0; ActMbarArrive c (m_empty rp (g mod pcr_R rp)) 1 false] ++ pcc_epi_acts c (pcp_cons P c g) else []) ++
        cons_chunks_from rp P c (S g) ++ role_tail_full rp P c))).
      unfold main_inv.
      split; [unfold st2; cbn; rewrite Mnr; exact Hnr|split; [unfold st2; cbn; rewrite Mns; exact Hns|split; [unfold st2; cbn; rewrite Mth; exact Hth|split; [unfold st2; cbn; rewrite Mbr; exact Hbr|]]]].
      split; [intro Ec; unfold st2; cbn; rewrite Mbr; exact (Hpbr Ec)|].
      split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r c); [lia|apply Hhi; exact Hr]|].
      split; [unfold st2; cbn; rewrite Mro; exact Hpq|].
      split; [intros m Hm; unfold st2; cbn; rewrite Mmb; exact (Hmn m Hm)|].
      exists ppc, cpcs'.
      split; [intros s0 x Hs0 Hx Hpx; unfold st2 in Hpx; cbn in Hpx; rewrite (Fstg s0 x Hs0 Hx) in Hpx; exact (Hng s0 x Hs0 Hx Hpx)|].
      split; [intros r x Hin; unfold st2 in Hin; cbn in Hin; apply unfenced_clear_in in Hin as [Hin _]; exact (Huf r x Hin)|].
      split; [unfold set_prog; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpp|].
      split; [exact Hpwf|].
      split.
      { intros c0 Hc0; unfold set_prog, cpcs'; destruct (Nat.eqb_spec c0 c) as [->|Hne].
        - split; [symmetry; exact M1|split; [exact M2|split]].
          + destruct Hcq as (Q1 & Q2 & Q3).
            unfold cpc', cons_mid_pc, cons_after_mid, cons_after_prev; destruct (pcc_mid (pcp_cons P c g)).
            * destruct (has_prev_of (pcp_drain P) g) eqn:Ehp.
              -- cbn [cons_queue_ok]; unfold st2; cbn; rewrite Mro; split; [exact Q1|split; [exact Q2|exact Q3]].
              -- destruct (pcp_drain P g) eqn:Edr.
                 ++ cbn [cons_queue_ok]; unfold st2; cbn; rewrite Mro; split; [exact Q1|split; [exact Q2|exact Q3]].
                 ++ assert (Hsg : S g < pcp_total P) by (destruct Hpok as [Hlast _]; destruct (Nat.eq_dec g (pcp_total P - 1)); [subst; rewrite Hlast in Edr by lia; discriminate|lia]).
                    unfold cons_chunk_start; rewrite (proj2 (Nat.ltb_lt (S g) (pcp_total P)) Hsg); cbn [cons_queue_ok].
                    unfold has_prev_of; cbn [Nat.eqb negb andb]; replace (S g - 1) with g by lia; rewrite Edr; cbn [negb].
                    unfold st2; cbn; rewrite Mro; split; [exact Q1|split; [exact Q2|exact Q3]].
            * cbn [cons_queue_ok]; unfold st2; cbn; rewrite Mro; split; [exact Q1|split; [exact Q2|exact Q3]].
          + split; [intros x Hin; unfold st2 in Hin; cbn in Hin; apply unfenced_clear_in in Hin as [_ Hne]; congruence|].
            destruct Hcpr as (Hv & Hb & Hbr_c); destruct Hb as (Qb1 & Qb2 & Hbi).
            eapply cons_priv_ok_frame with (st1 := st) (cpc := cpc'); try exact Hc;
              try (intros vs Ev; unfold st2; cbn; exact (Fv c vs Hc Ev));
              try (intros x Hx; unfold st2; cbn; apply (proj1 (Fbc x Hx)); exact (proj1 (proj2 (Hbi x Hx))));
              try (unfold st2; cbn; rewrite Mbr; reflexivity);
              try (unfold st2; cbn; rewrite Mro; reflexivity);
              try (unfold st2; cbn; rewrite Mro; lia); [|left; unfold st2; cbn; exact Msy].
            unfold cpc', cons_mid_pc, cons_after_mid, cons_after_prev in Mv |- *;
            destruct (pcc_mid (pcp_cons P c g)); [destruct (has_prev_of (pcp_drain P) g); [|destruct (pcp_drain P g); [|unfold cons_chunk_start, cons_tail_start; destruct (S g <? pcp_total P); [|destruct (pcr_trailing_bar rp)]]]|];
            (split; [|split; [split; [exact Qb1|split; [exact Qb2|exact Hbi]]|exact Hbr_c]];
             unfold cons_vote_ok in Hv |- *; case_eq (pcr_vote_slot rp c); [intros vs Ev|intros _; exact I]; rewrite Ev in Hv;
             eapply (cons_vote_idle_mono rp P Hwf); [|exact Hv]; cbn [c_vote_next_g] in *; lia).
        - destruct (Hcs c0 Hc0) as (Hp0 & Hwf0 & Hq0 & Huf0 & Hpr0);
          split; [exact Hp0|split; [exact Hwf0|split; [destruct (cpcs c0); cbn [cons_queue_ok] in *; unfold st2; cbn; rewrite Mro; exact Hq0|]]].
          split; [intros x Hin; unfold st2 in Hin; cbn in Hin; apply unfenced_clear_in in Hin as [Hin _]; exact (Huf0 x Hin)|].
          eapply cons_priv_ok_frame with (st1 := st); try exact Hpr0; try exact Hc0;
            try (intros vs Ev; unfold st2; cbn; exact (Fv c0 vs Hc0 Ev));
            try (intros x Hx; unfold st2; cbn; exact (Fbo c0 x Hc0 Hne Hx));
            try (unfold st2; cbn; rewrite Mbr; reflexivity);
            try (unfold st2; cbn; rewrite Mro; reflexivity);
            try (unfold st2; cbn; rewrite Mro; lia); left; unfold st2; cbn; exact Msy. }
      split; [intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [unfold cpc'; rewrite M4; pose proof (Htp c Hc); rewrite Ecpc in H; exact H|apply Htp; exact Hc0]|].
      intros s0 Hs0; eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
        try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0);
        try (intros; unfold st2; cbn; rewrite Mmb; reflexivity);
        try (intros x Hx; unfold st2; cbn; exact (Fstg s0 x Hs0 Hx));
        try (intros c0 x _ _; unfold st2; cbn; rewrite Mro; reflexivity);
        try (intros r q0 _; unfold st2; cbn; rewrite Mro; lia);
        try reflexivity; try (intros H; exact H);
        try (intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
      + intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [unfold cpc'; rewrite (proj1 (M3 s0)), Ecpc; reflexivity|reflexivity].
      + intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [unfold cpc'; rewrite (proj2 (M3 s0)), Ecpc; reflexivity|reflexivity].
      + destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
    - (* CWgFence *)
      injection Hpr as Ea Erest; subst a rest.
      assert (Hawf : act_wf st (ActWgmmaFence c) = true).
      { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok; rewrite Hnr, Hth, layout_ok_pc by exact Hwf;
        rewrite (proj2 (Nat.ltb_lt c (n_roles rp)) Hcr), (role_wg_ok_cons rp st c Hnr Hth Hc); reflexivity. }
      split; [unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; discriminate|].
      intros st' Hst'; rewrite epoch_step_unfold_wf in Hst' by exact Hawf; cbn [epoch_step_core] in Hst'; injection Hst' as <-.
      destruct Hpok as (_ & _ & _ & Hco & _); destruct (Hco c g Hc Hcwf) as (_ & _ & Hiss_sc & _).
      set (cpcs' := fun c0 => if c0 =? c then CIss g (pcc_iss (pcp_cons P c g)) else cpcs c0).
      unfold main_inv.
      split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
      split; [exact Hpbr|].
      split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r c); [lia|apply Hhi; exact Hr]|].
      split; [cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpq|].
      split; [exact Hmn|].
      exists ppc, cpcs'.
      split; [exact Hng|split; [exact Huf|]].
      split; [unfold set_prog; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpp|].
      split; [exact Hpwf|].
      split.
      { intros c0 Hc0; unfold set_prog, cpcs'; destruct (Nat.eqb_spec c0 c) as [->|Hne].
        - split; [reflexivity|split; [split; assumption|]].
          destruct Hcq as (Q1 & Q2 & Q3).
          split; [cbn [cons_queue_ok es_roles upd_role]; rewrite Nat.eqb_refl; cbn; rewrite Q1, Q2; split; [constructor|split; [constructor|split; [constructor|exact Q3]]]|].
          split; [exact Hcuf|].
          eapply cons_priv_ok_frame with (st1 := st) (cpc := CIss g (pcc_iss (pcp_cons P c g))); try exact Hc; try reflexivity;
            try (intros; reflexivity); try (cbn; rewrite Nat.eqb_refl; reflexivity); try (cbn; rewrite Nat.eqb_refl; lia);
            [exact Hcpr|left; reflexivity].
        - destruct (Hcs c0 Hc0) as (Hp0 & Hwf0 & Hq0 & Huf0 & Hpr0).
          split; [exact Hp0|split; [exact Hwf0|]].
          assert (Hrc0 : forall rs0, es_roles (upd_role st c rs0) c0 = es_roles st c0) by (intros; cbn; rewrite (proj2 (Nat.eqb_neq c0 c) Hne); reflexivity).
          split; [destruct (cpcs c0); cbn [cons_queue_ok] in *; rewrite Hrc0; exact Hq0|split; [exact Huf0|]].
          eapply cons_priv_ok_frame with (st1 := st); try exact Hpr0; try exact Hc0; try reflexivity;
            try (intros; reflexivity); try (rewrite Hrc0; reflexivity); try (rewrite Hrc0; lia); left; reflexivity. }
      split; [intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [cbn; pose proof (Htp c Hc); rewrite Ecpc in H; exact H|apply Htp; exact Hc0]|].
      intros s0 Hs0; eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
        try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0); try reflexivity; try (intros; reflexivity);
        try (intros H; exact H); try (intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
      + intros c0 x _ _; cbn [es_roles upd_role]; destruct (Nat.eqb_spec c0 c) as [->|]; reflexivity.
      + intros r q0 _; cbn [es_roles upd_role]; destruct (Nat.eqb_spec r c) as [->|]; cbn [rs_vc]; lia.
      + intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
      + intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
      + destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
    - (* CIss *)
      destruct rem as [|a1 rem]; cbn [app] in Hpr.
      + (* ActWgmmaCommit c *)
        destruct Hcwf as [Hg _]. injection Hpr as Ea Erest; subst a rest.
        assert (Hawf : act_wf st (ActWgmmaCommit c) = true).
        { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok; rewrite Hnr, Hth, layout_ok_pc by exact Hwf;
          rewrite (proj2 (Nat.ltb_lt c (n_roles rp)) Hcr), (role_wg_ok_cons rp st c Hnr Hth Hc); reflexivity. }
        split; [unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; discriminate|].
        intros st' Hst'; rewrite epoch_step_unfold_wf in Hst' by exact Hawf; cbn [epoch_step_core] in Hst'; injection Hst' as <-.
        destruct Hpok as (_ & _ & _ & Hco & _); destruct (Hco c g Hc Hg) as (_ & _ & _ & Hmid_sc & _).
        set (rs := es_roles st c).
        set (grp1 := mk_wgmma_group (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs)).
        set (st1 := upd_role st c (mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs ++ [grp1]) [] [] (rs_wgmma_touched_regs rs) (rs_bulk_queue rs) (rs_bulk_pending rs))).
        assert (Hocc_eq : forall c0 x, occ (wgq_of (es_roles st1 c0)) x = occ (wgq_of (es_roles st c0)) x).
        { intros c0 x; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec c0 c) as [->|]; [|reflexivity].
          unfold wgq_of; cbn [rs_wgmma_queue rs_wgmma_pending_smem]; rewrite map_app, concat_app; cbn [map concat]; rewrite !app_nil_r; reflexivity. }
        destruct (pcr_read_mode rp) eqn:Erm; cbn [app].
        * set (cpcs' := fun c0 => if c0 =? c then CFence g else cpcs c0).
          change (main_inv rp P st1 (set_prog p c (ActFenceProxyAsync c false :: pcc_mid (pcp_cons P c g) ++
            (if has_prev_of (pcp_drain P) g then [ActWgmmaWait c 1; ActMbarArrive c (m_empty rp ((g - 1) mod pcr_R rp)) 1 false] else []) ++
            (if pcp_drain P g then [ActWgmmaWait c 0; ActMbarArrive c (m_empty rp (g mod pcr_R rp)) 1 false] ++ pcc_epi_acts c (pcp_cons P c g) else []) ++
            cons_chunks_from rp P c (S g) ++ role_tail_full rp P c))).
          unfold main_inv.
          split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
          split; [exact Hpbr|].
          split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r c); [lia|apply Hhi; exact Hr]|].
          split; [unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpq|].
          split; [exact Hmn|].
          exists ppc, cpcs'.
          split; [exact Hng|split; [exact Huf|]].
          split; [unfold set_prog; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpp|].
          split; [exact Hpwf|].
          split.
          { intros c0 Hc0; unfold set_prog, cpcs'; destruct (Nat.eqb_spec c0 c) as [->|Hne].
            - split; [reflexivity|split; [split; assumption|split]].
              + destruct Hcq as (Hps & Hpr0 & _ & Hq0).
                cbn [cons_queue_ok]; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn; unfold rs;
                split; [reflexivity|split; [reflexivity|]].
                destruct (has_prev_of (pcp_drain P) g);
                  [destruct Hq0 as (grp0 & -> & Hs0 & Hr0); exists grp0, grp1; repeat split; assumption
                  |rewrite Hq0; exists grp1; repeat split; assumption].
              + split; [exact Hcuf|].
                eapply cons_priv_ok_frame with (st1 := st) (cpc := CFence g); try exact Hc; try reflexivity;
                  try (intros; reflexivity);
                  try (unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity);
                  try (unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; lia); [exact Hcpr|left; reflexivity].
            - destruct (Hcs c0 Hc0) as (Hp0 & Hwf0 & Hq0 & Huf0 & Hpr0).
              split; [exact Hp0|split; [exact Hwf0|]].
              assert (Hrc0 : es_roles st1 c0 = es_roles st c0) by (unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq c0 c) Hne); reflexivity).
              split; [destruct (cpcs c0); cbn [cons_queue_ok] in *; rewrite Hrc0; exact Hq0|split; [exact Huf0|]].
              eapply cons_priv_ok_frame with (st1 := st); try exact Hpr0; try exact Hc0; try reflexivity;
                try (intros; reflexivity); try (rewrite Hrc0; reflexivity); try (rewrite Hrc0; lia); left; reflexivity. }
          split; [intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [cbn; pose proof (Htp c Hc); rewrite Ecpc in H; exact H|apply Htp; exact Hc0]|].
          intros s0 Hs0; eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
            try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0); try reflexivity; try (intros; reflexivity);
            try (intros H; exact H); try (intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
          -- intros c0 x _ _; apply Hocc_eq.
          -- intros r q0 _; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec r c) as [->|]; cbn [rs_vc]; unfold rs; lia.
          -- intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
          -- intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
          -- destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
        * destruct (cons_mid_pc_props rp P Hwf Hpok c g (pcc_mid (pcp_cons P c g)) Hc Hg Hmid_sc) as (M1 & M2 & M3 & M4 & Mv).
          set (cpc' := cons_mid_pc rp P c g (pcc_mid (pcp_cons P c g))).
          set (cpcs' := fun c0 => if c0 =? c then cpc' else cpcs c0).
          change (main_inv rp P st1 (set_prog p c (pcc_mid (pcp_cons P c g) ++
            (if has_prev_of (pcp_drain P) g then [ActWgmmaWait c 1; ActMbarArrive c (m_empty rp ((g - 1) mod pcr_R rp)) 1 false] else []) ++
            (if pcp_drain P g then [ActWgmmaWait c 0; ActMbarArrive c (m_empty rp (g mod pcr_R rp)) 1 false] ++ pcc_epi_acts c (pcp_cons P c g) else []) ++
            cons_chunks_from rp P c (S g) ++ role_tail_full rp P c))).
          unfold main_inv.
          split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
          split; [exact Hpbr|].
          split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r c); [lia|apply Hhi; exact Hr]|].
          split; [unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpq|].
          split; [exact Hmn|].
          exists ppc, cpcs'.
          split; [exact Hng|split; [exact Huf|]].
          split; [unfold set_prog; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpp|].
          split; [exact Hpwf|].
          split.
          { intros c0 Hc0; unfold set_prog, cpcs'; destruct (Nat.eqb_spec c0 c) as [->|Hne].
            - split; [symmetry; exact M1|split; [exact M2|split]].
              + destruct Hcq as (Hps & Hpr0 & _ & Hq0).
                unfold cpc', cons_mid_pc, cons_after_mid, cons_after_prev; destruct (pcc_mid (pcp_cons P c g)).
                * destruct (has_prev_of (pcp_drain P) g) eqn:Ehp.
                  -- destruct Hq0 as (grp0 & Hqg & Hs0 & Hr0); cbn [cons_queue_ok]; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn; unfold rs; rewrite Hqg;
                     split; [reflexivity|split; [reflexivity|exists grp0, grp1; repeat split; assumption]].
                  -- destruct (pcp_drain P g) eqn:Edr.
                     ++ cbn [cons_queue_ok]; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn; unfold rs; rewrite Hq0;
                        split; [reflexivity|split; [reflexivity|exists grp1; repeat split; assumption]].
                     ++ assert (Hsg : S g < pcp_total P) by (destruct Hpok as [Hlast _]; destruct (Nat.eq_dec g (pcp_total P - 1)); [subst; rewrite Hlast in Edr by lia; discriminate|lia]).
                        unfold cons_chunk_start; rewrite (proj2 (Nat.ltb_lt (S g) (pcp_total P)) Hsg); cbn [cons_queue_ok].
                        unfold has_prev_of; cbn [Nat.eqb negb andb]; replace (S g - 1) with g by lia; rewrite Edr; cbn [negb].
                        unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn; unfold rs; rewrite Hq0;
                        split; [reflexivity|split; [reflexivity|exists grp1; repeat split; assumption]].
                * cbn [cons_queue_ok]; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn; unfold rs;
                  split; [reflexivity|split; [reflexivity|]].
                  destruct (has_prev_of (pcp_drain P) g);
                    [destruct Hq0 as (grp0 & -> & Hs0 & Hr0); exists grp0, grp1; repeat split; assumption
                    |rewrite Hq0; exists grp1; repeat split; assumption].
              + split; [intros x Hin; destruct (Hcuf x Hin) as [Hrm _]; congruence|].
                destruct Hcpr as (Hv & Hb & Hbr_c);
                eapply cons_priv_ok_frame with (st1 := st) (cpc := cpc'); try exact Hc; try reflexivity;
                  try (intros; reflexivity);
                  try (unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity);
                  try (unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; lia); [|left; reflexivity].
                unfold cpc', cons_mid_pc, cons_after_mid, cons_after_prev in Mv |- *;
                destruct (pcc_mid (pcp_cons P c g)); [destruct (has_prev_of (pcp_drain P) g); [|destruct (pcp_drain P g); [|unfold cons_chunk_start, cons_tail_start; destruct (S g <? pcp_total P); [|destruct (pcr_trailing_bar rp)]]]|];
                (split; [|split; [exact Hb|exact Hbr_c]];
                 unfold cons_vote_ok in Hv |- *; case_eq (pcr_vote_slot rp c); [intros vs Ev|intros _; exact I]; rewrite Ev in Hv;
                 eapply (cons_vote_idle_mono rp P Hwf); [|exact Hv]; cbn [c_vote_next_g] in *; lia).
            - destruct (Hcs c0 Hc0) as (Hp0 & Hwf0 & Hq0 & Huf0 & Hpr0).
              split; [exact Hp0|split; [exact Hwf0|]].
              assert (Hrc0 : es_roles st1 c0 = es_roles st c0) by (unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq c0 c) Hne); reflexivity).
              split; [destruct (cpcs c0); cbn [cons_queue_ok] in *; rewrite Hrc0; exact Hq0|split; [exact Huf0|]].
              eapply cons_priv_ok_frame with (st1 := st); try exact Hpr0; try exact Hc0; try reflexivity;
                try (intros; reflexivity); try (rewrite Hrc0; reflexivity); try (rewrite Hrc0; lia); left; reflexivity. }
          split; [intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [unfold cpc'; rewrite M4; pose proof (Htp c Hc); rewrite Ecpc in H; exact H|apply Htp; exact Hc0]|].
          intros s0 Hs0; eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
            try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0); try reflexivity; try (intros; reflexivity);
            try (intros H; exact H); try (intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
          -- intros c0 x _ _; apply Hocc_eq.
          -- intros r q0 _; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec r c) as [->|]; cbn [rs_vc]; unfold rs; lia.
          -- intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [unfold cpc'; rewrite (proj1 (M3 s0)), Ecpc; reflexivity|reflexivity].
          -- intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [unfold cpc'; rewrite (proj2 (M3 s0)), Ecpc; reflexivity|reflexivity].
          -- destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
      + (* Non-empty rem in CIss: either is_scx_r or ActWgmmaIssue *)
        destruct Hcwf as [Hg Hsc]; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha Hrem].
        injection Hpr as Ea Erest; subst a1 rest.
        destruct (is_scx_r (pcr_AR rp) c a) eqn:Escx.
        * eapply main_inv_step_sc_cons with (c := c) (cpc' := CIss g rem); try eassumption; try reflexivity;
            try (apply (is_scx_imp_sc rp); exact Escx); try (split; assumption); try (rewrite Ecpc; reflexivity);
            try (intros s; rewrite Ecpc; split; reflexivity).
          -- intros rg Hrg; eapply (cons_reg_not_in_flight rp P) with (cpc := cpcs c); [exact (proj1 (proj2 (proj2 (Hcs c Hc))))|].
             destruct Hrg as [->| ->]; cbn [is_scx_r] in Escx; apply andb_prop in Escx as [_ Hnr0];
             apply negb_true_iff in Hnr0; intro Hin; apply (proj2 (nat_in_list_true_iff rg (pcr_AR rp))) in Hin; congruence.
          -- intros st' Esl Ebr Esy Euf Evc Eq1 Eq2 Eq3 Ebq Ebp Etouch.
             destruct Hcq as (Q1 & Q2 & Q3 & Q4).
             split; [|split; [intros x Hin; rewrite Euf in Hin; exact (Hcuf x Hin)|]].
             ++ cbn [cons_queue_ok]; rewrite Eq1, Eq2, Eq3; split; [exact Q1|split; [exact Q2|split; [|exact Q4]]].
                rewrite Forall_forall; intros rg Hin; destruct (Etouch rg Hin) as [H0| ->].
                ** rewrite Forall_forall in Q3; exact (Q3 rg H0).
                ** cbn [is_scx_r] in Escx; apply andb_prop in Escx as [_ Hnr0]; apply negb_true_iff in Hnr0;
                   intro H1; apply (proj2 (nat_in_list_true_iff rg (pcr_AR rp))) in H1; congruence.
             ++ eapply cons_priv_ok_frame with (st1 := st) (cpc := CIss g rem); try exact Hc; try (intros; rewrite Esl; reflexivity);
                  try (rewrite Ebr; reflexivity); try exact Ebq; try exact Ebp; try (rewrite Evc; lia); [exact Hcpr|left; exact Esy].
        * (* ActWgmmaIssue c smem regs *)
          unfold is_iss_r in Ha; rewrite Escx in Ha; cbn [orb] in Ha.
          destruct a; try discriminate; repeat rewrite andb_true_iff in Ha; destruct Ha as ((((Hr_eq & Hne) & Hnd) & Hss) & Hrg).
          apply Nat.eqb_eq in Hr_eq; subst r.
          set (s := g mod pcr_R rp). assert (Hs : s < pcr_R rp) by (apply Nat.mod_upper_bound; lia).
          assert (Hsmem_sub : forall x, In x smem -> In x (pcr_stage_slots rp s)).
          { intros x Hx; rewrite forallb_forall in Hss; apply nat_in_list_true_iff; exact (Hss x Hx). }
          assert (Hregs_sub : forall rg, In rg regs -> In rg (pcr_AR rp)).
          { intros rg Hrg0; rewrite forallb_forall in Hrg; apply nat_in_list_true_iff; exact (Hrg rg Hrg0). }
          assert (Hawf : act_wf st (ActWgmmaIssue c smem regs) = true).
          { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, slot_ok; rewrite Hnr, Hns, Hth, layout_ok_pc by exact Hwf;
            rewrite (proj2 (Nat.ltb_lt c (n_roles rp)) Hcr), (role_wg_ok_cons rp st c Hnr Hth Hc); cbn [andb].
            apply forallb_forall; intros x Hx; apply Nat.ltb_lt;
            destruct (pcr_Hslots_ok rp Hwf s Hs) as (_ & _ & Hbd); rewrite Forall_forall in Hbd; exact (Hbd x (Hsmem_sub x Hx)). }
          pose proof (Hst s Hs) as Hsis.
          destruct Hsis as (mbf & mbe & Emf & Eme & If1 & If2 & If3 & Ie1 & Ie2 & Ie3 & Hvis &
                            Hch & Hcvf & Henvf & Hcve & Hea & Hep & Hei & Hec & Hesl & Hmode &
                            Hvc1 & Hvc2 & Hvc3 & Hvc4 & Hrd).
          destruct (Hch c Hc) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
          assert (Hact_s : c_arr_of rp P (cpcs c) s < c_pass_of rp P (cpcs c) s).
          { rewrite Ecpc; cbn [c_arr_of c_pass_of]; rewrite rev_of_succ by assumption; unfold s; rewrite Nat.eqb_refl.
            destruct (has_prev_of (pcp_drain P) g); [pose proof (rev_of_mono (pcr_R rp) (g - 1) g (g mod pcr_R rp) HR Hs ltac:(lia)); lia|lia]. }
          assert (Hfeq_ph : mb_phase mbf = p_exp_of rp P ppc s) by lia.
          assert (Hcl_s : stage_closed_slots rp st mbf s).
          { destruct (pcr_conv_mode rp) eqn:Ecm;
              [destruct Hmode as (Efp & _ & _ & _ & _ & _ & mbr & _ & _ & _ & _ & _ & Rle1 & Rle2 & _ & _ & _ & _ & Req & _);
               destruct (Req ltac:(lia)) as (_ & _ & _ & _ & _ & Acl & _); exact (Acl ltac:(lia))
              |destruct Hmode as (_ & Hfeq & _); destruct (Hfeq Hfeq_ph) as (_ & _ & _ & _ & Acl); exact Acl]. }
          assert (Hph_pos : 0 < mb_phase mbf) by lia.
          destruct (mb_phase mbf) as [|ph0] eqn:Eph; [lia|].
          destruct Hcq as (Hps_ok & Hpr_ok & Htr_ok & Hq_ok).
          assert (Hregs_ok : forallb (fun rg => negb (nat_in_list rg (rs_wgmma_touched_regs (es_roles st c)))) regs = true).
          { apply forallb_forall; intros rg Hrg0; apply negb_true_iff.
            destruct (nat_in_list rg (rs_wgmma_touched_regs (es_roles st c))) eqn:Ein; [|reflexivity].
            apply nat_in_list_true_iff in Ein; rewrite Forall_forall in Htr_ok; exfalso; exact (Htr_ok rg Ein (Hregs_sub rg Hrg0)). }
          assert (Hsmem_ok : forallb (fun x =>
              proxy_async_ok (sl_proxy (es_slots st x)) && slot_owner_allows_wgmma (sl_owner (es_slots st x)) && slot_has_visible_writer (rs_vc (es_roles st c)) (es_slots st x)) smem = true).
          { apply forallb_forall; intros x Hx.
            destruct (Hcl_s x (Hsmem_sub x Hx)) as (Ho_x & _ & Hws_x).
            destruct (Hws_x ph0 Eph) as (Hpx_x & we & cvcf & Ewr & Ecvf & Hwe).
            rewrite Hpx_x, (owner_wgmma_allows rp st x _ Ho_x); cbn [proxy_async_ok andb].
            unfold slot_has_visible_writer; rewrite Ewr; apply vc_happens_after_iff.
            eapply Nat.le_trans; [exact Hwe|exact (Hvc1 c ph0 cvcf Hc ltac:(lia) Ecvf (full_writer rp))]. }
          split; [unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; cbv zeta; rewrite Hregs_ok, Hsmem_ok; discriminate|].
          intros st' Hst'; rewrite epoch_step_unfold_wf in Hst' by exact Hawf; cbn [epoch_step_core] in Hst';
          cbv zeta in Hst'; rewrite Hregs_ok, Hsmem_ok in Hst'; cbn [andb] in Hst'; injection Hst' as <-.
          set (rs := es_roles st c).
          set (rs' := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs)
                        (smem ++ rs_wgmma_pending_smem rs) (regs ++ rs_wgmma_pending_regs rs)
                        (rs_wgmma_touched_regs rs) (rs_bulk_queue rs) (rs_bulk_pending rs)).
          set (st1 := upd_role st c rs').
          set (st2 := fold_left (fun acc s0 => let sl := es_slots acc s0 in
                        upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl)))) smem st1).
          assert (Hfm : es_mbars st2 = es_mbars st /\ es_n_roles st2 = n_roles rp /\ es_n_slots st2 = pcr_n_slots rp /\
                        es_role_threads st2 = pc_threads rp /\ es_roles st2 = es_roles st1 /\ es_bars st2 = es_bars st /\
                        es_syncs st2 = es_syncs st /\ es_unfenced st2 = es_unfenced st).
          { assert (Hf : forall l0 acc,
              let a' := fold_left (fun a s0 => let sl := es_slots a s0 in upd_slot a s0 (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl)))) l0 acc in
              es_mbars a' = es_mbars acc /\ es_n_roles a' = es_n_roles acc /\ es_n_slots a' = es_n_slots acc /\
              es_role_threads a' = es_role_threads acc /\ es_roles a' = es_roles acc /\ es_bars a' = es_bars acc /\
              es_syncs a' = es_syncs acc /\ es_unfenced a' = es_unfenced acc).
            { induction l0 as [|z l0 IH]; intros acc; [repeat split|cbn [fold_left]; exact (IH _)]. }
            destruct (Hf smem st1) as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8); unfold st2, st1 in *; cbn in *; repeat split; congruence. }
          destruct Hfm as (Fm1 & Fm2 & Fm3 & Fm4 & Fm5 & Fm6 & Fm7 & Fm8).
          assert (Hadd : (forall x, owner_eq_wgmma rp st x (sl_owner (es_slots st x)) -> owner_eq_wgmma rp st2 x (sl_owner (es_slots st2 x))) /\
                         (forall x, sl_writer (es_slots st2 x) = sl_writer (es_slots st x) /\
                                    sl_readers (es_slots st2 x) = sl_readers (es_slots st x) /\
                                    sl_proxy (es_slots st2 x) = sl_proxy (es_slots st x))).
          { set (rs0 := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs)
                          (smem ++ rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs)
                          (rs_wgmma_touched_regs rs) (rs_bulk_queue rs) (rs_bulk_pending rs)).
            set (st2' := fold_left (fun acc s0 => let sl := es_slots acc s0 in
                           upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl))))
                           smem (upd_role st c rs0)).
            destruct (fold_wgmma_add rp smem c st Hc (fun x Hx => proj1 (Hcl_s x (Hsmem_sub x Hx))) (fun _ _ H => H) rs0 st2' eq_refl eq_refl) as (Ho0 & Hm0).
            assert (Hsl_eq : es_slots st2 = es_slots st2').
            { assert (Hf : forall l a b, es_slots a = es_slots b ->
                es_slots (fold_left (fun acc s0 => let sl := es_slots acc s0 in upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl)))) l a) =
                es_slots (fold_left (fun acc s0 => let sl := es_slots acc s0 in upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl)))) l b))
                by (induction l as [|z l IH]; intros a b E; [exact E|cbn; apply IH; cbn; rewrite E; reflexivity]).
              apply Hf; reflexivity. }
            assert (Hr_eq : es_roles st2' = es_roles (upd_role st c rs0)).
            { destruct (fold_left_mbars _ (fun acc s0 => let sl := es_slots acc s0 in upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl)))) smem (upd_role st c rs0) ltac:(intros ? ?; repeat split)) as (_&_&_&_&_&Er&_). exact Er. }
            split.
            - intros x Hx; rewrite Hsl_eq; eapply owner_eq_wgmma_ext; [|exact (Ho0 x Hx)].
              intros c0 _; rewrite Fm5, Hr_eq; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec c0 c) as [->|]; reflexivity.
            - intros x; rewrite Hsl_eq; exact (Hm0 x). }
          destruct Hadd as (Hadd_own & Hadd_meta).
          assert (Hsl_other : forall x, ~ In x smem -> es_slots st2 x = es_slots st x).
          { intros x Hni; change (es_slots st x) with (es_slots st1 x); unfold st2; apply fold_left_slots_other with (P := fun y => ~ In y smem); [|exact Hni].
            intros acc y Hy Hny; cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq x y) ltac:(intro E; subst; contradiction)); reflexivity. }
          assert (Hpriv_v : forall c0, c0 < pcr_n_cons rp -> forall vs, pcr_vote_slot rp c0 = Some vs -> es_slots st2 vs = es_slots st vs).
          { intros c0 Hc0 vs Ev; apply Hsl_other; intro Hin; destruct (pcr_Hvote_ok rp Hwf c0 vs Hc0 Ev) as (_ & Hns0 & _); exact (Hns0 s Hs (Hsmem_sub vs Hin)). }
          assert (Hpriv_b : forall c0, c0 < pcr_n_cons rp -> forall x, In x (pcr_bulk_slots rp c0) -> es_slots st2 x = es_slots st x).
          { intros c0 Hc0 x Hx; apply Hsl_other; intro Hin; destruct (pcr_Hbulk_ok rp Hwf c0 Hc0) as (_ & _ & Hbd); exact (proj1 (Hbd x Hx) s Hs (Hsmem_sub x Hin)). }
          set (cpcs' := fun c0 => if c0 =? c then CIss g rem else cpcs c0).
          match goal with |- main_inv rp P ?S ?P0 => change (main_inv rp P st2 P0) end. unfold main_inv.
          split; [exact Fm2|split; [exact Fm3|split; [exact Fm4|split; [rewrite Fm6; exact Hbr|]]]].
          split; [intro Ec; rewrite Fm6; exact (Hpbr Ec)|].
          split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r c); [lia|apply Hhi; exact Hr]|].
          split; [rewrite Fm5; unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpq|].
          split; [intros m Hm; rewrite Fm1; apply Hmn; exact Hm|].
          exists ppc, cpcs'.
          split; [intros s0 x Hs0 Hx Hpx; destruct (Hadd_meta x) as (_ & _ & Ep); rewrite Ep in Hpx; exact (Hng s0 x Hs0 Hx Hpx)|].
          split; [intros r x Hin; rewrite Fm8 in Hin; exact (Huf r x Hin)|].
          split; [unfold set_prog; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpp|].
          split; [exact Hpwf|].
          split.
          { intros c0 Hc0; unfold set_prog, cpcs'; destruct (Nat.eqb_spec c0 c) as [->|Hne0].
            - split; [reflexivity|split; [split; assumption|split; [|split; [intros x Hin; rewrite Fm8 in Hin; exact (Hcuf x Hin)|]]]].
              + cbn [cons_queue_ok]; rewrite Fm5; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; unfold rs'; cbn.
                split; [apply Forall_app; split; [rewrite Forall_forall; exact Hsmem_sub|exact Hps_ok]|].
                split; [apply Forall_app; split; [rewrite Forall_forall; exact Hregs_sub|exact Hpr_ok]|split; assumption].
              + eapply cons_priv_ok_frame with (st1 := st) (cpc := CIss g rem); try exact Hc;
                  try (exact (Hpriv_v c Hc)); try (exact (Hpriv_b c Hc)); try (rewrite Fm6; reflexivity);
                  try (rewrite Fm5; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity);
                  try (rewrite Fm5; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; lia);
                  [exact Hcpr|left; exact Fm7].
            - destruct (Hcs c0 Hc0) as (Hp0 & Hwf0 & Hq0 & Huf0 & Hpr0).
              split; [exact Hp0|split; [exact Hwf0|]].
              assert (Hrc0 : es_roles st2 c0 = es_roles st c0) by (rewrite Fm5; unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq c0 c) Hne0); reflexivity).
              split; [destruct (cpcs c0); cbn [cons_queue_ok] in *; rewrite Hrc0; exact Hq0|split; [intros x Hin; rewrite Fm8 in Hin; exact (Huf0 x Hin)|]].
              eapply cons_priv_ok_frame with (st1 := st); try exact Hpr0; try exact Hc0;
                try (exact (Hpriv_v c0 Hc0)); try (exact (Hpriv_b c0 Hc0)); try (rewrite Fm6; reflexivity);
                try (rewrite Hrc0; reflexivity); try (rewrite Hrc0; lia); left; exact Fm7. }
          split; [intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [cbn; pose proof (Htp c Hc); rewrite Ecpc in H; exact H|apply Htp; exact Hc0]|].
          intros s0 Hs0. destruct (Nat.eq_dec s0 s) as [->|Hne_s].
          -- exists mbf, mbe.
             split; [rewrite Fm1; exact Emf|split; [rewrite Fm1; exact Eme|]].
             split; [exact If1|split; [exact If2|split; [exact If3|]]].
             split; [exact Ie1|split; [exact Ie2|split; [exact Ie3|]]].
             split. { intros r Hr; rewrite Fm5; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec r c) as [->|]; apply Hvis; exact Hr. }
             split. { intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [pose proof (Hch c Hc) as Hchc; rewrite Ecpc in Hchc; rewrite Eph; exact Hchc|rewrite Eph; exact (Hch c0 Hc0)]. }
             split; [rewrite Eph; exact Hcvf|split; [intros ph cvc Hcv; rewrite Fm5; unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq (env_role rp) c) ltac:(unfold env_role, n_roles; lia)); exact (Henvf ph cvc Hcv)|split; [exact Hcve|]]].
             split. { rewrite Hea; f_equal; apply count_cons_arr_ext; intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity]. }
             split; [exact Hep|split; [exact Hei|split; [exact Hec|split; [exact Hesl|]]]].
             split.
             { eapply stage_mode_ext with (st1 := st) (st2 := st2); try exact Hs; try exact Hpwf; try exact C5;
                 try (intros _; rewrite Fm1; reflexivity);
                 try (intros r q0 _; rewrite Fm5; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec r c) as [->|]; cbn; unfold rs; lia); [| |rewrite Eph; exact Hmode].
               - intros x _; destruct (Hadd_meta x) as (Ew & _ & Ep); split; [exact Ew|split; [exact Ep|apply Hadd_own]].
               - intros x _ Hlt; lia. }
             split. { intros c0 ph cvc Hc0 Hlt Hcv q0; unfold cpcs' in Hlt; destruct (Nat.eqb_spec c0 c) as [->|]; [change (c_pass_of rp P (CIss g rem) s) with (c_pass_of rp P (CIss g (ActWgmmaIssue c smem regs :: rem)) s) in Hlt; rewrite <- Ecpc in Hlt; rewrite Fm5; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; exact (Hvc1 c ph cvc Hc Hlt Hcv q0)|rewrite Fm5; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec c0 c); [lia|exact (Hvc1 c0 ph cvc Hc0 Hlt Hcv q0)]]. }
             split; [exact Hvc2|].
             split. { intros c0 ph cvc Hc0 He Hca0 Hcv q0; unfold cpcs' in Hca0; destruct (Nat.eqb_spec c0 c) as [->|]; [change (c_arr_of rp P (CIss g rem) s) with (c_arr_of rp P (CIss g (ActWgmmaIssue c smem regs :: rem)) s) in Hca0; rewrite <- Ecpc in Hca0; exact (Hvc3 c ph cvc Hc He Hca0 Hcv q0)|exact (Hvc3 c0 ph cvc Hc0 He Hca0 Hcv q0)]. }
             split. { intros ph cvce Hlt Hcv q0; rewrite Fm5; unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact (Hvc4 ph cvce Hlt Hcv q0). }
             intros Hfr x rr re Hx Hin. destruct (Hadd_meta x) as (_ & Erd & _); rewrite Erd in Hin.
             destruct (Hrd Hfr x rr re Hx Hin) as (Hrr & Hre & Hid).
             split; [exact Hrr|split; [rewrite Fm5; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec rr c) as [->|]; exact Hre|]].
             unfold cpcs'; destruct (Nat.eqb_spec rr c) as [->|]; [rewrite Ecpc in Hid|]; exact Hid.
          -- eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
               try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0); try (intros; rewrite Fm1; reflexivity); try reflexivity;
               try (intros H; exact H); try (intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
             ++ intros x Hx; apply Hsl_other; intro Hxs; exact (Hne_s (stage_slot_unique rp Hwf s0 s x Hs0 Hs Hx (Hsmem_sub x Hxs))).
             ++ intros c0 x _ Hx; rewrite Fm5; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec c0 c) as [->|]; [|reflexivity].
                unfold wgq_of, rs', rs; cbn [rs_wgmma_queue rs_wgmma_pending_smem]; rewrite !occ_app, (occ_zero_notin smem x); [lia|intro Hxs; exact (Hne_s (stage_slot_unique rp Hwf s0 s x Hs0 Hs Hx (Hsmem_sub x Hxs)))].
             ++ intros r q0 _; rewrite Fm5; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec r c) as [->|]; cbn [rs_vc rs']; unfold rs; lia.
             ++ intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
             ++ intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
             ++ destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
    - (* CMid *)
      destruct Hcwf as (Hg & Hne & Hsc). destruct rem as [|a1 rem]; [congruence|].
      cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha Hrem]; cbn [app] in Hpr.
      injection Hpr as Ea Erest; subst a1 rest.
      destruct (cons_mid_pc_props rp P Hwf Hpok c g rem Hc Hg Hrem) as (M1 & M2 & M3 & M4 & Mv).
      eapply main_inv_step_sc_cons with (c := c) (cpc' := cons_mid_pc rp P c g rem); try eassumption;
        try (apply (is_scx_imp_sc rp); exact Ha); try (symmetry; exact M1);
        try (rewrite Ecpc; exact M4); try (intros s; rewrite Ecpc; exact (M3 s)).
      + intros rg Hrg; eapply (cons_reg_not_in_flight rp P) with (cpc := cpcs c); [exact (proj1 (proj2 (proj2 (Hcs c Hc))))|].
        destruct Hrg as [->| ->]; cbn [is_scx_r] in Ha; apply andb_prop in Ha as [_ Hnr0];
        apply negb_true_iff in Hnr0; intro Hin; apply (proj2 (nat_in_list_true_iff rg (pcr_AR rp))) in Hin; congruence.
      + intros st' Esl Ebr Esy Euf Evc Eq1 Eq2 Eq3 Ebq Ebp _;
        split; [|split; [intros x Hin; rewrite Euf in Hin; exfalso; exact (Hcuf x Hin)|]].
        * destruct Hcq as (Hps & Hpr0 & Hq0).
          unfold cons_mid_pc, cons_after_mid, cons_after_prev; destruct rem.
          -- destruct (has_prev_of (pcp_drain P) g) eqn:Ehp; [cbn [cons_queue_ok]; rewrite Eq1, Eq2, Eq3; split; [exact Hps|split; [exact Hpr0|exact Hq0]]|].
             destruct (pcp_drain P g) eqn:Edr; [cbn [cons_queue_ok]; rewrite Eq1, Eq2, Eq3; split; [exact Hps|split; [exact Hpr0|exact Hq0]]|].
             assert (Hsg : S g < pcp_total P) by (destruct Hpok as [Hlast _]; destruct (Nat.eq_dec g (pcp_total P - 1)); [subst; rewrite Hlast in Edr by lia; discriminate|lia]).
             unfold cons_chunk_start; rewrite (proj2 (Nat.ltb_lt (S g) (pcp_total P)) Hsg); cbn [cons_queue_ok].
             unfold has_prev_of; cbn [Nat.eqb negb andb]; replace (S g - 1) with g by lia; rewrite Edr; cbn [negb].
             rewrite Eq1, Eq2, Eq3; split; [exact Hps|split; [exact Hpr0|exact Hq0]].
          -- cbn [cons_queue_ok]; rewrite Eq1, Eq2, Eq3; split; [exact Hps|split; [exact Hpr0|exact Hq0]].
        * destruct Hcpr as (Hv & Hb & Hbr_c);
          eapply cons_priv_ok_frame with (st1 := st) (cpc := cons_mid_pc rp P c g rem); try exact Hc;
            try (intros; rewrite Esl; reflexivity); try (rewrite Ebr; reflexivity); try exact Ebq; try exact Ebp;
            try (rewrite Evc; lia); [|left; exact Esy].
          unfold cons_mid_pc, cons_after_mid, cons_after_prev in Mv |- *;
          destruct rem; [destruct (has_prev_of (pcp_drain P) g); [|destruct (pcp_drain P g); [|unfold cons_chunk_start, cons_tail_start; destruct (S g <? pcp_total P); [|destruct (pcr_trailing_bar rp)]]]|];
          (split; [|split; [exact Hb|exact Hbr_c]];
           unfold cons_vote_ok in Hv |- *; case_eq (pcr_vote_slot rp c); [intros vs Ev|intros _; exact I]; rewrite Ev in Hv;
           eapply (cons_vote_idle_mono rp P Hwf); [|exact Hv]; cbn [c_vote_next_g] in *; lia).
    - (* CWaitPrev *)
      destruct Hcwf as [Hg Ehp]. injection Hpr as Ea Erest; subst a rest.
      destruct Hcq as (Hps & Hpr0 & grp0 & grp1 & Hq_eq & Hs0 & Hr0 & Hs1 & Hr1).
      assert (Hgpos : 0 < g) by (unfold has_prev_of in Ehp; apply andb_prop in Ehp as [E1 _]; apply negb_true_iff, Nat.eqb_neq in E1; lia).
      eapply cons_step_wgmma_wait with (c := c) (keep := 1) (s_ret := (g - 1) mod pcr_R rp)
        (grp_ret := grp0) (kept_q := [grp1]) (cpc' := CArrPrev g); try eassumption; try (apply Nat.mod_upper_bound; lia);
        try reflexivity; try (split; assumption); try (rewrite Ecpc; reflexivity).
      + rewrite Ecpc; cbn [c_arr_of c_pass_of].
        rewrite rev_of_succ, rev_of_prev by (try apply Nat.mod_upper_bound; lia).
        rewrite rev_of_at by exact HR. destruct (((g - 1) mod pcr_R rp) =? g mod pcr_R rp); lia.
      + intros s0; rewrite Ecpc; cbn; split; reflexivity.
      + intros st' Eq1 Eq2 Eq3 Euf Ebr Esy Ebq Ebp Evc Evs Ebs;
        split; [cbn [cons_queue_ok]; split; [exact Eq2|split; [exact Eq3|exists grp1; repeat split; assumption]]|split; [intros x Hin; rewrite Euf in Hin; exact (Hcuf x Hin)|]].
        eapply cons_priv_ok_frame with (st1 := st) (cpc := CArrPrev g); try exact Hc; try exact Evs; try exact Ebs;
          try (rewrite Ebr; reflexivity); try exact Ebq; try exact Ebp; try (exact (Evc c)); [exact Hcpr|left; exact Esy].
    - (* CArrPrev *)
      destruct Hcwf as [Hg Ehp]. injection Hpr as Ea Erest; subst a rest.
      assert (Hgpos : 0 < g) by (unfold has_prev_of in Ehp; apply andb_prop in Ehp as [E1 _]; apply negb_true_iff, Nat.eqb_neq in E1; lia).
      destruct (cons_after_prev_props rp P Hwf Hpok c g Hc Hg) as (A1 & A2 & A3 & A4 & Av).
      set (s_prev := (g - 1) mod pcr_R rp).
      assert (Hsp : s_prev < pcr_R rp) by (apply Nat.mod_upper_bound; lia).
      eapply cons_step_mbar_arrive with (c := c) (s := s_prev) (cpc' := cons_after_prev rp P c g);
        try eassumption; try (symmetry; exact A1); try (rewrite Ecpc; exact A4).
      + destruct Hcq as (Hps & Hpr0 & grp1 & Hq1 & Hs1 & Hr1).
        unfold cons_after_prev; destruct (pcp_drain P g) eqn:Edr;
          [cbn [cons_queue_ok]; split; [exact Hps|split; [exact Hpr0|exists grp1; repeat split; assumption]]|].
        assert (Hsg : S g < pcp_total P) by (destruct Hpok as [Hlast _]; destruct (Nat.eq_dec g (pcp_total P - 1)); [subst; rewrite Hlast in Edr by lia; discriminate|lia]).
        unfold cons_chunk_start; rewrite (proj2 (Nat.ltb_lt (S g) (pcp_total P)) Hsg); cbn [cons_queue_ok].
        unfold has_prev_of; cbn [Nat.eqb negb andb]; replace (S g - 1) with g by lia; rewrite Edr; cbn [negb].
        split; [exact Hps|split; [exact Hpr0|exists grp1; repeat split; assumption]].
      + intros x Hin; exfalso; exact (Hcuf x Hin).
      + destruct Hcpr as (Hv & Hb & Hbr_c);
        unfold cons_after_prev in Av |- *; destruct (pcp_drain P g); [|unfold cons_chunk_start, cons_tail_start; destruct (S g <? pcp_total P); [|destruct (pcr_trailing_bar rp)]];
        (split; [|split; [exact Hb|exact Hbr_c]];
         unfold cons_vote_ok in Hv |- *; case_eq (pcr_vote_slot rp c); [intros vs Ev|intros _; exact I]; rewrite Ev in Hv;
         eapply (cons_vote_idle_mono rp P Hwf); [|exact Hv]; cbn [c_vote_next_g] in *; lia).
      + rewrite Ecpc; cbn [c_pass_of c_arr_of].
        rewrite rev_of_succ, rev_of_prev by assumption.
        rewrite (proj2 (Nat.eqb_neq s_prev (g mod pcr_R rp)) (prev_stage_neq (pcr_R rp) g HR Hgpos)), rev_of_at by exact HR; reflexivity.
      + rewrite (proj1 (A3 s_prev)), Ecpc; reflexivity.
      + rewrite (proj2 (A3 s_prev)), Ecpc; cbn [c_arr_of]; unfold s_prev; rewrite rev_of_prev, rev_of_at by lia; reflexivity.
      + intros s0 Hs0 Hne0; destruct (A3 s0) as [-> ->]; rewrite Ecpc; cbn [c_pass_of c_arr_of]; split; [reflexivity|].
        pose proof (rev_of_succ (pcr_R rp) (g - 1) s0 HR Hs0) as Hsuc.
        replace (S (g - 1)) with g in Hsuc by lia.
        rewrite Hsuc, (proj2 (Nat.eqb_neq s0 ((g - 1) mod pcr_R rp)) Hne0); reflexivity.
    - (* CWaitDrain *)
      destruct Hcwf as [Hg Hdr]. injection Hpr as Ea Erest; subst a rest.
      destruct Hcq as (Hps & Hpr0 & grp1 & Hq_eq & Hs1 & Hr1).
      eapply cons_step_wgmma_wait with (c := c) (keep := 0) (s_ret := g mod pcr_R rp)
        (grp_ret := grp1) (kept_q := []) (cpc' := CArrDrain g); try eassumption; try (apply Nat.mod_upper_bound; lia);
        try reflexivity; try (split; assumption); try (rewrite Ecpc; reflexivity).
      + rewrite Ecpc; cbn [c_arr_of c_pass_of]; rewrite rev_of_succ by (try apply Nat.mod_upper_bound; lia); rewrite Nat.eqb_refl; lia.
      + intros s0; rewrite Ecpc; cbn; split; reflexivity.
      + intros st' Eq1 Eq2 Eq3 Euf Ebr Esy Ebq Ebp Evc Evs Ebs;
        split; [cbn [cons_queue_ok]; repeat split; assumption|split; [intros x Hin; rewrite Euf in Hin; exact (Hcuf x Hin)|]].
        eapply cons_priv_ok_frame with (st1 := st) (cpc := CArrDrain g); try exact Hc; try exact Evs; try exact Ebs;
          try (rewrite Ebr; reflexivity); try exact Ebq; try exact Ebp; try (exact (Evc c)); [exact Hcpr|left; exact Esy].
    - (* CArrDrain *)
      destruct Hcwf as [Hg Hdr]. injection Hpr as Ea Erest; subst a rest.
      destruct Hpok as (_ & _ & _ & Hco & _); destruct (Hco c g Hc Hg) as (_ & _ & _ & _ & Hepi_if); rewrite Hdr in Hepi_if; destruct Hepi_if as [Hepi_ok Hepi_vc].
      destruct (cons_epi_items_pc_props rp P Hwf Hpok c g (pcc_epi (pcp_cons P c g)) Hc Hg Hdr Hepi_ok Hepi_vc (fun vs gen Hin => Hin))
        as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
      set (s := g mod pcr_R rp). assert (Hs : s < pcr_R rp) by (apply Nat.mod_upper_bound; lia).
      eapply cons_step_mbar_arrive with (c := c) (s := s) (cpc' := cons_epi_items_pc rp P c g (pcc_epi (pcp_cons P c g)));
        try eassumption; try (symmetry; exact E1); try (rewrite Ecpc; exact E4).
      + destruct Hcq as (H1 & H2 & H3); exact (E5 st H1 H2 H3).
      + exact (E6 st Hcuf).
      + destruct Hcpr as (Hv & (Qb1 & Qb2 & Hbi) & Hbr_c).
        eapply E7 with (ng := g); [destruct (existsb epi_has_vote_item _); lia| |exact Qb1|exact Qb2|exact Hbi|exact Hbr_c].
        intros vs Ev; unfold cons_vote_ok in Hv; rewrite Ev in Hv; exact Hv.
      + rewrite Ecpc; cbn [c_pass_of c_arr_of]; rewrite rev_of_succ by assumption; unfold s; rewrite Nat.eqb_refl; reflexivity.
      + rewrite (proj1 (E3 s)), Ecpc; reflexivity.
      + rewrite (proj2 (E3 s)), Ecpc; cbn [c_arr_of]; rewrite rev_of_succ by assumption; unfold s; rewrite Nat.eqb_refl; reflexivity.
      + intros s0 Hs0 Hne0; destruct (E3 s0) as [-> ->]; rewrite Ecpc; cbn [c_pass_of c_arr_of]; split; [reflexivity|].
        rewrite rev_of_succ by assumption; rewrite (proj2 (Nat.eqb_neq s0 (g mod pcr_R rp)) Hne0); reflexivity.
    - (* CEpi g epc erest *)
      destruct Hcwf as (Hg & Hdr & Hepwf & Hrest_ok & Hvc_rest & Hv0_in & Hvr_in).
      destruct epc as [rem|vs gen stg|done_s rem_sc cur_s rem_w post_sc|sls stg post_sc|sb rem_sc rds mid_sc post_sc|sb rds mid_sc post_sc|sb cur_sc rem_rds mid_sc post_sc|sb rem_sc post_sc|sb post_sc];
        cbn [epi_pc_acts epi_pc_wf epi_pc_has_vote] in Hpr, Hepwf, Hvc_rest, Hv0_in.
      + (* EpSc rem *)
        destruct Hepwf as [Hne Hsc]. destruct rem as [|a1 rem]; [congruence|].
        cbn [forallb app] in Hsc, Hpr; apply andb_prop in Hsc as [Ha Hrem].
        injection Hpr as Ea Erest; subst a1 rest.
        destruct rem as [|a2 rem'].
        * destruct (cons_epi_items_pc_props rp P Hwf Hpok c g erest Hc Hg Hdr Hrest_ok ltac:(lia) Hvr_in)
            as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
          eapply main_inv_step_sc_cons with (c := c) (cpc' := cons_epi_items_pc rp P c g erest); try eassumption;
            try (symmetry; exact E1); try (rewrite Ecpc; exact E4); try (intros s; rewrite Ecpc; exact (E3 s)).
          -- intros rg _; destruct Hcq as (_ & H2 & H3); apply reg_in_flight_nil; assumption.
          -- intros st' Esl Ebr Esy Euf Evc Eq1 Eq2 Eq3 Ebq Ebp _; destruct Hcq as (H1 & H2 & H3);
             split; [apply E5; congruence|split; [apply E6; intros x Hin; rewrite Euf in Hin; exact (Hcuf x Hin)|]].
             destruct Hcpr as (Hv & (Qb1 & Qb2 & Hbi) & Hbr_c).
             eapply E7 with (ng := if existsb epi_has_vote_item erest then g else S g);
               [lia| |rewrite Ebq; exact Qb1|rewrite Ebp; exact Qb2| |intro Hne0; rewrite Ebr; exact (Hbr_c Hne0)].
             ++ intros vs Ev; unfold cons_vote_ok in Hv; rewrite Ev in Hv; cbn [c_vote_next_g] in Hv;
                unfold cons_vote_idle in Hv |- *; rewrite Esl, Esy; exact Hv.
             ++ intros x Hx; destruct (Hbi x Hx) as (O & Px & W & R); unfold bulk_slot_idle; rewrite Esl;
                split; [exact O|split; [exact Px|split; [destruct (sl_writer (es_slots st x)) as [[wr we]|]; [destruct W; split; [assumption|rewrite Evc; assumption]|exact I]|intros rr re Hin; destruct (R rr re Hin); split; [assumption|rewrite Evc; assumption]]]].
        * eapply main_inv_step_sc_cons with (c := c) (cpc' := CEpi g (EpSc (a2 :: rem')) erest); try eassumption;
            try (cbn [cons_pc_prog epi_pc_acts app]; reflexivity);
            try (rewrite Ecpc; reflexivity); try (intros s; rewrite Ecpc; split; reflexivity).
          -- intros rg _; destruct Hcq as (_ & H2 & H3); apply reg_in_flight_nil; assumption.
          -- cbn [cons_pc_wf epi_pc_wf epi_pc_has_vote]; repeat split; try assumption; try (intro; discriminate); try (intros vs0 gen0 H; discriminate).
          -- intros st' Esl Ebr Esy Euf Evc Eq1 Eq2 Eq3 Ebq Ebp _;
             split; [cbn [cons_queue_ok]; rewrite Eq1, Eq2, Eq3; exact Hcq|split; [intros x Hin; rewrite Euf in Hin; exact (Hcuf x Hin)|]].
             eapply cons_priv_ok_frame with (st1 := st) (cpc := CEpi g (EpSc (a2 :: rem')) erest); try exact Hc;
               try (intros; rewrite Esl; reflexivity); try (rewrite Ebr; reflexivity); try exact Ebq; try exact Ebp;
               try (rewrite Evc; lia); [exact Hcpr|left; exact Esy].
      + (* EpVote vs gen stg *)
        destruct stg as [|[|[|[|stg']]]]; cbn [app] in Hpr;
          try (injection Hpr as Ea _; subst a; discriminate); try lia.
        * (* stg = 0: ActVoteStore c vs 4 gen false *)
          destruct Hepwf as [Evs _]. injection Hpr as Ea Erest; subst a rest.
          destruct (pcr_Hvote_ok rp Hwf c vs Hc Evs) as (Hv_lt & Hv_nstg & Hv_noth & Hv_nbulk).
          assert (Hawf : act_wf st (ActVoteStore c vs 4 gen false) = true).
          { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, slot_ok, pc_threads; rewrite Hnr, Hns, Hth, layout_ok_pc by exact Hwf;
            rewrite (proj2 (Nat.ltb_lt c (n_roles rp)) Hcr), (proj2 (Nat.ltb_lt vs (pcr_n_slots rp)) Hv_lt);
            unfold pc_threads; rewrite (proj2 (Nat.ltb_lt c (pcr_n_cons rp)) Hc); reflexivity. }
          destruct Hcpr as (Hv & Hb & Hbr_c).
          unfold cons_vote_ok in Hv; rewrite Evs in Hv; cbn [c_vote_next_g] in Hv.
          destruct Hv as (Hw_none & Hr_nil & Hp_none & How_v).
          assert (Hvok : exists rds, vote_store_ok (es_syncs st) c gen (es_slots st vs) = Some rds /\
            forallb (fun '(rr, k) => (rr =? c) && (k <=? length (es_syncs st))) rds = true).
          { unfold vote_store_ok; rewrite Hw_none, Hr_nil.
            destruct (sl_owner (es_slots st vs)) as [|?|? ?|?|?|fb]; try contradiction.
            - exists []; split; reflexivity.
            - destruct How_v as (Frole & Fgen & Fsync).
              exists (fb_readers fb); split.
              + rewrite Frole, Nat.eqb_refl, (proj2 (Nat.ltb_lt (fb_gen fb) gen) (Fgen g gen ltac:(lia) Hg (Hv0_in vs gen eq_refl))); cbn [andb].
                assert (Hfs : forallb (fun '(rr, k) => synced_since (es_syncs st) k rr c) (fb_readers fb) = true).
                { rewrite forallb_forall in Fsync |- *; intros [rr k] Hin; specialize (Fsync (rr, k) Hin); cbv beta iota in Fsync |- *;
                  apply andb_prop in Fsync as [_ Hs0]; exact Hs0. }
                rewrite Hfs; reflexivity.
              + rewrite forallb_forall in Fsync |- *; intros [rr k] Hin; specialize (Fsync (rr, k) Hin); cbv beta iota in Fsync |- *;
                apply andb_prop in Fsync as [Hs0 _]; exact Hs0. }
          destruct Hvok as (rds & Evok & Hrds_ok).
          split; [unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; rewrite Evok; discriminate|].
          intros st' Hst'; rewrite epoch_step_unfold_wf in Hst' by exact Hawf; cbn [epoch_step_core] in Hst'; rewrite Evok in Hst'; injection Hst' as <-.
          set (fb1 := mk_flag_bank c gen (length (es_syncs st)) rds).
          set (st1 := upd_slot st vs (flag_slot fb1)).
          set (cpcs' := fun c0 => if c0 =? c then CEpi g (EpVote vs gen 1) erest else cpcs c0).
          assert (Hsl_oth : forall x, x <> vs -> es_slots st1 x = es_slots st x)
            by (intros x Hx; unfold st1; cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq x vs) Hx); reflexivity).
          match goal with |- main_inv rp P ?S ?P0 => change (main_inv rp P st1 P0) end.
          unfold main_inv.
          split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
          split; [exact Hpbr|].
          split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r c); [lia|apply Hhi; exact Hr]|].
          split; [exact Hpq|split; [exact Hmn|]].
          exists ppc, cpcs'.
          split; [intros s0 x Hs0 Hx Hpx; rewrite Hsl_oth in Hpx by (intro E; subst x; exact (Hv_nstg s0 Hs0 Hx)); exact (Hng s0 x Hs0 Hx Hpx)|].
          split; [exact Huf|].
          split; [unfold set_prog; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpp|].
          split; [exact Hpwf|].
          split.
          { intros c0 Hc0; unfold set_prog, cpcs'; destruct (Nat.eqb_spec c0 c) as [->|Hne].
            - split; [reflexivity|].
              split; [cbn [cons_pc_wf epi_pc_wf epi_pc_has_vote]; repeat split; try assumption; [lia|intros vs0 gen0 H; discriminate]|].
              split; [exact Hcq|split; [exact Hcuf|]].
              split; [|split; [|exact Hbr_c]].
              + unfold cons_vote_ok; rewrite Evs; unfold st1; cbn [es_slots upd_slot]; rewrite Nat.eqb_refl; cbn [flag_slot sl_writer sl_readers sl_proxy sl_owner].
                split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]].
                exists fb1; unfold fb1, st1; cbn [fb_role fb_gen fb_stamp fb_readers es_syncs upd_slot];
                split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [lia|split; [|exact Hrds_ok]]]]].
                intros g' gen' Hg' Hlt' Hin'.
                destruct Hpok as (_ & _ & _ & _ & Hvmono & _).
                exact (Hvmono c g g' vs gen gen' Hc ltac:(lia) Hlt' (Hv0_in vs gen eq_refl) Hin').
              + destruct Hb as (Qb1 & Qb2 & Hbi); cbn [cons_bulk_ok]; split; [exact Qb1|split; [exact Qb2|]].
                intros x Hx; assert (Hne_x : x <> vs) by (intro E; subst x; exact (Hv_nbulk c Hc Hx)).
                destruct (Hbi x Hx) as (O & Px & W & R); unfold bulk_slot_idle; rewrite (Hsl_oth x Hne_x); split; [exact O|split; [exact Px|split; [exact W|exact R]]].
            - destruct (Hcs c0 Hc0) as (Hp0 & Hwf0 & Hq0 & Huf0 & Hpr0).
              split; [exact Hp0|split; [exact Hwf0|split; [exact Hq0|split; [exact Huf0|]]]].
              eapply cons_priv_ok_frame with (st1 := st); try exact Hpr0; try exact Hc0; try reflexivity; try lia; [| |left; reflexivity].
              + intros vs0 Ev0; apply Hsl_oth; intro E; subst vs0; exact (Hv_noth c0 Hc0 Hne Ev0).
              + intros x Hx; apply Hsl_oth; intro E; subst x; exact (Hv_nbulk c0 Hc0 Hx). }
          split; [intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [cbn; pose proof (Htp c Hc); rewrite Ecpc in H; exact H|apply Htp; exact Hc0]|].
          intros s0 Hs0; eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
            try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0); try reflexivity; try (intros; reflexivity); try (intros; lia);
            try (intros H; exact H); try (intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
          -- intros x Hx; apply Hsl_oth; intro E; subst x; exact (Hv_nstg s0 Hs0 Hx).
          -- intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
          -- intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
          -- destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
        * (* stg = 2: ActVoteRead c vs 4 gen *)
          destruct Hepwf as [Evs _]. injection Hpr as Ea Erest; subst a rest.
          destruct (pcr_Hvote_ok rp Hwf c vs Hc Evs) as (Hv_lt & Hv_nstg & Hv_noth & Hv_nbulk).
          assert (Hawf : act_wf st (ActVoteRead c vs 4 gen) = true).
          { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, slot_ok; rewrite Hnr, Hns, Hth, layout_ok_pc by exact Hwf;
            rewrite (proj2 (Nat.ltb_lt c (n_roles rp)) Hcr), (proj2 (Nat.ltb_lt vs (pcr_n_slots rp)) Hv_lt); reflexivity. }
          destruct Hcpr as (Hv & Hb & Hbr_c).
          unfold cons_vote_ok in Hv; rewrite Evs in Hv.
          destruct Hv as (_ & Hw_none & Hr_nil & Hp_none & fb & How_fb & Frole & Fgen & Fstamp & Fsync & Fnext & Frds).
          assert (Hrd_cond : (es_role_threads st (fb_role fb) =? 4 * 32) && (fb_gen fb =? gen) &&
                             synced_since (es_syncs st) (fb_stamp fb) (fb_role fb) c = true).
          { rewrite Hth, Frole, Fgen, Fsync, Nat.eqb_refl; unfold pc_threads; rewrite (proj2 (Nat.ltb_lt c (pcr_n_cons rp)) Hc); reflexivity. }
          split; [unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; rewrite How_fb, Hrd_cond; discriminate|].
          intros st' Hst'; rewrite epoch_step_unfold_wf in Hst' by exact Hawf; cbn [epoch_step_core] in Hst'; rewrite How_fb, Hrd_cond in Hst'; injection Hst' as <-.
          set (fb1 := mk_flag_bank (fb_role fb) (fb_gen fb) (fb_stamp fb) ((c, length (es_syncs st)) :: fb_readers fb)).
          set (st1 := upd_slot st vs (flag_slot fb1)).
          set (cpcs' := fun c0 => if c0 =? c then CEpi g (EpVote vs gen 3) erest else cpcs c0).
          assert (Hsl_oth : forall x, x <> vs -> es_slots st1 x = es_slots st x)
            by (intros x Hx; unfold st1; cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq x vs) Hx); reflexivity).
          match goal with |- main_inv rp P ?S ?P0 => change (main_inv rp P st1 P0) end.
          unfold main_inv.
          split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
          split; [exact Hpbr|].
          split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r c); [lia|apply Hhi; exact Hr]|].
          split; [exact Hpq|split; [exact Hmn|]].
          exists ppc, cpcs'.
          split; [intros s0 x Hs0 Hx Hpx; rewrite Hsl_oth in Hpx by (intro E; subst x; exact (Hv_nstg s0 Hs0 Hx)); exact (Hng s0 x Hs0 Hx Hpx)|].
          split; [exact Huf|].
          split; [unfold set_prog; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpp|].
          split; [exact Hpwf|].
          split.
          { intros c0 Hc0; unfold set_prog, cpcs'; destruct (Nat.eqb_spec c0 c) as [->|Hne].
            - split; [reflexivity|].
              split; [cbn [cons_pc_wf epi_pc_wf epi_pc_has_vote]; repeat split; try assumption; [lia|intros vs0 gen0 H; discriminate]|].
              split; [exact Hcq|split; [exact Hcuf|]].
              split; [|split; [|exact Hbr_c]].
              + unfold cons_vote_ok; rewrite Evs; unfold st1; cbn [es_slots upd_slot]; rewrite Nat.eqb_refl; cbn [flag_slot sl_writer sl_readers sl_proxy sl_owner].
                split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]].
                exists fb1; unfold fb1, st1; cbn [fb_role fb_gen fb_stamp fb_readers es_syncs upd_slot]; split; [reflexivity|split; [exact Frole|split; [exact Fgen|split; [exact Fnext|]]]].
                cbn [forallb]; rewrite Nat.eqb_refl, (proj2 (Nat.leb_le _ _) (Nat.le_refl _)); exact Frds.
              + destruct Hb as (Qb1 & Qb2 & Hbi); cbn [cons_bulk_ok]; split; [exact Qb1|split; [exact Qb2|]].
                intros x Hx; assert (Hne_x : x <> vs) by (intro E; subst x; exact (Hv_nbulk c Hc Hx)).
                destruct (Hbi x Hx) as (O & Px & W & R); unfold bulk_slot_idle; rewrite (Hsl_oth x Hne_x); split; [exact O|split; [exact Px|split; [exact W|exact R]]].
            - destruct (Hcs c0 Hc0) as (Hp0 & Hwf0 & Hq0 & Huf0 & Hpr0).
              split; [exact Hp0|split; [exact Hwf0|split; [exact Hq0|split; [exact Huf0|]]]].
              eapply cons_priv_ok_frame with (st1 := st); try exact Hpr0; try exact Hc0; try reflexivity; try lia; [| |left; reflexivity].
              + intros vs0 Ev0; apply Hsl_oth; intro E; subst vs0; exact (Hv_noth c0 Hc0 Hne Ev0).
              + intros x Hx; apply Hsl_oth; intro E; subst x; exact (Hv_nbulk c0 Hc0 Hx). }
          split; [intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [cbn; pose proof (Htp c Hc); rewrite Ecpc in H; exact H|apply Htp; exact Hc0]|].
          intros s0 Hs0; eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
            try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0); try reflexivity; try (intros; reflexivity); try (intros; lia);
            try (intros H; exact H); try (intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
          -- intros x Hx; apply Hsl_oth; intro E; subst x; exact (Hv_nstg s0 Hs0 Hx).
          -- intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
          -- intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
          -- destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
      + (* EpBulkWr done_s rem_sc cur_s rem_w post_sc *)
        destruct Hepwf as (Hnd_all & Hin_all & Hsc_rem & Hrw_sc & Hpsc).
        destruct rem_sc as [|a1 rem_sc']; cbn [app] in Hpr.
        * (* ActGenericWrite c cur_s *)
          injection Hpr as Ea Erest; subst a rest.
          assert (Hcur_in : In cur_s (pcr_bulk_slots rp c)).
          { rewrite Forall_forall in Hin_all; apply Hin_all; apply in_or_app; right; left; reflexivity. }
          assert (Hcur_nd : ~ In cur_s done_s).
          { intro Hin; clear - Hnd_all Hin; induction done_s as [|h t IH]; [contradiction|];
            inversion Hnd_all as [|? ? Hni Hnd']; subst; destruct Hin as [<-|Hin];
            [apply Hni, in_or_app; right; left; reflexivity|exact (IH Hnd' Hin)]. }
          destruct (pcr_Hbulk_ok rp Hwf c Hc) as (_ & Hbd_b & Hdisj_b).
          assert (Hcur_lt : cur_s < pcr_n_slots rp) by (rewrite Forall_forall in Hbd_b; exact (Hbd_b cur_s Hcur_in)).
          assert (Hawf : act_wf st (ActGenericWrite c cur_s) = true).
          { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, slot_ok; rewrite Hnr, Hns, Hth, layout_ok_pc by exact Hwf;
            rewrite (proj2 (Nat.ltb_lt c (n_roles rp)) Hcr), (proj2 (Nat.ltb_lt cur_s (pcr_n_slots rp)) Hcur_lt); reflexivity. }
          destruct Hcpr as (Hv & (Qb1 & Qb2 & Hbi) & Hbr_c).
          pose proof (Hbi cur_s Hcur_in) as Hcur_st.
          assert (Hnb : nat_in_list cur_s done_s = false)
            by (destruct (nat_in_list cur_s done_s) eqn:E; [apply nat_in_list_true_iff in E; contradiction|reflexivity]).
          rewrite Hnb in Hcur_st; destruct Hcur_st as (Ho_cur & Hp_cur & Hw_cur & Hr_cur).
          assert (Hwr_ok : slot_writable_by (rs_vc (es_roles st c)) (es_slots st cur_s) = true).
          { unfold slot_writable_by; rewrite Ho_cur; cbn [andb].
            apply andb_true_iff; split.
            - unfold slot_writer_happens_before; destruct (sl_writer (es_slots st cur_s)) as [[wr we]|]; [|reflexivity].
              destruct Hw_cur as [-> Hwe]; apply vc_happens_after_iff; exact Hwe.
            - unfold slot_readers_happen_before; apply forallb_forall; intros [rr re] Hin;
              destruct (Hr_cur rr re Hin) as [-> Hre]; apply vc_happens_after_iff; exact Hre. }
          split; [unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; rewrite Hwr_ok; discriminate|].
          intros st' Hst'; rewrite epoch_step_unfold_wf in Hst' by exact Hawf; cbn [epoch_step_core] in Hst'; rewrite Hwr_ok in Hst'; injection Hst' as <-.
          set (vc' := vc_inc c (rs_vc (es_roles st c))).
          set (st1 := upd_slot (upd_role st c (set_role_vc (es_roles st c) vc')) cur_s (mk_slot_record (Some (c, vc' c)) [] VisGeneric OwnerNone)).
          assert (Hvc_mono : forall r q0, rs_vc (es_roles st r) q0 <= rs_vc (es_roles st1 r) q0).
          { intros r q0; unfold st1; cbn [es_roles upd_slot upd_role]; destruct (Nat.eqb_spec r c) as [->|]; [apply vc_inc_ge|lia]. }
          assert (Hsl_oth : forall x, x <> cur_s -> es_slots st1 x = es_slots st x)
            by (intros x Hx; unfold st1; cbn [es_slots upd_slot upd_role]; rewrite (proj2 (Nat.eqb_neq x cur_s) Hx); reflexivity).
          assert (Hnd_next : NoDup ((done_s ++ [cur_s]) ++ map snd rem_w))
            by (rewrite <- app_assoc; exact Hnd_all).
          assert (Hin_next : Forall (fun x => In x (pcr_bulk_slots rp c)) ((done_s ++ [cur_s]) ++ map snd rem_w))
            by (rewrite <- app_assoc; exact Hin_all).
          assert (Hcur_wr1 : bulk_slot_written st1 c cur_s VisGeneric OwnerNone).
          { unfold bulk_slot_written, st1; cbn [es_slots es_roles upd_slot upd_role]; rewrite !Nat.eqb_refl; cbn [sl_owner sl_proxy sl_writer sl_readers rs_vc set_role_vc];
            split; [reflexivity|split; [reflexivity|split; [exists (vc' c); split; [reflexivity|lia]|reflexivity]]]. }
          assert (Hds1_ok : forall x, In x (pcr_bulk_slots rp c) ->
            if nat_in_list x (done_s ++ [cur_s]) then bulk_slot_written st1 c x VisGeneric OwnerNone else bulk_slot_idle st1 c x).
          { intros x Hx; destruct (Nat.eq_dec x cur_s) as [->|Hne].
            - rewrite (proj2 (nat_in_list_true_iff cur_s (done_s ++ [cur_s])) (in_or_app done_s [cur_s] cur_s (or_intror (or_introl eq_refl)))); exact Hcur_wr1.
            - assert (Heq_in : nat_in_list x (done_s ++ [cur_s]) = nat_in_list x done_s).
              { destruct (nat_in_list x (done_s ++ [cur_s])) eqn:E1; destruct (nat_in_list x done_s) eqn:E2; try reflexivity.
                - apply nat_in_list_true_iff in E1; apply in_app_or in E1 as [H1|[H1|[]]]; [apply nat_in_list_true_iff in H1; congruence|congruence].
                - apply nat_in_list_true_iff in E2; pose proof (proj2 (nat_in_list_true_iff x (done_s ++ [cur_s])) (in_or_app done_s [cur_s] x (or_introl E2))); congruence. }
              rewrite Heq_in; specialize (Hbi x Hx); destruct (nat_in_list x done_s).
              + destruct Hbi as (O & Px & [we [W Hwe]] & R); unfold bulk_slot_written; rewrite (Hsl_oth x Hne); repeat split; try assumption; exists we; split; [exact W|eapply Nat.le_trans; [exact Hwe|apply Hvc_mono]].
              + destruct Hbi as (O & Px & W & R); unfold bulk_slot_idle; rewrite (Hsl_oth x Hne); split; [exact O|split; [exact Px|split]].
                * destruct (sl_writer (es_slots st x)) as [[wr we]|]; [destruct W; split; [assumption|eapply Nat.le_trans; [eassumption|apply Hvc_mono]]|exact I].
                * intros rr re Hin; destruct (R rr re Hin); split; [assumption|eapply Nat.le_trans; [eassumption|apply Hvc_mono]]. }
          set (epc' := match rem_w with
                       | (rsc', cs') :: rem_w' => EpBulkWr (done_s ++ [cur_s]) rsc' cs' rem_w' post_sc
                       | [] => EpBulkSync (done_s ++ [cur_s]) 0 post_sc
                       end).
          set (cpcs' := fun c0 => if c0 =? c then CEpi g epc' erest else cpcs c0).
          assert (Hepc'_wf : cons_pc_wf rp P c (CEpi g epc' erest)).
          { unfold epc'; destruct rem_w as [|[rsc' cs'] rem_w']; cbn [cons_pc_wf epi_pc_wf epi_pc_has_vote].
            - cbn [map] in Hnd_next, Hin_next; rewrite app_nil_r in Hnd_next, Hin_next;
              repeat split; try assumption; [destruct done_s; intro; discriminate|lia|intros vs0 gen0 H; discriminate].
            - inversion Hrw_sc as [|? ? Hsc' Hrw']; subst; repeat split; try assumption; intros vs0 gen0 H; discriminate. }
          match goal with |- main_inv rp P ?S ?P0 => change (main_inv rp P st1 P0) end.
          unfold main_inv.
          split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
          split; [exact Hpbr|].
          split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r c); [lia|apply Hhi; exact Hr]|].
          split; [unfold st1; cbn [es_roles upd_slot upd_role]; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpq|].
          split; [exact Hmn|].
          exists ppc, cpcs'.
          split; [intros s0 x Hs0 Hx Hpx; rewrite Hsl_oth in Hpx by (intro E; subst x; exact (proj1 (Hdisj_b cur_s Hcur_in) s0 Hs0 Hx)); exact (Hng s0 x Hs0 Hx Hpx)|].
          split; [exact Huf|].
          split; [unfold set_prog; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpp|].
          split; [exact Hpwf|].
          split.
          { intros c0 Hc0; unfold set_prog, cpcs'; destruct (Nat.eqb_spec c0 c) as [->|Hne].
            - split; [unfold epc'; destruct rem_w as [|[rsc' cs'] rem_w']; cbn [cons_pc_prog epi_pc_acts flat_map map fst snd app]; repeat (rewrite <- ?app_assoc; cbn [app]); rewrite ?app_nil_r; reflexivity|split; [exact Hepc'_wf|]].
              split; [cbn [cons_queue_ok]; unfold st1; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; exact Hcq|split; [intros x Hin; exfalso; exact (Hcuf x Hin)|]].
              split; [|split; [|exact Hbr_c]].
              + unfold cons_vote_ok in Hv |- *; case_eq (pcr_vote_slot rp c); [intros vs Ev|intros _; exact I]; rewrite Ev in Hv.
                assert (Hne_vs : vs <> cur_s) by (intro E; subst vs; destruct (pcr_Hvote_ok rp Hwf c cur_s Hc Ev) as (_ & _ & _ & Hnb0); exact (Hnb0 c Hc Hcur_in)).
                assert (Hv_eq : c_vote_next_g P (CEpi g epc' erest) = if existsb epi_has_vote_item erest then g else S g)
                  by (unfold epc'; destruct rem_w as [|[? ?] ?]; reflexivity).
                unfold epc' in Hv_eq |- *; destruct rem_w as [|[? ?] ?]; unfold cons_vote_idle in Hv |- *; rewrite (Hsl_oth vs Hne_vs); exact Hv.
              + unfold epc'; destruct rem_w as [|[? ?] ?]; (cbn [cons_bulk_ok]; unfold st1; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl;
                  split; [exact Qb1|split; [exact Qb2|exact Hds1_ok]]).
            - destruct (Hcs c0 Hc0) as (Hp0 & Hwf0 & Hq0 & Huf0 & Hpr0).
              assert (Hrc0 : es_roles st1 c0 = es_roles st c0) by (unfold st1; cbn [es_roles upd_slot upd_role]; rewrite (proj2 (Nat.eqb_neq c0 c) Hne); reflexivity).
              split; [exact Hp0|split; [exact Hwf0|split; [destruct (cpcs c0); cbn [cons_queue_ok] in *; rewrite Hrc0; exact Hq0|split; [exact Huf0|]]]].
              eapply cons_priv_ok_frame with (st1 := st); try exact Hpr0; try exact Hc0; try reflexivity;
                try (rewrite Hrc0; reflexivity); try (rewrite Hrc0; lia); [| |left; reflexivity].
              + intros vs0 Ev0; apply Hsl_oth; intro E; subst vs0; destruct (pcr_Hvote_ok rp Hwf c0 cur_s Hc0 Ev0) as (_ & _ & _ & Hnb0); exact (Hnb0 c Hc Hcur_in).
              + intros x Hx; apply Hsl_oth; intro E; subst x; exact (proj2 (Hdisj_b cur_s Hcur_in) c0 Hc0 Hne Hx). }
          split; [intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [cbn; pose proof (Htp c Hc); rewrite Ecpc in H; exact H|apply Htp; exact Hc0]|].
          intros s0 Hs0; eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
            try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0); try reflexivity; try (intros; reflexivity);
            try (intros r q0 _; apply Hvc_mono); try (intros H; exact H);
            try (intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
          -- intros x Hx; apply Hsl_oth; intro E; subst x; exact (proj1 (Hdisj_b cur_s Hcur_in) s0 Hs0 Hx).
          -- intros c0 x _ _; unfold st1; cbn [es_roles upd_slot upd_role]; destruct (Nat.eqb_spec c0 c) as [->|]; reflexivity.
          -- intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
          -- intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
          -- destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
        * (* Scalar step in EpBulkWr *)
          cbn [forallb] in Hsc_rem; apply andb_prop in Hsc_rem as [Ha Hrem_sc'].
          injection Hpr as Ea Erest; subst a1 rest.
          eapply main_inv_step_sc_cons with (c := c) (cpc' := CEpi g (EpBulkWr done_s rem_sc' cur_s rem_w post_sc) erest); try eassumption;
            try (cbn [cons_pc_prog epi_pc_acts app]; reflexivity);
            try (rewrite Ecpc; reflexivity); try (intros s; rewrite Ecpc; split; reflexivity).
          -- intros rg _; destruct Hcq as (_ & H2 & H3); apply reg_in_flight_nil; assumption.
          -- cbn [cons_pc_wf epi_pc_wf epi_pc_has_vote]; repeat split; try assumption; intros vs0 gen0 H; discriminate.
          -- intros st' Esl Ebr Esy Euf Evc Eq1 Eq2 Eq3 Ebq Ebp _;
             split; [cbn [cons_queue_ok]; rewrite Eq1, Eq2, Eq3; exact Hcq|split; [intros x Hin; rewrite Euf in Hin; exact (Hcuf x Hin)|]].
             eapply cons_priv_ok_frame with (st1 := st) (cpc := CEpi g (EpBulkWr done_s rem_sc' cur_s rem_w post_sc) erest); try exact Hc;
               try (intros; rewrite Esl; reflexivity); try (rewrite Ebr; reflexivity); try exact Ebq; try exact Ebp;
               try (rewrite Evc; lia); [exact Hcpr|left; exact Esy].
      + (* EpBulkSync sls stg post_sc *)
        destruct Hepwf as (Hne_s & Hnd_s & Hin_s & Hstg_le & Hpsc).
        destruct stg as [|[|[|[|[|[|stg']]]]]]; cbn [app] in Hpr;
          try (injection Hpr as Ea _; subst a; discriminate); try lia.
        * (* stg = 0: ActFenceProxyAsync c false *)
          injection Hpr as Ea Erest; subst a rest.
          assert (Hawf : act_wf st (ActFenceProxyAsync c false) = true).
          { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok; rewrite Hnr, Hth, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hcr. }
          split; [unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; discriminate|].
          intros st' Hst'; rewrite epoch_step_unfold_wf in Hst' by exact Hawf; cbn [epoch_step_core] in Hst'; injection Hst' as <-.
          set (st1 := fold_left (fun acc s =>
            let sl := es_slots acc s in
            match sl_proxy sl, sl_writer sl with
            | VisGeneric, Some (wr, we) =>
                if Nat.eqb wr c && vc_happens_after (rs_vc (es_roles st c)) wr we then
                  upd_slot acc s (mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl))
                else acc
            | _, _ => acc
            end) (seq 0 (es_n_slots st)) st).
          destruct (fold_fence_proxy_meta_gen c (rs_vc (es_roles st c)) (seq 0 (es_n_slots st)) st)
            as (Mnr & Mns & Mth & Mro & Mmb & Mmi & Mbr & Msy & Muf).
          fold st1 in Mnr, Mns, Mth, Mro, Mmb, Mmi, Mbr, Msy, Muf.
          destruct (cons_fence_proxy_slots_eq st ppc cpcs c Hc Hns Hng Hst
                      (fun c0 Hc0 => proj2 (proj2 (proj2 (proj2 (Hcs c0 Hc0)))))) as (Fstg & Fv & Fbo & Fbc).
          fold st1 in Fstg, Fv, Fbo, Fbc.
          set (st2 := set_unfenced st1 (unfenced_clear c (es_unfenced st))).
          set (cpcs' := fun c0 => if c0 =? c then CEpi g (EpBulkSync sls 1 post_sc) erest else cpcs c0).
          change (main_inv rp P st2 (set_prog p c (cons_pc_prog rp P c (CEpi g (EpBulkSync sls 1 post_sc) erest)))).
          unfold main_inv.
          split; [unfold st2; cbn; rewrite Mnr; exact Hnr|split; [unfold st2; cbn; rewrite Mns; exact Hns|split; [unfold st2; cbn; rewrite Mth; exact Hth|split; [unfold st2; cbn; rewrite Mbr; exact Hbr|]]]].
          split; [intro Ec; unfold st2; cbn; rewrite Mbr; exact (Hpbr Ec)|].
          split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r c); [lia|apply Hhi; exact Hr]|].
          split; [unfold st2; cbn; rewrite Mro; exact Hpq|].
          split; [intros m Hm; unfold st2; cbn; rewrite Mmb; exact (Hmn m Hm)|].
          exists ppc, cpcs'.
          split; [intros s0 x Hs0 Hx Hpx; unfold st2 in Hpx; cbn in Hpx; rewrite (Fstg s0 x Hs0 Hx) in Hpx; exact (Hng s0 x Hs0 Hx Hpx)|].
          split; [intros r x Hin; unfold st2 in Hin; cbn in Hin; apply unfenced_clear_in in Hin as [Hin _]; exact (Huf r x Hin)|].
          split; [unfold set_prog; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpp|].
          split; [exact Hpwf|].
          split.
          { intros c0 Hc0; unfold set_prog, cpcs'; destruct (Nat.eqb_spec c0 c) as [->|Hne].
            - split; [reflexivity|].
              split; [cbn [cons_pc_wf epi_pc_wf epi_pc_has_vote]; repeat split; try assumption; [lia|intros vs0 gen0 H; discriminate]|].
              split; [cbn [cons_queue_ok]; unfold st2; cbn; rewrite Mro; exact Hcq|].
              split; [intros x Hin; unfold st2 in Hin; cbn in Hin; apply unfenced_clear_in in Hin as [_ Hne]; congruence|].
              destruct Hcpr as (Hv & (Qb1 & Qb2 & Hbi) & Hbr_c).
              split; [|split; [|intro Hne0; unfold st2; cbn; rewrite Mbr; exact (Hbr_c Hne0)]].
              + unfold cons_vote_ok in Hv |- *; case_eq (pcr_vote_slot rp c); [intros vs Ev|intros _; exact I]; rewrite Ev in Hv;
                unfold cons_vote_idle in Hv |- *; unfold st2; cbn; rewrite (Fv c vs Hc Ev), Msy; exact Hv.
              + cbn [cons_bulk_ok]; unfold st2; cbn; rewrite Mro; split; [exact Qb1|split; [exact Qb2|]].
                intros x Hx; specialize (Hbi x Hx); destruct (nat_in_list x sls).
                * unfold st2; exact (proj1 (proj2 (Fbc x Hx)) Hbi).
                * destruct Hbi as (O & Px & W & R); unfold bulk_slot_idle, st2; cbn [es_slots es_roles set_unfenced]; rewrite (proj1 (Fbc x Hx) Px), Mro; split; [exact O|split; [exact Px|split; [exact W|exact R]]].
            - destruct (Hcs c0 Hc0) as (Hp0 & Hwf0 & Hq0 & Huf0 & Hpr0);
              split; [exact Hp0|split; [exact Hwf0|split; [destruct (cpcs c0); cbn [cons_queue_ok] in *; unfold st2; cbn; rewrite Mro; exact Hq0|]]].
              split; [intros x Hin; unfold st2 in Hin; cbn in Hin; apply unfenced_clear_in in Hin as [Hin _]; exact (Huf0 x Hin)|].
              eapply cons_priv_ok_frame with (st1 := st); try exact Hpr0; try exact Hc0;
                try (intros vs Ev; unfold st2; cbn; exact (Fv c0 vs Hc0 Ev));
                try (intros x Hx; unfold st2; cbn; exact (Fbo c0 x Hc0 Hne Hx));
                try (unfold st2; cbn; rewrite Mbr; reflexivity);
                try (unfold st2; cbn; rewrite Mro; reflexivity);
                try (unfold st2; cbn; rewrite Mro; lia); left; unfold st2; cbn; exact Msy. }
          split; [intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [cbn; pose proof (Htp c Hc); rewrite Ecpc in H; exact H|apply Htp; exact Hc0]|].
          intros s0 Hs0; eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
            try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0);
            try (intros; unfold st2; cbn; rewrite Mmb; reflexivity);
            try (intros x Hx; unfold st2; cbn; exact (Fstg s0 x Hs0 Hx));
            try (intros c0 x _ _; unfold st2; cbn; rewrite Mro; reflexivity);
            try (intros r q0 _; unfold st2; cbn; rewrite Mro; lia);
            try reflexivity; try (intros H; exact H);
            try (intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
          -- intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
          -- intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
          -- destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
        * (* stg = 2: ActBulkStoreIssue c sls *)
          injection Hpr as Ea Erest; subst a rest.
          destruct (pcr_Hbulk_ok rp Hwf c Hc) as (_ & Hbd_b & Hdisj_b).
          assert (Hawf : act_wf st (ActBulkStoreIssue c sls) = true).
          { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, slot_ok; rewrite Hnr, Hns, Hth, layout_ok_pc by exact Hwf;
            rewrite (proj2 (Nat.ltb_lt c (n_roles rp)) Hcr); cbn [andb];
            apply forallb_forall; intros x Hx; apply Nat.ltb_lt; rewrite Forall_forall in Hin_s, Hbd_b; exact (Hbd_b x (Hin_s x Hx)). }
          destruct Hcpr as (Hv & (Qb1 & Qb2 & Hbi) & Hbr_c).
          assert (Hbs_ok : forallb (fun s => proxy_async_ok (sl_proxy (es_slots st s)) &&
                             slot_owner_allows_bulk_store c (sl_owner (es_slots st s)) &&
                             slot_has_visible_writer (rs_vc (es_roles st c)) (es_slots st s)) sls = true).
          { apply forallb_forall; intros x Hx; rewrite Forall_forall in Hin_s; specialize (Hbi x (Hin_s x Hx));
            rewrite (proj2 (nat_in_list_true_iff x sls) Hx) in Hbi;
            destruct Hbi as (Ho & Hp & [we [Ew Hwe]] & _); rewrite Ho, Hp; cbn [proxy_async_ok slot_owner_allows_bulk_store andb];
            unfold slot_has_visible_writer; rewrite Ew; apply vc_happens_after_iff; exact Hwe. }
          split; [unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; rewrite Hbs_ok; discriminate|].
          intros st' Hst'; rewrite epoch_step_unfold_wf in Hst' by exact Hawf; cbn [epoch_step_core] in Hst'; rewrite Hbs_ok in Hst'; injection Hst' as <-.
          set (rs := es_roles st c).
          set (rs' := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs)
                        (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs)
                        (rs_bulk_queue rs) (sls ++ rs_bulk_pending rs)).
          set (st1 := upd_role st c rs').
          set (st2 := fold_left (fun acc s => let sl := es_slots acc s in upd_slot acc s (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (OwnerBulkStore c))) sls st1).
          destruct (fold_bulk_issue_meta c sls st1) as (Mnr & Mns & Mth & Mro & Mmb & Mmi & Mbr & Msy & Muf).
          fold st2 in Mnr, Mns, Mth, Mro, Mmb, Mmi, Mbr, Msy, Muf.
          assert (Hsl2 : forall x, es_slots st2 x =
            if nat_in_list x sls then
              let sl := es_slots st x in mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (OwnerBulkStore c)
            else es_slots st x) by (intro x; change (es_slots st x) with (es_slots st1 x); apply fold_bulk_issue_slot; exact Hnd_s).
          assert (Hsl_oth : forall x, ~ In x sls -> es_slots st2 x = es_slots st x).
          { intros x Hni; rewrite Hsl2; destruct (nat_in_list x sls) eqn:E; [apply nat_in_list_true_iff in E; contradiction|reflexivity]. }
          set (cpcs' := fun c0 => if c0 =? c then CEpi g (EpBulkSync sls 3 post_sc) erest else cpcs c0).
          change (main_inv rp P st2 (set_prog p c (cons_pc_prog rp P c (CEpi g (EpBulkSync sls 3 post_sc) erest)))).
          unfold main_inv.
          split; [rewrite Mnr; exact Hnr|split; [rewrite Mns; exact Hns|split; [rewrite Mth; exact Hth|split; [rewrite Mbr; exact Hbr|]]]].
          split; [intro Ec; rewrite Mbr; exact (Hpbr Ec)|].
          split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r c); [lia|apply Hhi; exact Hr]|].
          split; [rewrite Mro; unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpq|].
          split; [intros m Hm; rewrite Mmb; exact (Hmn m Hm)|].
          exists ppc, cpcs'.
          split; [intros s0 x Hs0 Hx Hpx; rewrite Hsl_oth in Hpx by (intro Hin; rewrite Forall_forall in Hin_s; exact (proj1 (Hdisj_b x (Hin_s x Hin)) s0 Hs0 Hx)); exact (Hng s0 x Hs0 Hx Hpx)|].
          split; [rewrite Muf; exact Huf|].
          split; [unfold set_prog; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpp|].
          split; [exact Hpwf|].
          split.
          { intros c0 Hc0; unfold set_prog, cpcs'; destruct (Nat.eqb_spec c0 c) as [->|Hne].
            - split; [reflexivity|].
              split; [cbn [cons_pc_wf epi_pc_wf epi_pc_has_vote]; repeat split; try assumption; [lia|intros vs0 gen0 H; discriminate]|].
              split; [cbn [cons_queue_ok]; rewrite Mro; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; exact Hcq|].
              split; [intros x Hin; rewrite Muf in Hin; exact (Hcuf x Hin)|].
              split; [|split; [|intro Hne0; rewrite Mbr; exact (Hbr_c Hne0)]].
              + unfold cons_vote_ok in Hv |- *; case_eq (pcr_vote_slot rp c); [intros vs Ev|intros _; exact I]; rewrite Ev in Hv;
                unfold cons_vote_idle in Hv |- *; rewrite Hsl_oth, Msy; [exact Hv|intro Hin; rewrite Forall_forall in Hin_s; destruct (pcr_Hvote_ok rp Hwf c vs Hc Ev) as (_ & _ & _ & Hnb0); exact (Hnb0 c Hc (Hin_s vs Hin))].
              + cbn [cons_bulk_ok]; rewrite Mro; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; unfold rs', rs; cbn [rs_bulk_queue rs_bulk_pending]; rewrite Qb2, app_nil_r.
                split; [exact Qb1|split; [reflexivity|]].
                intros x Hx; specialize (Hbi x Hx); destruct (nat_in_list x sls) eqn:Ex.
                * destruct Hbi as (_ & Hp & [we [Ew Hwe]] & Hrd0); unfold bulk_slot_written; rewrite Hsl2, Ex; cbn [sl_owner sl_proxy sl_writer sl_readers];
                  split; [reflexivity|split; [exact Hp|split; [exists we; split; [exact Ew|rewrite Mro; unfold st1; cbn; rewrite Nat.eqb_refl; exact Hwe]|exact Hrd0]]].
                * destruct Hbi as (O & Px & W & R); unfold bulk_slot_idle; rewrite Hsl2, Ex, Mro; unfold st1; cbn; rewrite Nat.eqb_refl; split; [exact O|split; [exact Px|split; [exact W|exact R]]].
            - destruct (Hcs c0 Hc0) as (Hp0 & Hwf0 & Hq0 & Huf0 & Hpr0).
              assert (Hrc0 : es_roles st2 c0 = es_roles st c0) by (rewrite Mro; unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq c0 c) Hne); reflexivity).
              split; [exact Hp0|split; [exact Hwf0|split; [destruct (cpcs c0); cbn [cons_queue_ok] in *; rewrite Hrc0; exact Hq0|split; [intros x Hin; rewrite Muf in Hin; exact (Huf0 x Hin)|]]]].
              eapply cons_priv_ok_frame with (st1 := st); try exact Hpr0; try exact Hc0;
                try (rewrite Mbr; reflexivity); try (rewrite Hrc0; reflexivity); try (rewrite Hrc0; lia); [| |left; exact Msy].
              + intros vs0 Ev0; apply Hsl_oth; intro Hin; rewrite Forall_forall in Hin_s; destruct (pcr_Hvote_ok rp Hwf c0 vs0 Hc0 Ev0) as (_ & _ & _ & Hnb0); exact (Hnb0 c Hc (Hin_s vs0 Hin)).
              + intros x Hx; apply Hsl_oth; intro Hin; rewrite Forall_forall in Hin_s; exact (proj2 (Hdisj_b x (Hin_s x Hin)) c0 Hc0 Hne Hx). }
          split; [intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [cbn; pose proof (Htp c Hc); rewrite Ecpc in H; exact H|apply Htp; exact Hc0]|].
          intros s0 Hs0; eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
            try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0);
            try (intros; rewrite Mmb; reflexivity); try reflexivity;
            try (intros H; exact H); try (intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
          -- intros x Hx; apply Hsl_oth; intro Hin; rewrite Forall_forall in Hin_s; exact (proj1 (Hdisj_b x (Hin_s x Hin)) s0 Hs0 Hx).
          -- intros c0 x _ _; rewrite Mro; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec c0 c) as [->|]; reflexivity.
          -- intros r q0 _; rewrite Mro; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec r c) as [->|]; cbn; unfold rs; lia.
          -- intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
          -- intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
          -- destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
        * (* stg = 3: ActBulkCommit c *)
          injection Hpr as Ea Erest; subst a rest.
          assert (Hawf : act_wf st (ActBulkCommit c) = true).
          { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok; rewrite Hnr, Hth, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hcr. }
          split; [unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; discriminate|].
          intros st' Hst'; rewrite epoch_step_unfold_wf in Hst' by exact Hawf; cbn [epoch_step_core] in Hst'; injection Hst' as <-.
          destruct Hcpr as (Hv & (Qb1 & Qb2 & Hbi) & Hbr_c).
          set (rs := es_roles st c).
          set (st1 := upd_role st c (mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs)
                        (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs)
                        (rs_bulk_queue rs ++ [rs_bulk_pending rs]) [])).
          set (cpcs' := fun c0 => if c0 =? c then CEpi g (EpBulkSync sls 4 post_sc) erest else cpcs c0).
          change (main_inv rp P st1 (set_prog p c (cons_pc_prog rp P c (CEpi g (EpBulkSync sls 4 post_sc) erest)))).
          unfold main_inv.
          split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
          split; [exact Hpbr|].
          split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r c); [lia|apply Hhi; exact Hr]|].
          split; [unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpq|].
          split; [exact Hmn|].
          exists ppc, cpcs'.
          split; [exact Hng|split; [exact Huf|]].
          split; [unfold set_prog; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpp|].
          split; [exact Hpwf|].
          split.
          { intros c0 Hc0; unfold set_prog, cpcs'; destruct (Nat.eqb_spec c0 c) as [->|Hne].
            - split; [reflexivity|].
              split; [cbn [cons_pc_wf epi_pc_wf epi_pc_has_vote]; repeat split; try assumption; [lia|intros vs0 gen0 H; discriminate]|].
              split; [cbn [cons_queue_ok]; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; exact Hcq|split; [exact Hcuf|]].
              split; [exact Hv|split; [|exact Hbr_c]].
              cbn [cons_bulk_ok]; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; unfold rs; cbn [rs_bulk_queue rs_bulk_pending]; rewrite Qb1, Qb2.
              split; [reflexivity|split; [reflexivity|]].
              intros x Hx; specialize (Hbi x Hx); destruct (nat_in_list x sls); [unfold bulk_slot_written|unfold bulk_slot_idle]; cbn [es_slots es_roles upd_role]; rewrite Nat.eqb_refl; exact Hbi.
            - destruct (Hcs c0 Hc0) as (Hp0 & Hwf0 & Hq0 & Huf0 & Hpr0).
              assert (Hrc0 : es_roles st1 c0 = es_roles st c0) by (unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq c0 c) Hne); reflexivity).
              split; [exact Hp0|split; [exact Hwf0|split; [destruct (cpcs c0); cbn [cons_queue_ok] in *; rewrite Hrc0; exact Hq0|split; [exact Huf0|]]]].
              eapply cons_priv_ok_frame with (st1 := st); try exact Hpr0; try exact Hc0; try reflexivity; try (intros; reflexivity);
                try (rewrite Hrc0; reflexivity); try (rewrite Hrc0; lia); left; reflexivity. }
          split; [intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [cbn; pose proof (Htp c Hc); rewrite Ecpc in H; exact H|apply Htp; exact Hc0]|].
          intros s0 Hs0; eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
            try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0); try reflexivity; try (intros; reflexivity);
            try (intros H; exact H); try (intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
          -- intros c0 x _ _; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec c0 c) as [->|]; reflexivity.
          -- intros r q0 _; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec r c) as [->|]; cbn; unfold rs; lia.
          -- intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
          -- intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
          -- destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
        * (* stg = 4: ActBulkWait c 0 *)
          injection Hpr as Ea Erest; subst a rest.
          destruct (pcr_Hbulk_ok rp Hwf c Hc) as (_ & Hbd_b & Hdisj_b).
          assert (Hawf : act_wf st (ActBulkWait c 0) = true).
          { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok; rewrite Hnr, Hth, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hcr. }
          split; [unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; discriminate|].
          intros st' Hst'; rewrite epoch_step_unfold_wf in Hst' by exact Hawf; cbn [epoch_step_core] in Hst'.
          destruct Hcpr as (Hv & (Qb1 & Qb2 & Hbi) & Hbr_c).
          rewrite Qb1, Qb2 in Hst'; cbn [length Nat.sub firstn skipn concat app nat_in_list existsb] in Hst'; rewrite app_nil_r in Hst'; injection Hst' as <-.
          set (rs := es_roles st c). set (vc' := vc_inc c (rs_vc rs)).
          set (rs' := mk_role_state vc' (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs)
                        (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs)
                        [] []).
          set (st1 := upd_role st c rs').
          set (st2 := fold_left (fun acc s => let sl := es_slots acc s in match sl_owner sl with OwnerBulkStore r' => if Nat.eqb r' c then upd_slot acc s (mk_slot_record (sl_writer sl) (epoch_pair_add c (vc' c) (sl_readers sl)) (sl_proxy sl) OwnerNone) else acc | _ => acc end) sls st1).
          destruct (fold_bulk_wait_meta c vc' sls st1) as (Mnr & Mns & Mth & Mro & Mmb & Mmi & Mbr & Msy & Muf).
          fold st2 in Mnr, Mns, Mth, Mro, Mmb, Mmi, Mbr, Msy, Muf.
          assert (Hsl2 : forall x, es_slots st2 x =
            if nat_in_list x sls then
              let sl := es_slots st x in
              match sl_owner sl with
              | OwnerBulkStore r' => if Nat.eqb r' c then mk_slot_record (sl_writer sl) (epoch_pair_add c (vc' c) (sl_readers sl)) (sl_proxy sl) OwnerNone else sl
              | _ => sl
              end
            else es_slots st x) by (intro x; change (es_slots st x) with (es_slots st1 x); apply fold_bulk_wait_slot; exact Hnd_s).
          assert (Hsl_oth : forall x, ~ In x sls -> es_slots st2 x = es_slots st x).
          { intros x Hni; rewrite Hsl2; destruct (nat_in_list x sls) eqn:E; [apply nat_in_list_true_iff in E; contradiction|reflexivity]. }
          assert (Hvc_mono : forall r q0, rs_vc (es_roles st r) q0 <= rs_vc (es_roles st2 r) q0).
          { intros r q0; rewrite Mro; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec r c) as [->|]; [apply vc_inc_ge|lia]. }
          set (cpcs' := fun c0 => if c0 =? c then CEpi g (EpBulkSync sls 5 post_sc) erest else cpcs c0).
          change (main_inv rp P st2 (set_prog p c (cons_pc_prog rp P c (CEpi g (EpBulkSync sls 5 post_sc) erest)))).
          unfold main_inv.
          split; [rewrite Mnr; exact Hnr|split; [rewrite Mns; exact Hns|split; [rewrite Mth; exact Hth|split; [rewrite Mbr; exact Hbr|]]]].
          split; [intro Ec; rewrite Mbr; exact (Hpbr Ec)|].
          split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r c); [lia|apply Hhi; exact Hr]|].
          split; [rewrite Mro; unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpq|].
          split; [intros m Hm; rewrite Mmb; exact (Hmn m Hm)|].
          exists ppc, cpcs'.
          split; [intros s0 x Hs0 Hx Hpx; rewrite Hsl_oth in Hpx by (intro Hin; rewrite Forall_forall in Hin_s; exact (proj1 (Hdisj_b x (Hin_s x Hin)) s0 Hs0 Hx)); exact (Hng s0 x Hs0 Hx Hpx)|].
          split; [rewrite Muf; exact Huf|].
          split; [unfold set_prog; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpp|].
          split; [exact Hpwf|].
          split.
          { intros c0 Hc0; unfold set_prog, cpcs'; destruct (Nat.eqb_spec c0 c) as [->|Hne].
            - split; [reflexivity|].
              split; [cbn [cons_pc_wf epi_pc_wf epi_pc_has_vote]; repeat split; try assumption; [lia|intros vs0 gen0 H; discriminate]|].
              split; [cbn [cons_queue_ok]; rewrite Mro; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; exact Hcq|].
              split; [intros x Hin; rewrite Muf in Hin; exact (Hcuf x Hin)|].
              split; [|split; [|intro Hne0; rewrite Mbr; exact (Hbr_c Hne0)]].
              + unfold cons_vote_ok in Hv |- *; case_eq (pcr_vote_slot rp c); [intros vs Ev|intros _; exact I]; rewrite Ev in Hv;
                unfold cons_vote_idle in Hv |- *; rewrite Hsl_oth, Msy; [exact Hv|intro Hin; rewrite Forall_forall in Hin_s; destruct (pcr_Hvote_ok rp Hwf c vs Hc Ev) as (_ & _ & _ & Hnb0); exact (Hnb0 c Hc (Hin_s vs Hin))].
              + cbn [cons_bulk_ok]; rewrite Mro; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; unfold rs', rs; cbn [rs_bulk_queue rs_bulk_pending].
                split; [reflexivity|split; [reflexivity|]].
                intros x Hx; specialize (Hbi x Hx); destruct (nat_in_list x sls) eqn:Ex.
                * destruct Hbi as (Ho & Hp & [we [Ew Hwe]] & Hrd0); unfold bulk_slot_idle; rewrite Hsl2, Ex; cbv zeta; rewrite Ho, Nat.eqb_refl;
                  cbn [sl_owner sl_proxy sl_writer sl_readers];
                  split; [reflexivity|split; [rewrite Hp; discriminate|split]].
                  -- rewrite Ew; split; [reflexivity|eapply Nat.le_trans; [exact Hwe|apply Hvc_mono]].
                  -- intros rr re Hin; apply epoch_pair_add_in in Hin as [[-> ->]|Hin];
                       [split; [reflexivity|rewrite Mro; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; unfold rs'; cbn [rs_vc]; lia]|rewrite Hrd0 in Hin; destruct Hin].
                * destruct Hbi as (O & Px & W & R); unfold bulk_slot_idle; rewrite Hsl2, Ex;
                  split; [exact O|split; [exact Px|split]].
                  -- destruct (sl_writer (es_slots st x)) as [[wr we]|]; [destruct W; split; [assumption|eapply Nat.le_trans; [eassumption|apply Hvc_mono]]|exact I].
                  -- intros rr re Hin; destruct (R rr re Hin); split; [assumption|eapply Nat.le_trans; [eassumption|apply Hvc_mono]].
            - destruct (Hcs c0 Hc0) as (Hp0 & Hwf0 & Hq0 & Huf0 & Hpr0).
              assert (Hrc0 : es_roles st2 c0 = es_roles st c0) by (rewrite Mro; unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq c0 c) Hne); reflexivity).
              split; [exact Hp0|split; [exact Hwf0|split; [destruct (cpcs c0); cbn [cons_queue_ok] in *; rewrite Hrc0; exact Hq0|split; [intros x Hin; rewrite Muf in Hin; exact (Huf0 x Hin)|]]]].
              eapply cons_priv_ok_frame with (st1 := st); try exact Hpr0; try exact Hc0;
                try (rewrite Mbr; reflexivity); try (rewrite Hrc0; reflexivity); try (rewrite Hrc0; lia); [| |left; exact Msy].
              + intros vs0 Ev0; apply Hsl_oth; intro Hin; rewrite Forall_forall in Hin_s; destruct (pcr_Hvote_ok rp Hwf c0 vs0 Hc0 Ev0) as (_ & _ & _ & Hnb0); exact (Hnb0 c Hc (Hin_s vs0 Hin)).
              + intros x Hx; apply Hsl_oth; intro Hin; rewrite Forall_forall in Hin_s; exact (proj2 (Hdisj_b x (Hin_s x Hin)) c0 Hc0 Hne Hx). }
          split; [intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [cbn; pose proof (Htp c Hc); rewrite Ecpc in H; exact H|apply Htp; exact Hc0]|].
          intros s0 Hs0; eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
            try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0);
            try (intros; rewrite Mmb; reflexivity); try reflexivity;
            try (intros r q0 _; apply Hvc_mono); try (intros H; exact H);
            try (intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
          -- intros x Hx; apply Hsl_oth; intro Hin; rewrite Forall_forall in Hin_s; exact (proj1 (Hdisj_b x (Hin_s x Hin)) s0 Hs0 Hx).
          -- intros c0 x _ _; rewrite Mro; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec c0 c) as [->|]; reflexivity.
          -- intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
          -- intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
          -- destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
      + (* EpScrWr sb rem_sc rds mid_sc post_sc *)
        destruct Hepwf as (Hsb_in & Hsc_rem & Hrds_sc & Hmsc & Hpsc).
        destruct rem_sc as [|a1 rem_sc']; cbn [app] in Hpr.
        * (* ActGenericWrite c sb *)
          injection Hpr as Ea Erest; subst a rest.
          destruct (pcr_Hbulk_ok rp Hwf c Hc) as (_ & Hbd_b & Hdisj_b).
          assert (Hsb_lt : sb < pcr_n_slots rp) by (rewrite Forall_forall in Hbd_b; exact (Hbd_b sb Hsb_in)).
          assert (Hawf : act_wf st (ActGenericWrite c sb) = true).
          { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, slot_ok; rewrite Hnr, Hns, Hth, layout_ok_pc by exact Hwf;
            rewrite (proj2 (Nat.ltb_lt c (n_roles rp)) Hcr), (proj2 (Nat.ltb_lt sb (pcr_n_slots rp)) Hsb_lt); reflexivity. }
          destruct Hcpr as (Hv & (Qb1 & Qb2 & Hbi) & Hbr_c).
          destruct (Hbi sb Hsb_in) as (Ho_sb & Hp_sb & Hw_sb & Hr_sb).
          assert (Hwr_ok : slot_writable_by (rs_vc (es_roles st c)) (es_slots st sb) = true).
          { unfold slot_writable_by; rewrite Ho_sb; cbn [andb].
            apply andb_true_iff; split.
            - unfold slot_writer_happens_before; destruct (sl_writer (es_slots st sb)) as [[wr we]|]; [|reflexivity].
              destruct Hw_sb as [-> Hwe]; apply vc_happens_after_iff; exact Hwe.
            - unfold slot_readers_happen_before; apply forallb_forall; intros [rr re] Hin;
              destruct (Hr_sb rr re Hin) as [-> Hre]; apply vc_happens_after_iff; exact Hre. }
          split; [unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; rewrite Hwr_ok; discriminate|].
          intros st' Hst'; rewrite epoch_step_unfold_wf in Hst' by exact Hawf; cbn [epoch_step_core] in Hst'; rewrite Hwr_ok in Hst'; injection Hst' as <-.
          set (vc' := vc_inc c (rs_vc (es_roles st c))).
          set (st1 := upd_slot (upd_role st c (set_role_vc (es_roles st c) vc')) sb (mk_slot_record (Some (c, vc' c)) [] VisGeneric OwnerNone)).
          assert (Hvc_mono : forall r q0, rs_vc (es_roles st r) q0 <= rs_vc (es_roles st1 r) q0).
          { intros r q0; unfold st1; cbn [es_roles upd_slot upd_role]; destruct (Nat.eqb_spec r c) as [->|]; [apply vc_inc_ge|lia]. }
          assert (Hsl_oth : forall x, x <> sb -> es_slots st1 x = es_slots st x)
            by (intros x Hx; unfold st1; cbn [es_slots upd_slot upd_role]; rewrite (proj2 (Nat.eqb_neq x sb) Hx); reflexivity).
          set (cpcs' := fun c0 => if c0 =? c then CEpi g (EpScrBar1 sb rds mid_sc post_sc) erest else cpcs c0).
          match goal with |- main_inv rp P ?S ?P0 => change (main_inv rp P st1 P0) end.
          unfold main_inv.
          split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
          split; [exact Hpbr|].
          split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r c); [lia|apply Hhi; exact Hr]|].
          split; [unfold st1; cbn [es_roles upd_slot upd_role]; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpq|].
          split; [exact Hmn|].
          exists ppc, cpcs'.
          split; [intros s0 x Hs0 Hx Hpx; rewrite Hsl_oth in Hpx by (intro E; subst x; exact (proj1 (Hdisj_b sb Hsb_in) s0 Hs0 Hx)); exact (Hng s0 x Hs0 Hx Hpx)|].
          split; [exact Huf|].
          split; [unfold set_prog; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpp|].
          split; [exact Hpwf|].
          split.
          { intros c0 Hc0; unfold set_prog, cpcs'; destruct (Nat.eqb_spec c0 c) as [->|Hne].
            - split; [reflexivity|].
              split; [cbn [cons_pc_wf epi_pc_wf epi_pc_has_vote]; repeat split; try assumption; intros vs0 gen0 H; discriminate|].
              split; [cbn [cons_queue_ok]; unfold st1; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; exact Hcq|split; [intros x Hin; exfalso; exact (Hcuf x Hin)|]].
              split; [|split; [|exact Hbr_c]].
              + unfold cons_vote_ok in Hv |- *; case_eq (pcr_vote_slot rp c); [intros vs Ev|intros _; exact I]; rewrite Ev in Hv.
                assert (Hne_vs : vs <> sb) by (intro E; subst vs; destruct (pcr_Hvote_ok rp Hwf c sb Hc Ev) as (_ & _ & _ & Hnb0); exact (Hnb0 c Hc Hsb_in)).
                unfold cons_vote_idle in Hv |- *; rewrite (Hsl_oth vs Hne_vs); exact Hv.
              + cbn [cons_bulk_ok]; split; [unfold st1; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; exact Qb1|split; [unfold st1; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; exact Qb2|]].
                intros x Hx; destruct (Nat.eqb_spec x sb) as [->|Hne_x].
                * unfold bulk_slot_written, st1; cbn [es_slots es_roles upd_slot upd_role]; rewrite !Nat.eqb_refl; cbn [sl_owner sl_proxy sl_writer sl_readers rs_vc set_role_vc];
                  split; [reflexivity|split; [reflexivity|split; [exists (vc' c); split; [reflexivity|lia]|reflexivity]]].
                * destruct (Hbi x Hx) as (O & Px & W & R); unfold bulk_slot_idle; rewrite (Hsl_oth x Hne_x); split; [exact O|split; [exact Px|split]].
                  -- destruct (sl_writer (es_slots st x)) as [[wr we]|]; [destruct W; split; [assumption|eapply Nat.le_trans; [eassumption|apply Hvc_mono]]|exact I].
                  -- intros rr re Hin; destruct (R rr re Hin); split; [assumption|eapply Nat.le_trans; [eassumption|apply Hvc_mono]].
            - destruct (Hcs c0 Hc0) as (Hp0 & Hwf0 & Hq0 & Huf0 & Hpr0).
              assert (Hrc0 : es_roles st1 c0 = es_roles st c0) by (unfold st1; cbn [es_roles upd_slot upd_role]; rewrite (proj2 (Nat.eqb_neq c0 c) Hne); reflexivity).
              split; [exact Hp0|split; [exact Hwf0|split; [destruct (cpcs c0); cbn [cons_queue_ok] in *; rewrite Hrc0; exact Hq0|split; [exact Huf0|]]]].
              eapply cons_priv_ok_frame with (st1 := st); try exact Hpr0; try exact Hc0; try reflexivity;
                try (rewrite Hrc0; reflexivity); try (rewrite Hrc0; lia); [| |left; reflexivity].
              + intros vs0 Ev0; apply Hsl_oth; intro E; subst vs0; destruct (pcr_Hvote_ok rp Hwf c0 sb Hc0 Ev0) as (_ & _ & _ & Hnb0); exact (Hnb0 c Hc Hsb_in).
              + intros x Hx; apply Hsl_oth; intro E; subst x; exact (proj2 (Hdisj_b sb Hsb_in) c0 Hc0 Hne Hx). }
          split; [intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [cbn; pose proof (Htp c Hc); rewrite Ecpc in H; exact H|apply Htp; exact Hc0]|].
          intros s0 Hs0; eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
            try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0); try reflexivity; try (intros; reflexivity);
            try (intros r q0 _; apply Hvc_mono); try (intros H; exact H);
            try (intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
          -- intros x Hx; apply Hsl_oth; intro E; subst x; exact (proj1 (Hdisj_b sb Hsb_in) s0 Hs0 Hx).
          -- intros c0 x _ _; unfold st1; cbn [es_roles upd_slot upd_role]; destruct (Nat.eqb_spec c0 c) as [->|]; reflexivity.
          -- intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
          -- intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
          -- destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
        * (* Scalar step in EpScrWr *)
          cbn [forallb] in Hsc_rem; apply andb_prop in Hsc_rem as [Ha Hrem_sc'].
          injection Hpr as Ea Erest; subst a1 rest.
          eapply main_inv_step_sc_cons with (c := c) (cpc' := CEpi g (EpScrWr sb rem_sc' rds mid_sc post_sc) erest); try eassumption;
            try (cbn [cons_pc_prog epi_pc_acts app]; reflexivity);
            try (rewrite Ecpc; reflexivity); try (intros s; rewrite Ecpc; split; reflexivity).
          -- intros rg _; destruct Hcq as (_ & H2 & H3); apply reg_in_flight_nil; assumption.
          -- cbn [cons_pc_wf epi_pc_wf epi_pc_has_vote]; repeat split; try assumption; intros vs0 gen0 H; discriminate.
          -- intros st' Esl Ebr Esy Euf Evc Eq1 Eq2 Eq3 Ebq Ebp _;
             split; [cbn [cons_queue_ok]; rewrite Eq1, Eq2, Eq3; exact Hcq|split; [intros x Hin; rewrite Euf in Hin; exact (Hcuf x Hin)|]].
             eapply cons_priv_ok_frame with (st1 := st) (cpc := CEpi g (EpScrWr sb rem_sc' rds mid_sc post_sc) erest); try exact Hc;
               try (intros; rewrite Esl; reflexivity); try (rewrite Ebr; reflexivity); try exact Ebq; try exact Ebp;
               try (rewrite Evc; lia); [exact Hcpr|left; exact Esy].
      + (* EpScrBar1: barrier head, contradicts act_role = Some c *)
        cbn [app] in Hpr; injection Hpr as Ea _; subst a; discriminate.
      + (* EpScrRd sb cur_sc rem_rds mid_sc post_sc *)
        destruct Hepwf as (Hsb_in & Hsc_cur & Hrds_sc & Hmsc & Hpsc).
        destruct cur_sc as [|a1 cur_sc']; cbn [app] in Hpr.
        * (* ActGenericRead c sb *)
          injection Hpr as Ea Erest; subst a rest.
          destruct (pcr_Hbulk_ok rp Hwf c Hc) as (_ & Hbd_b & Hdisj_b).
          assert (Hsb_lt : sb < pcr_n_slots rp) by (rewrite Forall_forall in Hbd_b; exact (Hbd_b sb Hsb_in)).
          assert (Hawf : act_wf st (ActGenericRead c sb) = true).
          { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, slot_ok; rewrite Hnr, Hns, Hth, layout_ok_pc by exact Hwf;
            rewrite (proj2 (Nat.ltb_lt c (n_roles rp)) Hcr), (proj2 (Nat.ltb_lt sb (pcr_n_slots rp)) Hsb_lt); reflexivity. }
          destruct Hcpr as (Hv & (Qb1 & Qb2 & Hbi) & Hbr_c).
          pose proof (Hbi sb Hsb_in) as Hsb_st; rewrite Nat.eqb_refl in Hsb_st.
          destruct Hsb_st as (Ho_sb & Hp_sb & [we [Hw_sb Hwe]] & Hr_sb).
          assert (Hrd_ok : proxy_generic_ok (sl_proxy (es_slots st sb)) && slot_owner_allows_generic_read (sl_owner (es_slots st sb)) && slot_has_visible_writer (rs_vc (es_roles st c)) (es_slots st sb) = true).
          { rewrite Hp_sb, Ho_sb; cbn [proxy_generic_ok slot_owner_allows_generic_read andb]; unfold slot_has_visible_writer; rewrite Hw_sb; apply vc_happens_after_iff; exact Hwe. }
          split; [unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; rewrite Hrd_ok; discriminate|].
          intros st' Hst'; rewrite epoch_step_unfold_wf in Hst' by exact Hawf; cbn [epoch_step_core] in Hst'; rewrite Hrd_ok in Hst'; injection Hst' as <-.
          set (vc' := vc_inc c (rs_vc (es_roles st c))).
          set (sl' := mk_slot_record (sl_writer (es_slots st sb)) (epoch_pair_add c (vc' c) (sl_readers (es_slots st sb))) (sl_proxy (es_slots st sb)) (sl_owner (es_slots st sb))).
          set (st1 := upd_slot (upd_role (set_unfenced st (unfenced_add c sb (es_unfenced st))) c (set_role_vc (es_roles st c) vc')) sb sl').
          assert (Hvc_mono : forall r q0, rs_vc (es_roles st r) q0 <= rs_vc (es_roles st1 r) q0).
          { intros r q0; unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; destruct (Nat.eqb_spec r c) as [->|]; [apply vc_inc_ge|lia]. }
          assert (Hsl_oth : forall x, x <> sb -> es_slots st1 x = es_slots st x)
            by (intros x Hx; unfold st1; cbn [es_slots upd_slot upd_role set_unfenced]; rewrite (proj2 (Nat.eqb_neq x sb) Hx); reflexivity).
          assert (Hsb_sr1 : bulk_slot_scratch_rd st1 c sb).
          { unfold bulk_slot_scratch_rd, st1; cbn [es_slots es_roles upd_slot upd_role set_unfenced]; rewrite !Nat.eqb_refl; cbn [sl_owner sl_proxy sl_writer sl_readers sl' rs_vc set_role_vc].
            split; [exact Ho_sb|split; [exact Hp_sb|split; [exists we; split; [exact Hw_sb|eapply Nat.le_trans; [exact Hwe|apply vc_inc_ge]]|]]].
            intros rr re Hin; apply epoch_pair_add_in in Hin as [[-> ->]|Hin];
              [split; [reflexivity|lia]|destruct (Hr_sb rr re Hin) as [-> Hre]; split; [reflexivity|eapply Nat.le_trans; [exact Hre|apply vc_inc_ge]]]. }
          assert (Hbi1 : forall x, In x (pcr_bulk_slots rp c) ->
            if x =? sb then bulk_slot_scratch_rd st1 c x else bulk_slot_idle st1 c x).
          { intros x Hx; destruct (Nat.eqb_spec x sb) as [->|Hne_x]; [exact Hsb_sr1|].
            specialize (Hbi x Hx); rewrite (proj2 (Nat.eqb_neq x sb) Hne_x) in Hbi;
            destruct Hbi as (O & Px & W & R); unfold bulk_slot_idle; rewrite (Hsl_oth x Hne_x); split; [exact O|split; [exact Px|split]].
            - destruct (sl_writer (es_slots st x)) as [[wr we0]|]; [destruct W; split; [assumption|eapply Nat.le_trans; [eassumption|apply Hvc_mono]]|exact I].
            - intros rr re Hin; destruct (R rr re Hin); split; [assumption|eapply Nat.le_trans; [eassumption|apply Hvc_mono]]. }
          set (epc' := match rem_rds with
                       | sc0 :: rrds' => EpScrRd sb sc0 rrds' mid_sc post_sc
                       | [] => EpScrFence sb mid_sc post_sc
                       end).
          set (cpcs' := fun c0 => if c0 =? c then CEpi g epc' erest else cpcs c0).
          assert (Hepc'_wf : cons_pc_wf rp P c (CEpi g epc' erest)).
          { unfold epc'; destruct rem_rds as [|sc0 rrds']; cbn [cons_pc_wf epi_pc_wf epi_pc_has_vote].
            - repeat split; try assumption; intros vs0 gen0 H; discriminate.
            - inversion Hrds_sc as [|? ? Hsc0 Hrds']; subst; repeat split; try assumption; intros vs0 gen0 H; discriminate. }
          match goal with |- main_inv rp P ?S ?P0 => change (main_inv rp P st1 P0) end.
          unfold main_inv.
          split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Hbr|]]]].
          split; [exact Hpbr|].
          split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r c); [lia|apply Hhi; exact Hr]|].
          split; [unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpq|].
          split; [exact Hmn|].
          exists ppc, cpcs'.
          split; [intros s0 x Hs0 Hx Hpx; rewrite Hsl_oth in Hpx by (intro E; subst x; exact (proj1 (Hdisj_b sb Hsb_in) s0 Hs0 Hx)); exact (Hng s0 x Hs0 Hx Hpx)|].
          split; [intros r x Hin; unfold st1 in Hin; cbn [es_unfenced upd_slot upd_role set_unfenced] in Hin; apply unfenced_add_in in Hin as [[-> ->]|Hin]; [left; exact Hc|exact (Huf r x Hin)]|].
          split; [unfold set_prog; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpp|].
          split; [exact Hpwf|].
          split.
          { intros c0 Hc0; unfold set_prog, cpcs'; destruct (Nat.eqb_spec c0 c) as [->|Hne].
            - split; [unfold epc'; destruct rem_rds as [|sc0 rrds']; cbn [cons_pc_prog epi_pc_acts flat_map app]; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity|split; [exact Hepc'_wf|]].
              split; [cbn [cons_queue_ok]; unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; exact Hcq|].
              split.
              + intros x Hin; unfold st1 in Hin; cbn [es_unfenced upd_slot upd_role set_unfenced] in Hin;
                apply unfenced_add_in in Hin as [[_ ->]|Hin].
                * unfold epc'; destruct rem_rds as [|sc0 rrds']; (split; [reflexivity|exact (proj1 (Hdisj_b sb Hsb_in))]).
                * destruct (Hcuf x Hin) as [-> Hns0]; unfold epc'; destruct rem_rds as [|sc0 rrds']; (split; [reflexivity|exact Hns0]).
              + split; [|split; [|exact Hbr_c]].
                * unfold cons_vote_ok in Hv |- *; case_eq (pcr_vote_slot rp c); [intros vs Ev|intros _; exact I]; rewrite Ev in Hv.
                  assert (Hne_vs : vs <> sb) by (intro E; subst vs; destruct (pcr_Hvote_ok rp Hwf c sb Hc Ev) as (_ & _ & _ & Hnb0); exact (Hnb0 c Hc Hsb_in)).
                  unfold epc'; destruct rem_rds as [|sc0 rrds']; (unfold cons_vote_idle in Hv |- *; rewrite (Hsl_oth vs Hne_vs); exact Hv).
                * unfold epc'; destruct rem_rds as [|sc0 rrds']; (cbn [cons_bulk_ok]; unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; (split; [exact Qb1|split; [exact Qb2|exact Hbi1]])).
            - destruct (Hcs c0 Hc0) as (Hp0 & Hwf0 & Hq0 & Huf0 & Hpr0).
              assert (Hrc0 : es_roles st1 c0 = es_roles st c0) by (unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; rewrite (proj2 (Nat.eqb_neq c0 c) Hne); reflexivity).
              split; [exact Hp0|split; [exact Hwf0|split; [destruct (cpcs c0); cbn [cons_queue_ok] in *; rewrite Hrc0; exact Hq0|]]].
              split; [intros x Hin; unfold st1 in Hin; cbn [es_unfenced upd_slot upd_role set_unfenced] in Hin; apply unfenced_add_in in Hin as [[E _]|Hin]; [congruence|exact (Huf0 x Hin)]|].
              eapply cons_priv_ok_frame with (st1 := st); try exact Hpr0; try exact Hc0; try reflexivity;
                try (rewrite Hrc0; reflexivity); try (rewrite Hrc0; lia); [| |left; reflexivity].
              + intros vs0 Ev0; apply Hsl_oth; intro E; subst vs0; destruct (pcr_Hvote_ok rp Hwf c0 sb Hc0 Ev0) as (_ & _ & _ & Hnb0); exact (Hnb0 c Hc Hsb_in).
              + intros x Hx; apply Hsl_oth; intro E; subst x; exact (proj2 (Hdisj_b sb Hsb_in) c0 Hc0 Hne Hx). }
          split; [intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [cbn; pose proof (Htp c Hc); rewrite Ecpc in H; exact H|apply Htp; exact Hc0]|].
          intros s0 Hs0; eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
            try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0); try reflexivity; try (intros; reflexivity);
            try (intros r q0 _; apply Hvc_mono); try (intros H; exact H);
            try (intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
          -- intros x Hx; apply Hsl_oth; intro E; subst x; exact (proj1 (Hdisj_b sb Hsb_in) s0 Hs0 Hx).
          -- intros c0 x _ _; unfold st1; cbn [es_roles upd_slot upd_role set_unfenced]; destruct (Nat.eqb_spec c0 c) as [->|]; reflexivity.
          -- intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
          -- intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
          -- destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
        * (* Scalar step in EpScrRd *)
          cbn [forallb] in Hsc_cur; apply andb_prop in Hsc_cur as [Ha Hcur_sc'].
          injection Hpr as Ea Erest; subst a1 rest.
          eapply main_inv_step_sc_cons with (c := c) (cpc' := CEpi g (EpScrRd sb cur_sc' rem_rds mid_sc post_sc) erest); try eassumption;
            try (cbn [cons_pc_prog epi_pc_acts app]; reflexivity);
            try (rewrite Ecpc; reflexivity); try (intros s; rewrite Ecpc; split; reflexivity).
          -- intros rg _; destruct Hcq as (_ & H2 & H3); apply reg_in_flight_nil; assumption.
          -- cbn [cons_pc_wf epi_pc_wf epi_pc_has_vote]; repeat split; try assumption; intros vs0 gen0 H; discriminate.
          -- intros st' Esl Ebr Esy Euf Evc Eq1 Eq2 Eq3 Ebq Ebp _;
             split; [cbn [cons_queue_ok]; rewrite Eq1, Eq2, Eq3; exact Hcq|split; [intros x Hin; rewrite Euf in Hin; exact (Hcuf x Hin)|]].
             eapply cons_priv_ok_frame with (st1 := st) (cpc := CEpi g (EpScrRd sb cur_sc' rem_rds mid_sc post_sc) erest); try exact Hc;
               try (intros; rewrite Esl; reflexivity); try (rewrite Ebr; reflexivity); try exact Ebq; try exact Ebp;
               try (rewrite Evc; lia); [exact Hcpr|left; exact Esy].
      + (* EpScrFence sb rem_sc post_sc *)
        destruct Hepwf as (Hsb_in & Hsc_rem & Hpsc).
        destruct rem_sc as [|a1 rem_sc']; cbn [app] in Hpr.
        * (* ActFenceProxyAsync c false *)
          injection Hpr as Ea Erest; subst a rest.
          assert (Hawf : act_wf st (ActFenceProxyAsync c false) = true).
          { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok; rewrite Hnr, Hth, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; exact Hcr. }
          split; [unfold epoch_step_outcome; rewrite Hawf; cbn [negb epoch_step_core]; discriminate|].
          intros st' Hst'; rewrite epoch_step_unfold_wf in Hst' by exact Hawf; cbn [epoch_step_core] in Hst'; injection Hst' as <-.
          set (st1 := fold_left (fun acc s =>
            let sl := es_slots acc s in
            match sl_proxy sl, sl_writer sl with
            | VisGeneric, Some (wr, we) =>
                if Nat.eqb wr c && vc_happens_after (rs_vc (es_roles st c)) wr we then
                  upd_slot acc s (mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl))
                else acc
            | _, _ => acc
            end) (seq 0 (es_n_slots st)) st).
          destruct (fold_fence_proxy_meta_gen c (rs_vc (es_roles st c)) (seq 0 (es_n_slots st)) st)
            as (Mnr & Mns & Mth & Mro & Mmb & Mmi & Mbr & Msy & Muf).
          fold st1 in Mnr, Mns, Mth, Mro, Mmb, Mmi, Mbr, Msy, Muf.
          destruct (cons_fence_proxy_slots_eq st ppc cpcs c Hc Hns Hng Hst
                      (fun c0 Hc0 => proj2 (proj2 (proj2 (proj2 (Hcs c0 Hc0)))))) as (Fstg & Fv & Fbo & Fbc).
          fold st1 in Fstg, Fv, Fbo, Fbc.
          set (st2 := set_unfenced st1 (unfenced_clear c (es_unfenced st))).
          set (cpcs' := fun c0 => if c0 =? c then CEpi g (EpScrBar2 sb post_sc) erest else cpcs c0).
          change (main_inv rp P st2 (set_prog p c (cons_pc_prog rp P c (CEpi g (EpScrBar2 sb post_sc) erest)))).
          unfold main_inv.
          split; [unfold st2; cbn; rewrite Mnr; exact Hnr|split; [unfold st2; cbn; rewrite Mns; exact Hns|split; [unfold st2; cbn; rewrite Mth; exact Hth|split; [unfold st2; cbn; rewrite Mbr; exact Hbr|]]]].
          split; [intro Ec; unfold st2; cbn; rewrite Mbr; exact (Hpbr Ec)|].
          split; [intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r c); [lia|apply Hhi; exact Hr]|].
          split; [unfold st2; cbn; rewrite Mro; exact Hpq|].
          split; [intros m Hm; unfold st2; cbn; rewrite Mmb; exact (Hmn m Hm)|].
          exists ppc, cpcs'.
          split; [intros s0 x Hs0 Hx Hpx; unfold st2 in Hpx; cbn in Hpx; rewrite (Fstg s0 x Hs0 Hx) in Hpx; exact (Hng s0 x Hs0 Hx Hpx)|].
          split; [intros r x Hin; unfold st2 in Hin; cbn in Hin; apply unfenced_clear_in in Hin as [Hin _]; exact (Huf r x Hin)|].
          split; [unfold set_prog; rewrite (proj2 (Nat.eqb_neq (prod_role rp) c) ltac:(unfold prod_role; lia)); exact Hpp|].
          split; [exact Hpwf|].
          split.
          { intros c0 Hc0; unfold set_prog, cpcs'; destruct (Nat.eqb_spec c0 c) as [->|Hne].
            - split; [reflexivity|].
              split; [cbn [cons_pc_wf epi_pc_wf epi_pc_has_vote]; repeat split; try assumption; intros vs0 gen0 H; discriminate|].
              split; [cbn [cons_queue_ok]; unfold st2; cbn; rewrite Mro; exact Hcq|].
              split; [intros x Hin; unfold st2 in Hin; cbn in Hin; apply unfenced_clear_in in Hin as [_ Hne]; congruence|].
              destruct Hcpr as (Hv & (Qb1 & Qb2 & Hbi) & Hbr_c).
              split; [|split; [|intro Hne0; unfold st2; cbn; rewrite Mbr; exact (Hbr_c Hne0)]].
              + unfold cons_vote_ok in Hv |- *; case_eq (pcr_vote_slot rp c); [intros vs Ev|intros _; exact I]; rewrite Ev in Hv;
                unfold cons_vote_idle in Hv |- *; unfold st2; cbn; rewrite (Fv c vs Hc Ev), Msy; exact Hv.
              + cbn [cons_bulk_ok]; unfold st2; cbn; rewrite Mro; split; [exact Qb1|split; [exact Qb2|]].
                intros x Hx; specialize (Hbi x Hx); destruct (x =? sb).
                * unfold st2; exact (proj2 (proj2 (Fbc x Hx)) Hbi).
                * destruct Hbi as (O & Px & W & R); unfold bulk_slot_idle, st2; cbn [es_slots es_roles set_unfenced]; rewrite (proj1 (Fbc x Hx) Px), Mro; split; [exact O|split; [exact Px|split; [exact W|exact R]]].
            - destruct (Hcs c0 Hc0) as (Hp0 & Hwf0 & Hq0 & Huf0 & Hpr0);
              split; [exact Hp0|split; [exact Hwf0|split; [destruct (cpcs c0); cbn [cons_queue_ok] in *; unfold st2; cbn; rewrite Mro; exact Hq0|]]].
              split; [intros x Hin; unfold st2 in Hin; cbn in Hin; apply unfenced_clear_in in Hin as [Hin _]; exact (Huf0 x Hin)|].
              eapply cons_priv_ok_frame with (st1 := st); try exact Hpr0; try exact Hc0;
                try (intros vs Ev; unfold st2; cbn; exact (Fv c0 vs Hc0 Ev));
                try (intros x Hx; unfold st2; cbn; exact (Fbo c0 x Hc0 Hne Hx));
                try (unfold st2; cbn; rewrite Mbr; reflexivity);
                try (unfold st2; cbn; rewrite Mro; reflexivity);
                try (unfold st2; cbn; rewrite Mro; lia); left; unfold st2; cbn; exact Msy. }
          split; [intros c0 Hc0; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [cbn; pose proof (Htp c Hc); rewrite Ecpc in H; exact H|apply Htp; exact Hc0]|].
          intros s0 Hs0; eapply stage_inv_frame with (st1 := st) (ppc1 := ppc) (cpcs1 := cpcs);
            try exact Hwf; try exact Hs0; try exact Hpwf; try exact (Hst s0 Hs0);
            try (intros; unfold st2; cbn; rewrite Mmb; reflexivity);
            try (intros x Hx; unfold st2; cbn; exact (Fstg s0 x Hs0 Hx));
            try (intros c0 x _ _; unfold st2; cbn; rewrite Mro; reflexivity);
            try (intros r q0 _; unfold st2; cbn; rewrite Mro; lia);
            try reflexivity; try (intros H; exact H);
            try (intros g0 ds0 rsc0 cs0 rst0 -> _; eexists _, _, _; reflexivity).
          -- intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
          -- intros c0 _; unfold cpcs'; destruct (Nat.eqb_spec c0 c) as [->|]; [rewrite Ecpc; reflexivity|reflexivity].
          -- destruct ppc; [exact I|exact I|exact I|intros _; reflexivity|exact I|exact I|exact I].
        * (* Scalar step in EpScrFence *)
          cbn [forallb] in Hsc_rem; apply andb_prop in Hsc_rem as [Ha Hrem_sc'].
          injection Hpr as Ea Erest; subst a1 rest.
          eapply main_inv_step_sc_cons with (c := c) (cpc' := CEpi g (EpScrFence sb rem_sc' post_sc) erest); try eassumption;
            try (cbn [cons_pc_prog epi_pc_acts app]; reflexivity);
            try (rewrite Ecpc; reflexivity); try (intros s; rewrite Ecpc; split; reflexivity).
          -- intros rg _; destruct Hcq as (_ & H2 & H3); apply reg_in_flight_nil; assumption.
          -- cbn [cons_pc_wf epi_pc_wf epi_pc_has_vote]; repeat split; try assumption; intros vs0 gen0 H; discriminate.
          -- intros st' Esl Ebr Esy Euf Evc Eq1 Eq2 Eq3 Ebq Ebp _;
             split; [cbn [cons_queue_ok]; rewrite Eq1, Eq2, Eq3; exact Hcq|split; [intros x Hin; rewrite Euf in Hin; exact (Hcuf x Hin)|]].
             eapply cons_priv_ok_frame with (st1 := st) (cpc := CEpi g (EpScrFence sb rem_sc' post_sc) erest); try exact Hc;
               try (intros; rewrite Esl; reflexivity); try (rewrite Ebr; reflexivity); try exact Ebq; try exact Ebp;
               try (rewrite Evc; lia); [exact Hcpr|left; exact Esy].
      + (* EpScrBar2: barrier head, contradicts act_role = Some c *)
        cbn [app] in Hpr; injection Hpr as Ea _; subst a; discriminate.
    - (* CTailPre *)
      destruct Hcwf as [Htb Hsc]. destruct rem as [|a1 rem]; cbn [app] in Hpr; [injection Hpr as Ea _; subst a; discriminate|].
      cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha Hrem].
      injection Hpr as Ea Erest; subst a1 rest.
      eapply main_inv_step_sc_cons with (c := c) (cpc' := CTailPre rem); try eassumption; try reflexivity;
        try (split; assumption); try (rewrite Ecpc; reflexivity); try (intros s; rewrite Ecpc; split; reflexivity).
      + intros rg _; destruct Hcq as (_ & H2 & H3); apply reg_in_flight_nil; assumption.
      + intros st' Esl Ebr Esy Euf Evc Eq1 Eq2 Eq3 Ebq Ebp _;
        split; [cbn [cons_queue_ok]; rewrite Eq1, Eq2, Eq3; exact Hcq|split; [intros x Hin; rewrite Euf in Hin; exact (Hcuf x Hin)|]].
        eapply cons_priv_ok_frame with (st1 := st) (cpc := CTailPre rem); try exact Hc; try (intros; rewrite Esl; reflexivity);
          try (rewrite Ebr; reflexivity); try exact Ebq; try exact Ebp; try (rewrite Evc; lia); [exact Hcpr|left; exact Esy].
    - (* CTailPost *)
      destruct rem as [|a1 rem]; [discriminate|].
      cbn [forallb] in Hcwf; apply andb_prop in Hcwf as [Ha Hrem].
      injection Hpr as Ea Erest; subst a1 rest.
      eapply main_inv_step_sc_cons with (c := c) (cpc' := CTailPost rem); try eassumption; try reflexivity;
        try exact Hrem; try (rewrite Ecpc; reflexivity); try (intros s; rewrite Ecpc; split; reflexivity).
      + intros rg _; destruct Hcq as (_ & H2 & H3); apply reg_in_flight_nil; assumption.
      + intros st' Esl Ebr Esy Euf Evc Eq1 Eq2 Eq3 Ebq Ebp _;
        split; [cbn [cons_queue_ok]; rewrite Eq1, Eq2, Eq3; exact Hcq|split; [intros x Hin; rewrite Euf in Hin; exact (Hcuf x Hin)|]].
        eapply cons_priv_ok_frame with (st1 := st) (cpc := CTailPost rem); try exact Hc; try (intros; rewrite Esl; reflexivity);
          try (rewrite Ebr; reflexivity); try exact Ebq; try exact Ebp; try (rewrite Evc; lia); [exact Hcpr|left; exact Esy].
  Qed.

  (** ** Combined invariant preservation and [pc_program_safe] *)

  Lemma main_inv_step_and_ok : forall st p a p',
    main_inv rp P st p -> bridge_ready st p a p' ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> main_inv rp P st' p').
  Proof.
    intros st p a p' Hinv Hrd.
    inversion Hrd as [r a0 rest Hpr Har|b ps n Hpsne Hall|ps n Hpsne Hall|m mb Em Hlt]; subst.
    - destruct (Nat.lt_ge_cases r (n_roles rp)) as [Hr|Hr].
      + destruct (Nat.lt_ge_cases r (pcr_n_cons rp)) as [Hc|Hge].
        * apply main_inv_step_cons; assumption.
        * assert (Er : r = prod_role rp) by (unfold prod_role, n_roles in *; lia); subst r.
          apply main_inv_step_prod; assumption.
      + destruct Hinv as (_ & _ & _ & _ & _ & Hhi & _); rewrite Hhi in Hpr by exact Hr; discriminate.
    - apply main_inv_step_bar; assumption.
    - destruct ps as [|r0 ps0]; [congruence|].
      destruct (Hall r0 (or_introl eq_refl)) as (rest0 & Hpr0).
      exfalso; exact (main_inv_no_cluster rp P Hwf st p r0 (r0 :: ps0) n rest0 Hinv Hpr0).
    - apply main_inv_step_tma with (mb := mb); assumption.
  Qed.

  Lemma safe_inv_step_and_ok : forall st p a p',
    safe_inv rp P st p -> bridge_ready st p a p' ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> safe_inv rp P st' p').
  Proof.
    intros st p a p' [Hi|Hm] Hrd.
    - exact (init_inv_step_and_safe rp P Hwf Hpok st p a p' Hi Hrd).
    - destruct (main_inv_step_and_ok st p a p' Hm Hrd) as [Hne Hst].
      split; [exact Hne|intros st' H; right; exact (Hst st' H)].
  Qed.

  Lemma safe_inv_sched : forall acts st1 p1 st2 p2,
    safe_inv rp P st1 p1 ->
    bridge_sched st1 p1 acts st2 p2 ->
    safe_inv rp P st2 p2.
  Proof.
    intros acts st1 p1 st2 p2 Hi Hsc. induction Hsc; [exact Hi|].
    apply IHHsc. destruct (safe_inv_step_and_ok st p a p1 Hi H) as [_ Hstep]; exact (Hstep st1 H0).
  Qed.

End SafeCons.

Theorem pc_program_safe : forall rp P,
  pc_ring_wf rp ->
  pc_program_ok rp P ->
  bridge_safe (pc_st0 rp) (pc_progs rp P).
Proof.
  intros rp P Hwf Hpok acts st p a p' Hsc Hrd.
  pose proof (safe_inv_sched rp P Hwf Hpok acts (pc_st0 rp) (pc_progs rp P) st p
                (or_introl (init_inv_start rp P Hwf Hpok)) Hsc) as Hinv.
  exact (proj1 (safe_inv_step_and_ok rp P Hwf Hpok st p a p' Hinv Hrd)).
Qed.
