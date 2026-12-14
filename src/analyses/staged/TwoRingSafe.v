(** * Universal Safety Proofs for Two-Ring Consumer-Rounding WGMMA (KCert #1706 Wave 3)

    Proves ONE unified safety invariant [tr_inv] covering BOTH 1-CTA ([tr_clustered = false],
    yielding [bridge_safe]) and 2-CTA doubled-id cluster ([tr_clustered = true], yielding
    [cluster_safe]) across all 7 modes of [WgmmaWideGemmPrinter.v] and [WgmmaWidePointwiseFusion.v]:
    - [tr_program_safe_one_cta : tr_clustered tp = false -> tr_wf tp -> tr_program_ok tp P ->
        bridge_safe (tr_st0 tp) (tr_progs tp P)]
    - [tr_program_safe_cluster : tr_clustered tp = true -> tr_wf tp -> tr_program_ok tp P ->
        cluster_safe (tr_st0 tp) (tr_progs tp P)]

    Definitions and proofs only; no hardware hypothesis, no axiom. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxClusterSched PtxClusterPhases PtxClusterWf.
From Kcert.Analyses.staged Require Import MbarPhaseSound PhasedRingDef ClusterLower ClusterDirectDef TwoRingDef.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Arguments Nat.div _ _ : simpl never.
Local Arguments Nat.modulo _ _ : simpl never.

Ltac split_and := repeat match goal with |- _ /\ _ => split end.

(** ** 1. Basic Arithmetic, [act_wf], and Step Helpers *)

Lemma tr_role_threads_sum_repeat : forall st rs,
  es_role_threads st = tr_threads ->
  role_threads_sum st rs = length rs * 128.
Proof.
  intros st rs Hth. induction rs as [|r rs IH]; cbn; [reflexivity|].
  fold (role_threads_sum st rs). rewrite Hth, IH. unfold tr_threads. lia.
Qed.

Lemma tr_layout_okb : forall n st,
  es_n_roles st = n ->
  es_role_threads st = tr_threads ->
  roles_layout_ok st = true.
Proof.
  intros n st Hnr Hth. unfold roles_layout_ok, layout_okb.
  rewrite forallb_forall. intros r _. rewrite Hth. reflexivity.
Qed.

Lemma tr_role_wg_okb : forall st r,
  es_role_threads st = tr_threads ->
  role_wg_okb st r = true.
Proof.
  intros st r Hth. unfold role_wg_okb, role_start.
  rewrite (tr_role_threads_sum_repeat st _ Hth), length_seq, Hth.
  unfold tr_threads. rewrite Nat.Div0.mod_mul. reflexivity.
Qed.

Lemma tr_act_wf_simple : forall tp st a,
  es_n_roles st = tr_n_ctas tp * tr_n_roles_cta ->
  es_n_slots st = tr_n_ctas tp * tr_S tp ->
  es_role_threads st = tr_threads ->
  match a with
  | ActGenericWrite r s | ActGenericRead r s =>
      r < tr_n_ctas tp * tr_n_roles_cta /\ s < tr_n_ctas tp * tr_S tp
  | ActScalarRegRead r _ | ActScalarRegWrite r _
  | ActFenceProxyAsync r _ | ActWgmmaFence r | ActWgmmaCommit r | ActWgmmaWait r _
  | ActBulkCommit r | ActBulkWait r _
  | ActMbarInit r _ _ | ActFenceMbarInit r
  | ActMbarExpectTx r _ _ _ | ActMbarArrive r _ _ _ | ActMbarTryWait r _ _ _
  | ActMbarArriveWarps r _ => r < tr_n_ctas tp * tr_n_roles_cta
  | ActWgmmaIssue r ss _ | ActBulkStoreIssue r ss | ActMbarTmaIssue r _ ss =>
      r < tr_n_ctas tp * tr_n_roles_cta /\ Forall (fun s => s < tr_n_ctas tp * tr_S tp) ss
  | ActBarSync b ps th =>
      ps <> [] /\ Forall (fun r => r < tr_n_ctas tp * tr_n_roles_cta) ps /\
      NoDup ps /\ length ps * 128 = th /\ b < 16
  | ActClusterSync ps th =>
      Forall (fun r => r < tr_n_ctas tp * tr_n_roles_cta) ps /\ NoDup ps /\
      length ps = tr_n_ctas tp * tr_n_roles_cta /\ length ps * 128 = th
  | ActVoteStore r s w _ el =>
      r < tr_n_ctas tp * tr_n_roles_cta /\ s < tr_n_ctas tp * tr_S tp /\ w = 4 /\ el = false
  | ActVoteRead r s _ _ =>
      r < tr_n_ctas tp * tr_n_roles_cta /\ s < tr_n_ctas tp * tr_S tp
  | ActMbarTmaComplete _ => True
  | _ => False
  end ->
  act_wf st a = true.
Proof.
  intros tp st a Hnr Hns Hth Hcond.
  unfold act_wf. rewrite (tr_layout_okb _ st Hnr Hth). cbn [andb].
  destruct a; try contradiction; cbn [act_shape_ok];
    unfold role_ok, slot_ok; rewrite ?Hnr, ?Hns, ?Hth;
    try (rewrite (tr_role_wg_okb st) by exact Hth);
    repeat rewrite andb_true_iff;
    try solve [apply Nat.ltb_lt; lia];
    try solve [split; [apply Nat.ltb_lt; lia | reflexivity]];
    try solve [destruct Hcond as [Hr Hs]; split; [apply Nat.ltb_lt; exact Hr | apply Nat.ltb_lt; exact Hs]];
    try solve [destruct Hcond as [Hr Hss]; repeat split; try reflexivity;
         try (apply Nat.ltb_lt; exact Hr);
         rewrite forallb_forall; intros x Hx; apply Nat.ltb_lt; rewrite Forall_forall in Hss; exact (Hss x Hx)];
    try reflexivity.
  - destruct Hcond as [Hne [Hps [Hnd [Hlen Hb]]]].
    repeat split.
    + destruct participants; [contradiction | reflexivity].
    + rewrite forallb_forall; intros x Hx; apply Nat.ltb_lt; rewrite Forall_forall in Hps; exact (Hps x Hx).
    + apply nodupb_of_NoDup; exact Hnd.
    + rewrite (tr_role_threads_sum_repeat st _ Hth). apply Nat.eqb_eq; exact Hlen.
    + apply Nat.ltb_lt; exact Hb.
  - destruct Hcond as [Hr [Hs [-> ->]]].
    repeat split; try reflexivity; apply Nat.ltb_lt; assumption.
  - destruct Hcond as [Hps [Hnd [Hlen Hth']]].
    repeat split.
    + rewrite forallb_forall; intros x Hx; apply Nat.ltb_lt; rewrite Forall_forall in Hps; exact (Hps x Hx).
    + apply nodupb_of_NoDup; exact Hnd.
    + apply Nat.eqb_eq; exact Hlen.
    + rewrite (tr_role_threads_sum_repeat st _ Hth). apply Nat.eqb_eq; exact Hth'.
Qed.

Lemma rev_of_tail_eq : forall SR N d,
  2 <= SR -> d < SR ->
  (N + d) / SR = rev_of SR N ((N + d) mod SR).
Proof.
  intros SR N d HSR Hd.
  pose proof (Nat.div_mod N SR ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound N SR ltac:(lia)) as Hmb.
  set (Q := N / SR) in *. set (R0 := N mod SR) in *.
  destruct (Nat.lt_ge_cases (R0 + d) SR) as [Hlt | Hge].
  - assert (E : N + d = SR * Q + (R0 + d)) by lia.
    assert (Hd1 : (N + d) / SR = Q) by (symmetry; apply Nat.div_unique with (r := R0 + d); lia).
    assert (Hm1 : (N + d) mod SR = R0 + d) by (symmetry; apply Nat.mod_unique with (q := Q); lia).
    rewrite Hd1, Hm1. unfold rev_of; fold Q R0.
    destruct (Nat.ltb_spec (R0 + d) R0); lia.
  - assert (E : N + d = SR * S Q + (R0 + d - SR)) by lia.
    assert (Hd1 : (N + d) / SR = S Q) by (symmetry; apply Nat.div_unique with (r := R0 + d - SR); lia).
    assert (Hm1 : (N + d) mod SR = R0 + d - SR) by (symmetry; apply Nat.mod_unique with (q := S Q); lia).
    rewrite Hd1, Hm1. unfold rev_of; fold Q R0.
    destruct (Nat.ltb_spec (R0 + d - SR) R0); lia.
Qed.

Lemma prev2_stage_neq : forall OP g,
  3 <= OP -> 2 <= g -> (g - 2) mod OP <> g mod OP.
Proof.
  intros OP g HOP Hg.
  destruct g as [|[|g']]; [lia | lia |].
  replace (S (S g') - 2) with g' by lia.
  destruct (div_mod_step OP g' ltac:(lia)) as [_ Hm1].
  destruct (div_mod_step OP (S g') ltac:(lia)) as [_ Hm2].
  rewrite Hm2, Hm1.
  pose proof (Nat.mod_upper_bound g' OP ltac:(lia)).
  destruct (Nat.eqb_spec (S (g' mod OP)) OP);
    destruct (Nat.eqb_spec (S 0) OP);
    destruct (Nat.eqb_spec (S (S (g' mod OP))) OP); lia.
Qed.

Lemma fold_left_tma_complete_slots : forall env_r env_ep m p xs st x,
  let st' := fold_left (fun acc s =>
    let sl := es_slots acc s in
    match sl_owner sl with
    | OwnerTma m' p' =>
        if (m' =? m) && (p' =? p)
        then upd_slot acc s (mk_slot_record (Some (env_r, env_ep)) [] VisBoth OwnerNone)
        else acc
    | _ => acc
    end) xs st in
  es_slots st' x =
  if nat_in_list x xs then
    match sl_owner (es_slots st x) with
    | OwnerTma m' p' =>
        if (m' =? m) && (p' =? p)
        then mk_slot_record (Some (env_r, env_ep)) [] VisBoth OwnerNone
        else es_slots st x
    | _ => es_slots st x
    end
  else es_slots st x.
Proof.
  intros env_r env_ep m p xs. induction xs as [|y xs IH]; intros st x; [reflexivity|].
  cbn [fold_left].
  assert (Hinl : nat_in_list x (y :: xs) = (y =? x) || nat_in_list x xs)
    by (unfold nat_in_list; cbn; rewrite Nat.eqb_sym; reflexivity).
  rewrite IH, Hinl.
  destruct (Nat.eqb_spec y x) as [-> | Hne].
  - cbn [orb].
    destruct (sl_owner (es_slots st x)) as [|?|m' p'|?|?|?] eqn:Eo;
      try (destruct (nat_in_list x xs); rewrite ?Eo; reflexivity).
    destruct ((m' =? m) && (p' =? p)) eqn:Ecmp.
    + destruct (nat_in_list x xs); cbn [es_slots upd_slot]; rewrite ?Nat.eqb_refl; reflexivity.
    + destruct (nat_in_list x xs); rewrite ?Eo, ?Ecmp; reflexivity.
  - cbn [orb].
    assert (Hupd : forall sl', es_slots (upd_slot st y sl') x = es_slots st x)
      by (intros sl'; cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq x y) ltac:(lia)); reflexivity).
    destruct (sl_owner (es_slots st y)) as [|?|m' p'|?|?|?]; try reflexivity.
    destruct ((m' =? m) && (p' =? p)); [rewrite !Hupd; reflexivity | reflexivity].
Qed.

Lemma fold_left_tma_complete_meta : forall env_r env_ep m p xs st,
  let st' := fold_left (fun acc s =>
    let sl := es_slots acc s in
    match sl_owner sl with
    | OwnerTma m' p' =>
        if (m' =? m) && (p' =? p)
        then upd_slot acc s (mk_slot_record (Some (env_r, env_ep)) [] VisBoth OwnerNone)
        else acc
    | _ => acc
    end) xs st in
  es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
  es_role_threads st' = es_role_threads st /\ es_roles st' = es_roles st /\
  es_mbars st' = es_mbars st /\ es_mbar_ids st' = es_mbar_ids st /\
  es_bars st' = es_bars st /\ es_syncs st' = es_syncs st /\ es_unfenced st' = es_unfenced st.
Proof.
  intros env_r env_ep m p xs. induction xs as [|y xs IH]; intros st; [repeat split|].
  cbn [fold_left].
  destruct (sl_owner (es_slots st y)) as [|?|m' p'|?|?|?]; try exact (IH st).
  destruct ((m' =? m) && (p' =? p)); [exact (IH _) | exact (IH st)].
Qed.

Lemma bar_sync_vc_outside : forall st ps q,
  ~ In q ps ->
  es_roles (bar_sync_apply st ps) q = es_roles st q.
Proof.
  intros st ps q Hni. unfold bar_sync_apply. cbv zeta.
  assert (Hf : forall (fv : role_state -> role_id -> vclock) l st0,
    ~ In q l ->
    es_roles (fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (fv (es_roles acc p) p))) l st0) q =
    es_roles st0 q).
  { intros fv l. induction l as [|y l IH]; intros st0 H; [reflexivity|].
    cbn [fold_left]. rewrite IH by (intro Hin; apply H; right; exact Hin).
    cbn; rewrite (proj2 (Nat.eqb_neq q y) ltac:(intro E; apply H; left; symmetry; exact E)); reflexivity. }
  set (st1 := fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (vc_inc p (rs_vc (es_roles acc p))))) ps (log_sync st ps)).
  set (merged := fold_left (fun acc p => vc_join acc (rs_vc (es_roles st1 p))) ps vc_empty).
  rewrite (Hf (fun _ _ => merged) ps st1 Hni).
  exact (Hf (fun rs p => vc_inc p (rs_vc rs)) ps (log_sync st ps) Hni).
Qed.

Lemma bar_sync_keeps_touched : forall st ps r,
  rs_wgmma_touched_regs (es_roles (bar_sync_apply st ps) r) = rs_wgmma_touched_regs (es_roles st r).
Proof.
  intros st ps r. unfold bar_sync_apply. cbv zeta.
  assert (Hf : forall (fv : role_state -> role_id -> vclock) l st0,
    rs_wgmma_touched_regs (es_roles (fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (fv (es_roles acc p) p))) l st0) r) =
    rs_wgmma_touched_regs (es_roles st0 r)).
  { intros fv l. induction l as [|y l IH]; intros st0; [reflexivity|].
    cbn [fold_left]. rewrite IH. cbn. destruct (Nat.eqb_spec r y) as [->|]; reflexivity. }
  set (st1 := fold_left (fun acc p => upd_role acc p (set_role_vc (es_roles acc p) (vc_inc p (rs_vc (es_roles acc p))))) ps (log_sync st ps)).
  set (merged := fold_left (fun acc p => vc_join acc (rs_vc (es_roles st1 p))) ps vc_empty).
  rewrite (Hf (fun _ _ => merged) ps st1).
  exact (Hf (fun rs p => vc_inc p (rs_vc rs)) ps (log_sync st ps)).
Qed.

(** Dummy [pc_ring_params] for reusing [PhasedRingDef.owner_eq_wgmma] with [n_roles = tr_n_ctas tp * 3]. *)
Definition tr_wgmma_rp (tp : tr_params) : pc_ring_params :=
  mk_pc_ring_params (tr_n_ctas tp * tr_n_roles_cta) 128 2 (tr_n_ctas tp * tr_S tp)
    (fun _ => []) 0 (tr_AR tp) false false (fun _ => None) (fun _ => []) false (fun _ => []).

(** ** 2. Finite Program Counters & Suffix Reconstruction *)

Inductive tr_prod_chunk_sub : Type :=
| TPPre (rem : list epoch_action)
| TPWait
| TPMid (rem : list epoch_action)
| TPExp
| TPTma0
| TPTma1
| TPTma2
| TPPost (rem : list epoch_action).

Inductive tr_prod_tail_sub : Type :=
| TPTailPre (rem : list epoch_action)
| TPTailWait
| TPTailPost (rem : list epoch_action).

Inductive tr_prod_pc : Type :=
| TPPInitSc (rem : list epoch_action)
| TPPMbar (idx : nat) (is_empty : bool)
| TPPFence
| TPPBar0
| TPPCSync0
| TPPPre (rem : list epoch_action)
| TPPChunk (g : nat) (sub : tr_prod_chunk_sub)
| TPPTail (d : nat) (sub : tr_prod_tail_sub)
| TPPPost (rem : list epoch_action)
| TPPCSyncEnd
| TPPDone.

Inductive tr_cons_chunk_sub : Type :=
| TCCPre (rem : list epoch_action)
| TCCWait1
| TCCBar1Pre
| TCCAfterW1 (rem : list epoch_action)
| TCCMbarWait
| TCCRdPre (rem : list epoch_action)
| TCCWrOpA
| TCCRdMid (rem : list epoch_action)
| TCCWrOpB
| TCCRdPost (rem : list epoch_action)
| TCCFenceProxy
| TCCArrL
| TCCArrR
| TCCBar1Post
| TCCPreWg (rem : list epoch_action)
| TCCWgFence
| TCCWgIss (rem : list epoch_action)
| TCCWgComm
| TCCPostWg (rem : list epoch_action)
| TCCPromoWait
| TCCPromoSc (rem : list epoch_action).

Inductive tr_cons_vote_sub : Type :=
| TCVPre (rem : list epoch_action)
| TCVStA
| TCVStB
| TCVBar1
| TCVRdA
| TCVRdB0
| TCVRdB1
| TCVPost (rem : list epoch_action).

Inductive tr_epi_sub : Type :=
| TEISc (rem : list epoch_action)
| TEIBulkPre (rem wr_sc post_sc : list epoch_action)
| TEIBulkWait (wr_sc post_sc : list epoch_action)
| TEIBulkBar1 (wr_sc post_sc : list epoch_action)
| TEIBulkWrSc (rem post_sc : list epoch_action)
| TEIBulkWr (post_sc : list epoch_action)
| TEIBulkFence (post_sc : list epoch_action)
| TEIBulkBar2 (post_sc : list epoch_action)
| TEIBulkIssue (post_sc : list epoch_action)
| TEIBulkCommit (post_sc : list epoch_action)
| TEIBulkPost (rem : list epoch_action).

Inductive tr_cons_pc : Type :=
| TCPInitSc (rem : list epoch_action)
| TCPBar0
| TCPCSync0
| TCPPre (rem : list epoch_action)
| TCPTilePre (t : nat) (rem : list epoch_action)
| TCPChunk (t ck : nat) (sub : tr_cons_chunk_sub)
| TCPTileDrain (t : nat)
| TCPVote (t : nat) (sub : tr_cons_vote_sub)
| TCPEpi (t : nat) (sub : option tr_epi_sub) (rem_its : list tr_epi_item)
| TCPTailBulkWait
| TCPPost (rem : list epoch_action)
| TCPCSyncEnd
| TCPDone.

Section TrSafeDef.
  Variable tp : tr_params.
  Variable P : tr_program.
  Hypothesis Hwf : tr_wf tp.
  Hypothesis Hpok : tr_program_ok tp P.

  Let NC := tr_n_ctas tp.
  Let SR := tr_SR tp.
  Let OP := tr_OP tp.
  Let S_ := tr_S tp.
  Let M_ := tr_n_mbars_cta tp.
  Let B_ := tr_n_bars_cta.
  Let T := trp_T P.
  Let C := trp_C P.
  Let N := T * C.
  Let L := tr_layout tp.
  Let env_r := NC * tr_n_roles_cta.
  Let wrp := tr_wgmma_rp tp.
  Let cl_end : list epoch_action := if tr_clustered tp then [csync L] else [].
  Let B_per_tile : nat := if tr_split tp then C + 1 else 2 * C + 1.

  (** Unified readiness: [cluster_ready] when clustered, [bridge_ready] when 1-CTA. *)
  Definition tr_ready (st : epoch_state) (p : role_progs) (a : epoch_action) (p' : role_progs) : Prop :=
    if tr_clustered tp then cluster_ready st p a p' else bridge_ready st p a p'.

  (** ** Suffix reconstruction *)

  Definition prod_tail_from (k d : nat) : list epoch_action :=
    flat_map (fun d' => tr_prod_tail_step tp P k d') (seq d (SR - d)) ++
    trp_prod_post P k ++ cl_end.

  Definition prod_chunks_from (k g : nat) : list epoch_action :=
    flat_map (fun g' => tr_prod_chunk_acts tp P k g') (seq g (N - g)) ++
    prod_tail_from k 0.

  Definition prod_pc_acts (k : nat) (pc : tr_prod_pc) : list epoch_action :=
    let pr := tr_prod k in
    let after_bar0 := (if tr_clustered tp then [csync L] else []) ++ tr_prod_body tp P k ++ cl_end in
    match pc with
    | TPPInitSc rem => rem ++ tr_mbar_init_acts tp k ++ tr_bar0 k :: after_bar0
    | TPPMbar idx is_empty =>
        (if is_empty then [ActMbarInit pr (tr_mempty tp k idx) (tr_empty_arrivals tp)]
         else [ActMbarInit pr (tr_mfull tp k idx) 1;
               ActMbarInit pr (tr_mempty tp k idx) (tr_empty_arrivals tp)]) ++
        flat_map (fun r =>
          [ActMbarInit pr (tr_mfull tp k r) 1;
           ActMbarInit pr (tr_mempty tp k r) (tr_empty_arrivals tp)]) (seq (S idx) (SR - S idx)) ++
        ActFenceMbarInit pr :: tr_bar0 k :: after_bar0
    | TPPFence => ActFenceMbarInit pr :: tr_bar0 k :: after_bar0
    | TPPBar0 => tr_bar0 k :: after_bar0
    | TPPCSync0 => csync L :: tr_prod_body tp P k ++ cl_end
    | TPPPre rem => rem ++ prod_chunks_from k 0
    | TPPChunk g sub =>
        let r := g mod SR in
        let q := g / SR in
        let rest := prod_chunks_from k (S g) in
        match sub with
        | TPPre rem =>
            rem ++ [ActMbarTryWait pr (tr_mempty tp k r) (negb (Nat.odd q)) true] ++
            trp_prod_chunk_mid P k g ++
            [ActMbarExpectTx pr (tr_mfull tp k r) (tr_full_tx tp) true] ++
            tr_prod_tma_acts tp k r ++ trp_prod_chunk_post P k g ++ rest
        | TPWait =>
            ActMbarTryWait pr (tr_mempty tp k r) (negb (Nat.odd q)) true ::
            trp_prod_chunk_mid P k g ++
            [ActMbarExpectTx pr (tr_mfull tp k r) (tr_full_tx tp) true] ++
            tr_prod_tma_acts tp k r ++ trp_prod_chunk_post P k g ++ rest
        | TPMid rem =>
            rem ++ [ActMbarExpectTx pr (tr_mfull tp k r) (tr_full_tx tp) true] ++
            tr_prod_tma_acts tp k r ++ trp_prod_chunk_post P k g ++ rest
        | TPExp =>
            ActMbarExpectTx pr (tr_mfull tp k r) (tr_full_tx tp) true ::
            tr_prod_tma_acts tp k r ++ trp_prod_chunk_post P k g ++ rest
        | TPTma0 =>
            tr_prod_tma_acts tp k r ++ trp_prod_chunk_post P k g ++ rest
        | TPTma1 =>
            (if tr_clustered tp then
               [ActMbarTmaIssue pr (tr_mfull tp k r) [tr_slot tp k (tr_rawB_of_loc tp k r)];
                ActMbarTmaIssue pr (tr_mfull tp (1 - k) r) [tr_slot tp (1 - k) (tr_rawB_of_loc tp k r)]]
             else
               [ActMbarTmaIssue pr (tr_mfull tp k r) [tr_slot tp k (tr_rawB0_loc tp r)]]) ++
            trp_prod_chunk_post P k g ++ rest
        | TPTma2 =>
            ActMbarTmaIssue pr (tr_mfull tp (1 - k) r) [tr_slot tp (1 - k) (tr_rawB_of_loc tp k r)] ::
            trp_prod_chunk_post P k g ++ rest
        | TPPost rem => rem ++ rest
        end
    | TPPTail d sub =>
        let qg := N + d in
        let r := qg mod SR in
        let q := qg / SR in
        let rest := prod_tail_from k (S d) in
        match sub with
        | TPTailPre rem =>
            rem ++ [ActMbarTryWait pr (tr_mempty tp k r) (negb (Nat.odd q)) true] ++
            trp_prod_tail_post P k d ++ rest
        | TPTailWait =>
            ActMbarTryWait pr (tr_mempty tp k r) (negb (Nat.odd q)) true ::
            trp_prod_tail_post P k d ++ rest
        | TPTailPost rem => rem ++ rest
        end
    | TPPPost rem => rem ++ cl_end
    | TPPCSyncEnd => [csync L]
    | TPPDone => []
    end.

  Definition cons_end_acts (k c : nat) : list epoch_action :=
    (if tr_store tp then [ActBulkWait (tr_role k c) 0] else []) ++
    trp_cons_post P k c ++ cl_end.

  Definition cons_tiles_from (k c t : nat) : list epoch_action :=
    flat_map (fun t' => tr_cons_tile_acts tp P k c t') (seq t (T - t)) ++
    cons_end_acts k c.

  Definition cons_tile_after_chunks (k c t : nat) : list epoch_action :=
    (if negb (tr_split tp) then [ActWgmmaWait (tr_role k c) 0] else []) ++
    tr_cons_vote_acts tp P k c t ++
    flat_map (tr_epi_item_acts tp k c) (trp_cons_tile_epi P k c t) ++
    cons_tiles_from k c (S t).

  Definition cons_chunks_from (k c t ck : nat) : list epoch_action :=
    flat_map (fun ck' => tr_cons_chunk_acts tp P k c t ck') (seq ck (C - ck)) ++
    cons_tile_after_chunks k c t.

  Definition epi_sub_acts (k c : nat) (sub : tr_epi_sub) : list epoch_action :=
    let rid := tr_role k c in
    let bslot := tr_bulk_slot tp k c in
    let cbar := tr_cons_bar k c in
    match sub with
    | TEISc rem => rem
    | TEIBulkPre rem wr_sc post_sc =>
        rem ++ [ActBulkWait rid 0; ActBarSync cbar [rid] 128] ++ wr_sc ++
        [ActGenericWrite rid bslot; ActFenceProxyAsync rid false; ActBarSync cbar [rid] 128;
         ActBulkStoreIssue rid [bslot]; ActBulkCommit rid] ++ post_sc
    | TEIBulkWait wr_sc post_sc =>
        [ActBulkWait rid 0; ActBarSync cbar [rid] 128] ++ wr_sc ++
        [ActGenericWrite rid bslot; ActFenceProxyAsync rid false; ActBarSync cbar [rid] 128;
         ActBulkStoreIssue rid [bslot]; ActBulkCommit rid] ++ post_sc
    | TEIBulkBar1 wr_sc post_sc =>
        ActBarSync cbar [rid] 128 :: wr_sc ++
        [ActGenericWrite rid bslot; ActFenceProxyAsync rid false; ActBarSync cbar [rid] 128;
         ActBulkStoreIssue rid [bslot]; ActBulkCommit rid] ++ post_sc
    | TEIBulkWrSc rem post_sc =>
        rem ++ [ActGenericWrite rid bslot; ActFenceProxyAsync rid false; ActBarSync cbar [rid] 128;
                ActBulkStoreIssue rid [bslot]; ActBulkCommit rid] ++ post_sc
    | TEIBulkWr post_sc =>
        [ActGenericWrite rid bslot; ActFenceProxyAsync rid false; ActBarSync cbar [rid] 128;
         ActBulkStoreIssue rid [bslot]; ActBulkCommit rid] ++ post_sc
    | TEIBulkFence post_sc =>
        [ActFenceProxyAsync rid false; ActBarSync cbar [rid] 128;
         ActBulkStoreIssue rid [bslot]; ActBulkCommit rid] ++ post_sc
    | TEIBulkBar2 post_sc =>
        [ActBarSync cbar [rid] 128; ActBulkStoreIssue rid [bslot]; ActBulkCommit rid] ++ post_sc
    | TEIBulkIssue post_sc =>
        [ActBulkStoreIssue rid [bslot]; ActBulkCommit rid] ++ post_sc
    | TEIBulkCommit post_sc => ActBulkCommit rid :: post_sc
    | TEIBulkPost rem => rem
    end.

  Definition cons_chunk_sub_acts (k c t ck : nat) (sub : tr_cons_chunk_sub) : list epoch_action :=
    let rid := tr_role k c in
    let g := t * C + ck in
    let r := g mod SR in
    let s := g mod OP in
    let q := g / SR in
    let rest := cons_chunks_from k c t (S ck) in
    let promo := if tr_do_promo tp C ck then [ActWgmmaWait rid 0] ++ trp_cons_chunk_promo P k c t ck else [] in
    let after_bar1post :=
      trp_cons_chunk_pre_wg P k c t ck ++ [ActWgmmaFence rid] ++
      trp_cons_chunk_iss P k c t ck ++ [ActWgmmaCommit rid] ++
      trp_cons_chunk_post_wg P k c t ck ++ promo ++ rest in
    let arr_tail :=
      [ActFenceProxyAsync rid false; ActMbarArrive rid (tr_mempty tp k r) 1 false] ++
      (if tr_clustered tp then [ActMbarArriveWarps rid (tr_mempty tp (1 - k) r)] else []) ++
      tr_bar1 k :: after_bar1post in
    let rd_tail :=
      trp_cons_rd_pre P k c t ck ++
      [ActGenericWrite rid (tr_slot tp k (tr_opA_loc tp c s))] ++
      trp_cons_rd_mid P k c t ck ++
      [ActGenericWrite rid (tr_slot tp k (tr_opB_loc tp c s))] ++
      trp_cons_rd_post P k c t ck ++ arr_tail in
    let after_w1_tail :=
      trp_cons_chunk_after_w1 P k c t ck ++
      ActMbarTryWait rid (tr_mfull tp k r) (Nat.odd q) false :: rd_tail in
    match sub with
    | TCCPre rem =>
        rem ++ ActWgmmaWait rid 1 :: (if negb (tr_split tp) then [tr_bar1 k] else []) ++ after_w1_tail
    | TCCWait1 =>
        ActWgmmaWait rid 1 :: (if negb (tr_split tp) then [tr_bar1 k] else []) ++ after_w1_tail
    | TCCBar1Pre => tr_bar1 k :: after_w1_tail
    | TCCAfterW1 rem => rem ++ ActMbarTryWait rid (tr_mfull tp k r) (Nat.odd q) false :: rd_tail
    | TCCMbarWait => ActMbarTryWait rid (tr_mfull tp k r) (Nat.odd q) false :: rd_tail
    | TCCRdPre rem =>
        rem ++ [ActGenericWrite rid (tr_slot tp k (tr_opA_loc tp c s))] ++
        trp_cons_rd_mid P k c t ck ++
        [ActGenericWrite rid (tr_slot tp k (tr_opB_loc tp c s))] ++
        trp_cons_rd_post P k c t ck ++ arr_tail
    | TCCWrOpA =>
        ActGenericWrite rid (tr_slot tp k (tr_opA_loc tp c s)) ::
        trp_cons_rd_mid P k c t ck ++
        [ActGenericWrite rid (tr_slot tp k (tr_opB_loc tp c s))] ++
        trp_cons_rd_post P k c t ck ++ arr_tail
    | TCCRdMid rem =>
        rem ++ [ActGenericWrite rid (tr_slot tp k (tr_opB_loc tp c s))] ++
        trp_cons_rd_post P k c t ck ++ arr_tail
    | TCCWrOpB =>
        ActGenericWrite rid (tr_slot tp k (tr_opB_loc tp c s)) ::
        trp_cons_rd_post P k c t ck ++ arr_tail
    | TCCRdPost rem => rem ++ arr_tail
    | TCCFenceProxy => arr_tail
    | TCCArrL =>
        ActMbarArrive rid (tr_mempty tp k r) 1 false ::
        (if tr_clustered tp then [ActMbarArriveWarps rid (tr_mempty tp (1 - k) r)] else []) ++
        tr_bar1 k :: after_bar1post
    | TCCArrR =>
        ActMbarArriveWarps rid (tr_mempty tp (1 - k) r) :: tr_bar1 k :: after_bar1post
    | TCCBar1Post => tr_bar1 k :: after_bar1post
    | TCCPreWg rem =>
        rem ++ ActWgmmaFence rid :: trp_cons_chunk_iss P k c t ck ++
        ActWgmmaCommit rid :: trp_cons_chunk_post_wg P k c t ck ++ promo ++ rest
    | TCCWgFence =>
        ActWgmmaFence rid :: trp_cons_chunk_iss P k c t ck ++
        ActWgmmaCommit rid :: trp_cons_chunk_post_wg P k c t ck ++ promo ++ rest
    | TCCWgIss rem =>
        rem ++ ActWgmmaCommit rid :: trp_cons_chunk_post_wg P k c t ck ++ promo ++ rest
    | TCCWgComm =>
        ActWgmmaCommit rid :: trp_cons_chunk_post_wg P k c t ck ++ promo ++ rest
    | TCCPostWg rem => rem ++ promo ++ rest
    | TCCPromoWait => ActWgmmaWait rid 0 :: trp_cons_chunk_promo P k c t ck ++ rest
    | TCCPromoSc rem => rem ++ rest
    end.

  Definition cons_vote_sub_acts (k c t : nat) (sub : tr_cons_vote_sub) : list epoch_action :=
    let rid := tr_role k c in
    let p := t mod 2 in
    let gen := S t in
    let tail :=
      flat_map (tr_epi_item_acts tp k c) (trp_cons_tile_epi P k c t) ++
      cons_tiles_from k c (S t) in
    match sub with
    | TCVPre rem =>
        rem ++
        [ActVoteStore rid (tr_slot tp k (tr_voteA_loc tp c p)) 4 gen false;
         ActVoteStore rid (tr_slot tp k (tr_voteB_loc tp c p)) 4 gen false;
         tr_bar1 k;
         ActVoteRead rid (tr_slot tp k (tr_voteA_loc tp c p)) 4 gen;
         ActVoteRead rid (tr_slot tp k (tr_voteB0_loc tp p)) 4 gen;
         ActVoteRead rid (tr_slot tp k (tr_voteB1_loc tp p)) 4 gen] ++
        trp_cons_vote_post P k c t ++ tail
    | TCVStA =>
        [ActVoteStore rid (tr_slot tp k (tr_voteA_loc tp c p)) 4 gen false;
         ActVoteStore rid (tr_slot tp k (tr_voteB_loc tp c p)) 4 gen false;
         tr_bar1 k;
         ActVoteRead rid (tr_slot tp k (tr_voteA_loc tp c p)) 4 gen;
         ActVoteRead rid (tr_slot tp k (tr_voteB0_loc tp p)) 4 gen;
         ActVoteRead rid (tr_slot tp k (tr_voteB1_loc tp p)) 4 gen] ++
        trp_cons_vote_post P k c t ++ tail
    | TCVStB =>
        [ActVoteStore rid (tr_slot tp k (tr_voteB_loc tp c p)) 4 gen false;
         tr_bar1 k;
         ActVoteRead rid (tr_slot tp k (tr_voteA_loc tp c p)) 4 gen;
         ActVoteRead rid (tr_slot tp k (tr_voteB0_loc tp p)) 4 gen;
         ActVoteRead rid (tr_slot tp k (tr_voteB1_loc tp p)) 4 gen] ++
        trp_cons_vote_post P k c t ++ tail
    | TCVBar1 =>
        [tr_bar1 k;
         ActVoteRead rid (tr_slot tp k (tr_voteA_loc tp c p)) 4 gen;
         ActVoteRead rid (tr_slot tp k (tr_voteB0_loc tp p)) 4 gen;
         ActVoteRead rid (tr_slot tp k (tr_voteB1_loc tp p)) 4 gen] ++
        trp_cons_vote_post P k c t ++ tail
    | TCVRdA =>
        [ActVoteRead rid (tr_slot tp k (tr_voteA_loc tp c p)) 4 gen;
         ActVoteRead rid (tr_slot tp k (tr_voteB0_loc tp p)) 4 gen;
         ActVoteRead rid (tr_slot tp k (tr_voteB1_loc tp p)) 4 gen] ++
        trp_cons_vote_post P k c t ++ tail
    | TCVRdB0 =>
        [ActVoteRead rid (tr_slot tp k (tr_voteB0_loc tp p)) 4 gen;
         ActVoteRead rid (tr_slot tp k (tr_voteB1_loc tp p)) 4 gen] ++
        trp_cons_vote_post P k c t ++ tail
    | TCVRdB1 =>
        ActVoteRead rid (tr_slot tp k (tr_voteB1_loc tp p)) 4 gen ::
        trp_cons_vote_post P k c t ++ tail
    | TCVPost rem => rem ++ tail
    end.

  Definition cons_pc_acts (k c : nat) (pc : tr_cons_pc) : list epoch_action :=
    let rid := tr_role k c in
    let after_bar0 := (if tr_clustered tp then [csync L] else []) ++ tr_cons_body tp P k c ++ cl_end in
    match pc with
    | TCPInitSc rem => rem ++ tr_bar0 k :: after_bar0
    | TCPBar0 => tr_bar0 k :: after_bar0
    | TCPCSync0 => csync L :: tr_cons_body tp P k c ++ cl_end
    | TCPPre rem => rem ++ cons_tiles_from k c 0
    | TCPTilePre t rem => rem ++ cons_chunks_from k c t 0
    | TCPChunk t ck sub => cons_chunk_sub_acts k c t ck sub
    | TCPTileDrain t =>
        ActWgmmaWait rid 0 :: tr_cons_vote_acts tp P k c t ++
        flat_map (tr_epi_item_acts tp k c) (trp_cons_tile_epi P k c t) ++
        cons_tiles_from k c (S t)
    | TCPVote t sub => cons_vote_sub_acts k c t sub
    | TCPEpi t sub rem_its =>
        (match sub with Some sb => epi_sub_acts k c sb | None => [] end) ++
        flat_map (tr_epi_item_acts tp k c) rem_its ++ cons_tiles_from k c (S t)
    | TCPTailBulkWait => ActBulkWait rid 0 :: trp_cons_post P k c ++ cl_end
    | TCPPost rem => rem ++ cl_end
    | TCPCSyncEnd => [csync L]
    | TCPDone => []
    end.

  (** ** 3. Progress Counters Extracted from PCs *)

  Definition tpp_in_init (pc : tr_prod_pc) : bool :=
    match pc with TPPInitSc _ | TPPMbar _ _ | TPPFence | TPPBar0 | TPPCSync0 => true | _ => false end.

  Definition tcp_in_init (pc : tr_cons_pc) : bool :=
    match pc with TCPInitSc _ | TCPBar0 | TCPCSync0 => true | _ => false end.

  Definition tpp_init_done (pc : tr_prod_pc) (r : nat) (is_empty : bool) : bool :=
    match pc with
    | TPPInitSc _ => false
    | TPPMbar idx e => (r <? idx) || ((r =? idx) && negb is_empty && e)
    | _ => true
    end.

  Definition tpp_fenced_init (pc : tr_prod_pc) : bool :=
    match pc with TPPInitSc _ | TPPMbar _ _ | TPPFence => false | _ => true end.

  Definition tpp_past_bar0 (pc : tr_prod_pc) : bool :=
    match pc with TPPInitSc _ | TPPMbar _ _ | TPPFence | TPPBar0 => false | _ => true end.

  Definition tcp_past_bar0 (pc : tr_cons_pc) : bool :=
    match pc with TCPInitSc _ | TCPBar0 => false | _ => true end.

  Definition tpp_g (pc : tr_prod_pc) : nat :=
    match pc with
    | TPPChunk g _ => g
    | TPPTail _ _ | TPPPost _ | TPPCSyncEnd | TPPDone => N
    | _ => 0
    end.

  Definition tpp_past_wait (pc : tr_prod_pc) : bool :=
    match pc with TPPChunk _ (TPMid _ | TPExp | TPTma0 | TPTma1 | TPTma2 | TPPost _) => true | _ => false end.

  Definition tpp_past_exp (pc : tr_prod_pc) : bool :=
    match pc with TPPChunk _ (TPTma0 | TPTma1 | TPTma2 | TPPost _) => true | _ => false end.

  Definition tpp_issued_rawA (pc : tr_prod_pc) : bool :=
    match pc with TPPChunk _ (TPTma1 | TPTma2 | TPPost _) => true | _ => false end.

  Definition tpp_issued_ownB (pc : tr_prod_pc) : bool :=
    match pc with TPPChunk _ (TPTma2 | TPPost _) => true | _ => false end.

  Definition tpp_issued_peerB (pc : tr_prod_pc) : bool :=
    match pc with TPPChunk _ (TPPost _) => true | _ => false end.

  Definition tpp_started (pc : tr_prod_pc) (r : nat) : nat :=
    rev_of SR (tpp_g pc) r + (if (tpp_g pc mod SR =? r) && tpp_past_wait pc then 1 else 0).

  Definition tpp_exp (pc : tr_prod_pc) (r : nat) : nat :=
    rev_of SR (tpp_g pc) r + (if (tpp_g pc mod SR =? r) && tpp_past_exp pc then 1 else 0).

  Definition tpp_leg_rawA (pc : tr_prod_pc) (r : nat) : nat :=
    rev_of SR (tpp_g pc) r + (if (tpp_g pc mod SR =? r) && tpp_issued_rawA pc then 1 else 0).

  Definition tpp_leg_ownB (pc : tr_prod_pc) (r : nat) : nat :=
    rev_of SR (tpp_g pc) r + (if (tpp_g pc mod SR =? r) && tpp_issued_ownB pc then 1 else 0).

  Definition tpp_leg_peerB (pc : tr_prod_pc) (r : nat) : nat :=
    rev_of SR (tpp_g pc) r + (if (tpp_g pc mod SR =? r) && tpp_issued_peerB pc then 1 else 0).

  (** Consumer [bar1] epoch: advances by 1 ONLY at [tr_bar1 k]. *)
  Definition bar1_epoch (pc : tr_cons_pc) : nat :=
    match pc with
    | TCPInitSc _ | TCPBar0 | TCPCSync0 | TCPPre _ => 0
    | TCPTilePre t _ => t * B_per_tile
    | TCPChunk t ck sub =>
        t * B_per_tile +
        if tr_split tp then
          match sub with
          | TCCPreWg _ | TCCWgFence | TCCWgIss _ | TCCWgComm | TCCPostWg _ | TCCPromoWait | TCCPromoSc _ => S ck
          | _ => ck
          end
        else
          match sub with
          | TCCPre _ | TCCWait1 | TCCBar1Pre => 2 * ck
          | TCCPreWg _ | TCCWgFence | TCCWgIss _ | TCCWgComm | TCCPostWg _ | TCCPromoWait | TCCPromoSc _ => 2 * ck + 2
          | _ => 2 * ck + 1
          end
    | TCPTileDrain t => t * B_per_tile + (if tr_split tp then C else 2 * C)
    | TCPVote t sub =>
        match sub with
        | TCVPre _ | TCVStA | TCVStB | TCVBar1 => t * B_per_tile + (if tr_split tp then C else 2 * C)
        | TCVRdA | TCVRdB0 | TCVRdB1 | TCVPost _ => S t * B_per_tile
        end
    | TCPEpi t _ _ => S t * B_per_tile
    | TCPTailBulkWait | TCPPost _ | TCPCSyncEnd | TCPDone => T * B_per_tile
    end.

  (** Consumer raw-ring progress counters. *)
  Definition c_entered (pc : tr_cons_pc) (r : nat) : nat :=
    match pc with
    | TCPInitSc _ | TCPBar0 | TCPCSync0 | TCPPre _ => 0
    | TCPTilePre t _ => rev_of SR (t * C) r
    | TCPChunk t ck sub =>
        match sub with
        | TCCPre _ | TCCWait1 | TCCBar1Pre | TCCAfterW1 _ | TCCMbarWait => rev_of SR (t * C + ck) r
        | _ => rev_of SR (S (t * C + ck)) r
        end
    | TCPTileDrain t | TCPVote t _ | TCPEpi t _ _ => rev_of SR (S t * C) r
    | TCPTailBulkWait | TCPPost _ | TCPCSyncEnd | TCPDone => rev_of SR N r
    end.

  Definition c_fenced (pc : tr_cons_pc) (r : nat) : nat :=
    match pc with
    | TCPInitSc _ | TCPBar0 | TCPCSync0 | TCPPre _ => 0
    | TCPTilePre t _ => rev_of SR (t * C) r
    | TCPChunk t ck sub =>
        match sub with
        | TCCArrL | TCCArrR | TCCBar1Post | TCCPreWg _ | TCCWgFence | TCCWgIss _
        | TCCWgComm | TCCPostWg _ | TCCPromoWait | TCCPromoSc _ => rev_of SR (S (t * C + ck)) r
        | _ => rev_of SR (t * C + ck) r
        end
    | TCPTileDrain t | TCPVote t _ | TCPEpi t _ _ => rev_of SR (S t * C) r
    | TCPTailBulkWait | TCPPost _ | TCPCSyncEnd | TCPDone => rev_of SR N r
    end.

  Definition c_arrL (pc : tr_cons_pc) (r : nat) : nat :=
    match pc with
    | TCPInitSc _ | TCPBar0 | TCPCSync0 | TCPPre _ => 0
    | TCPTilePre t _ => rev_of SR (t * C) r
    | TCPChunk t ck sub =>
        match sub with
        | TCCArrR | TCCBar1Post | TCCPreWg _ | TCCWgFence | TCCWgIss _
        | TCCWgComm | TCCPostWg _ | TCCPromoWait | TCCPromoSc _ => rev_of SR (S (t * C + ck)) r
        | _ => rev_of SR (t * C + ck) r
        end
    | TCPTileDrain t | TCPVote t _ | TCPEpi t _ _ => rev_of SR (S t * C) r
    | TCPTailBulkWait | TCPPost _ | TCPCSyncEnd | TCPDone => rev_of SR N r
    end.

  Definition c_arrR (pc : tr_cons_pc) (r : nat) : nat :=
    match pc with
    | TCPInitSc _ | TCPBar0 | TCPCSync0 | TCPPre _ => 0
    | TCPTilePre t _ => rev_of SR (t * C) r
    | TCPChunk t ck sub =>
        match sub with
        | TCCBar1Post | TCCPreWg _ | TCCWgFence | TCCWgIss _
        | TCCWgComm | TCCPostWg _ | TCCPromoWait | TCCPromoSc _ => rev_of SR (S (t * C + ck)) r
        | _ => rev_of SR (t * C + ck) r
        end
    | TCPTileDrain t | TCPVote t _ | TCPEpi t _ _ => rev_of SR (S t * C) r
    | TCPTailBulkWait | TCPPost _ | TCPCSyncEnd | TCPDone => rev_of SR N r
    end.

  (** Active raw-reading window (where [(rid, raw_slot)] may appear in [es_unfenced]). *)
  Definition cons_reading_raw (pc : tr_cons_pc) (r : nat) : bool :=
    match pc with
    | TCPChunk t ck (TCCRdPre _ | TCCWrOpA | TCCRdMid _ | TCCWrOpB | TCCRdPost _ | TCCFenceProxy) =>
        (t * C + ck) mod SR =? r
    | _ => false
    end.

  (** Consumer WGMMA queue & pending operand stage trackers. *)
  Definition cons_wgmma_queued (pc : tr_cons_pc) : list nat :=
    match pc with
    | TCPChunk t ck sub =>
        let g := t * C + ck in
        let prev_q := if (ck =? 0) || tr_do_promo tp C (ck - 1) then [] else [(g - 1) mod OP] in
        let pre_w1_q :=
          if (ck =? 0) || tr_do_promo tp C (ck - 1) then []
          else if (ck =? 1) || tr_do_promo tp C (ck - 2) then [(g - 1) mod OP]
          else [(g - 2) mod OP; (g - 1) mod OP] in
        match sub with
        | TCCPre _ | TCCWait1 => pre_w1_q
        | TCCPostWg _ | TCCPromoWait => prev_q ++ [g mod OP]
        | TCCPromoSc _ => []
        | _ => prev_q
        end
    | TCPTileDrain t =>
        let g_end := S t * C in
        if C =? 1 then [(g_end - 1) mod OP] else [(g_end - 2) mod OP; (g_end - 1) mod OP]
    | _ => []
    end.

  Definition cons_wgmma_pending (pc : tr_cons_pc) : option nat :=
    match pc with
    | TCPChunk t ck (TCCWgIss _ | TCCWgComm) => Some ((t * C + ck) mod OP)
    | _ => None
    end.

  (** Operand stage just retired in the current [bar1_epoch] (before the next [bar1]). *)
  Definition op_just_retired (pc : tr_cons_pc) (s : nat) : bool :=
    match pc with
    | TCPChunk t ck sub =>
        let g := t * C + ck in
        if tr_split tp then
          match sub with
          | TCCAfterW1 _ | TCCMbarWait | TCCRdPre _ | TCCWrOpA | TCCRdMid _ | TCCWrOpB
          | TCCRdPost _ | TCCFenceProxy | TCCArrL | TCCArrR | TCCBar1Post =>
              (negb (ck =? 0) && negb (ck =? 1) && ((g - 2) mod OP =? s)) ||
              (negb (ck =? 0) && tr_do_promo tp C (ck - 1) &&
                (((g - 1) mod OP =? s) || (negb (ck =? 1) && ((g - 2) mod OP =? s))))
          | TCCPre _ | TCCWait1 =>
              negb (ck =? 0) && tr_do_promo tp C (ck - 1) &&
                (((g - 1) mod OP =? s) || (negb (ck =? 1) && ((g - 2) mod OP =? s)))
          | TCCPromoSc _ => (g mod OP =? s) || (negb (ck =? 0) && ((g - 1) mod OP =? s))
          | _ => false
          end
        else
          match sub with
          | TCCBar1Pre => negb (ck =? 0) && negb (ck =? 1) && ((g - 2) mod OP =? s)
          | _ => false
          end
    | TCPVote t (TCVPre _ | TCVStA | TCVStB | TCVBar1) => true
    | _ => false
    end.

  (** Operand slot currently written in the active chunk before [TCCBar1Post]. *)
  Definition op_just_written (pc : tr_cons_pc) (isB : bool) (s : nat) : bool :=
    match pc with
    | TCPChunk t ck sub =>
        ((t * C + ck) mod OP =? s) &&
        match sub with
        | TCCRdMid _ | TCCWrOpB => negb isB
        | TCCRdPost _ | TCCFenceProxy | TCCArrL | TCCArrR | TCCBar1Post => true
        | _ => false
        end
    | _ => false
    end.

  Definition op_fenced_since_write (pc : tr_cons_pc) (s : nat) : bool :=
    match pc with
    | TCPChunk t ck (TCCArrL | TCCArrR | TCCBar1Post) => (t * C + ck) mod OP =? s
    | _ => false
    end.

  (** Number of chunks where consumer has already written [opA] / [opB]. *)
  Definition c_g_written (pc : tr_cons_pc) (isB : bool) : nat :=
    match pc with
    | TCPInitSc _ | TCPBar0 | TCPCSync0 | TCPPre _ => 0
    | TCPTilePre t _ => t * C
    | TCPChunk t ck sub =>
        match sub with
        | TCCPre _ | TCCWait1 | TCCBar1Pre | TCCAfterW1 _ | TCCMbarWait | TCCRdPre _ | TCCWrOpA =>
            t * C + ck
        | TCCRdMid _ | TCCWrOpB =>
            if isB then t * C + ck else S (t * C + ck)
        | _ => S (t * C + ck)
        end
    | TCPTileDrain t | TCPVote t _ | TCPEpi t _ _ => S t * C
    | TCPTailBulkWait | TCPPost _ | TCPCSyncEnd | TCPDone => N
    end.

  (** Double-buffered vote generation tracker: largest [S t'] with [t' < t] and [t' mod 2 = p], or [0]. *)
  Definition prev_vote_gen (t p : nat) : nat :=
    if t =? 0 then 0
    else if (t - 1) mod 2 =? p then t
    else if t =? 1 then 0
    else t - 1.

  Definition vote_gen (pc : tr_cons_pc) (p : nat) (isB : bool) : nat :=
    match pc with
    | TCPInitSc _ | TCPBar0 | TCPCSync0 | TCPPre _ => 0
    | TCPTilePre t _ | TCPChunk t _ _ | TCPTileDrain t => prev_vote_gen t p
    | TCPVote t sub =>
        if (t mod 2 =? p) &&
           match sub with
           | TCVPre _ | TCVStA => false
           | TCVStB => negb isB
           | _ => true
           end
        then S t
        else prev_vote_gen t p
    | TCPEpi t _ _ => prev_vote_gen (S t) p
    | TCPTailBulkWait | TCPPost _ | TCPCSyncEnd | TCPDone => prev_vote_gen T p
    end.

  Definition vote_pre_bar1 (pc : tr_cons_pc) (t' : nat) (isB : bool) : bool :=
    match pc with
    | TCPVote t TCVStB => negb isB && (t =? t')
    | TCPVote t TCVBar1 => t =? t'
    | _ => false
    end.

  (** Consumer private bulk-store stage inside [TrEpiBulk]. *)
  Definition cons_bulk_stage (pc : tr_cons_pc) : nat :=
    match pc with
    | TCPEpi _ (Some (TEIBulkBar1 _ _ | TEIBulkWrSc _ _ | TEIBulkWr _)) _ => 1
    | TCPEpi _ (Some (TEIBulkFence _)) _ => 2
    | TCPEpi _ (Some (TEIBulkBar2 _ | TEIBulkIssue _)) _ => 3
    | TCPEpi _ (Some (TEIBulkCommit _)) _ => 4
    | _ => 0
    end.

  (** ** 4. PC Well-Formedness *)

  Definition ppc_wf (k : nat) (pc : tr_prod_pc) : Prop :=
    let pr := tr_prod k in
    match pc with
    | TPPInitSc rem => forallb (is_sc_r pr) rem = true
    | TPPMbar idx _ => idx < SR
    | TPPFence | TPPBar0 | TPPDone => True
    | TPPCSync0 | TPPCSyncEnd => tr_clustered tp = true
    | TPPPre rem | TPPPost rem => forallb (is_sc_r pr) rem = true
    | TPPChunk g sub =>
        g < N /\
        match sub with
        | TPPre rem | TPMid rem | TPPost rem => forallb (is_sc_r pr) rem = true
        | TPTma2 => tr_clustered tp = true
        | TPWait | TPExp | TPTma0 | TPTma1 => True
        end
    | TPPTail d sub =>
        d < SR /\
        match sub with
        | TPTailPre rem | TPTailPost rem => forallb (is_sc_r pr) rem = true
        | TPTailWait => True
        end
    end.

  Definition epi_sub_wf (k c : nat) (sb : tr_epi_sub) : Prop :=
    let rid := tr_role k c in
    match sb with
    | TEISc rem => forallb (is_sc_r rid) rem = true
    | TEIBulkPre rem wr_sc post_sc =>
        tr_store tp = true /\
        forallb (is_sc_r rid) rem = true /\
        forallb (is_sc_r rid) wr_sc = true /\
        forallb (is_sc_r rid) post_sc = true
    | TEIBulkWait wr_sc post_sc | TEIBulkBar1 wr_sc post_sc =>
        tr_store tp = true /\
        forallb (is_sc_r rid) wr_sc = true /\
        forallb (is_sc_r rid) post_sc = true
    | TEIBulkWrSc rem post_sc =>
        tr_store tp = true /\
        forallb (is_sc_r rid) rem = true /\
        forallb (is_sc_r rid) post_sc = true
    | TEIBulkWr post_sc | TEIBulkFence post_sc | TEIBulkBar2 post_sc
    | TEIBulkIssue post_sc | TEIBulkCommit post_sc | TEIBulkPost post_sc =>
        tr_store tp = true /\
        forallb (is_sc_r rid) post_sc = true
    end.

  Definition cpc_wf (k c : nat) (pc : tr_cons_pc) : Prop :=
    let rid := tr_role k c in
    match pc with
    | TCPInitSc rem | TCPPre rem | TCPPost rem => forallb (is_sc_r rid) rem = true
    | TCPBar0 | TCPDone => True
    | TCPCSync0 | TCPCSyncEnd => tr_clustered tp = true
    | TCPTailBulkWait => tr_store tp = true
    | TCPTilePre t rem => t < T /\ forallb (is_sc_r rid) rem = true
    | TCPChunk t ck sub =>
        t < T /\ ck < C /\
        let g := t * C + ck in
        match sub with
        | TCCPre rem | TCCAfterW1 rem | TCCPreWg rem | TCCPostWg rem =>
            forallb (is_scx_r (tr_AR tp) rid) rem = true
        | TCCRdPre rem | TCCRdMid rem | TCCRdPost rem =>
            forallb (tr_is_round_rd tp k c (g mod SR)) rem = true
        | TCCWgIss rem => forallb (tr_is_iss tp k c (g mod OP)) rem = true
        | TCCBar1Pre => tr_split tp = false
        | TCCArrR => tr_clustered tp = true
        | TCCPromoWait => tr_do_promo tp C ck = true
        | TCCPromoSc rem => tr_do_promo tp C ck = true /\ forallb (is_sc_r rid) rem = true
        | TCCWait1 | TCCMbarWait | TCCWrOpA | TCCWrOpB | TCCFenceProxy
        | TCCArrL | TCCBar1Post | TCCWgFence | TCCWgComm => True
        end
    | TCPTileDrain t => t < T /\ tr_split tp = false
    | TCPVote t sub =>
        t < T /\
        match sub with
        | TCVPre rem | TCVPost rem => forallb (is_sc_r rid) rem = true
        | _ => True
        end
    | TCPEpi t sub rem_its =>
        t < T /\
        (match sub with Some sb => epi_sub_wf k c sb | None => True end) /\
        Forall (tr_epi_item_ok tp k c) rem_its
    end.

  (** ** 5. The Unified Global Safety Invariant *)

  Definition raw_slot_vc_dom (vc : vclock) (sl : slot_record) (r env_r0 : role_id) : Prop :=
    (forall e, sl_writer sl = Some (env_r0, e) -> e <= vc env_r0) /\
    (forall e, In (r, e) (sl_readers sl) -> e <= vc r).

  Definition raw_leg_of (ppc : nat -> tr_prod_pc) (k r x : nat) : nat :=
    if x =? tr_rawA_loc tp r then tpp_leg_rawA (ppc k) r
    else if tr_clustered tp then
      if x =? tr_rawB_of_loc tp k r then tpp_leg_ownB (ppc k) r
      else tpp_leg_peerB (ppc (1 - k)) r
    else tpp_leg_ownB (ppc k) r.

  Record tr_inv_body (st : epoch_state) (p : role_progs)
      (ppc : nat -> tr_prod_pc) (cpc : nat -> nat -> tr_cons_pc) (gphase : nat) : Prop := {
    ti_n_roles : es_n_roles st = NC * tr_n_roles_cta;
    ti_n_slots : es_n_slots st = NC * S_;
    ti_threads : es_role_threads st = tr_threads;
    ti_progs_prod : forall k, k < NC -> p (tr_prod k) = prod_pc_acts k (ppc k);
    ti_progs_cons : forall k c, k < NC -> c < 2 -> p (tr_role k c) = cons_pc_acts k c (cpc k c);
    ti_progs_oob : forall r, NC * tr_n_roles_cta <= r -> p r = [];
    ti_ppc_wf : forall k, k < NC -> ppc_wf k (ppc k);
    ti_cpc_wf : forall k c, k < NC -> c < 2 -> cpc_wf k c (cpc k c);
    ti_gphase_bound : gphase <= (if tr_clustered tp then 2 else 1);

    (* Phase 0: initialization before [bar0] (1-CTA) or [csync0] (2-CTA) *)
    ti_phase0 : gphase = 0 ->
      (forall k, k < NC -> tpp_in_init (ppc k) = true) /\
      (forall k c, k < NC -> c < 2 -> tcp_in_init (cpc k c) = true) /\
      (forall s, es_slots st s = empty_slot_record) /\
      es_unfenced st = [] /\
      (forall r, r < NC * tr_n_roles_cta ->
        rs_wgmma_queue (es_roles st r) = [] /\
        rs_wgmma_pending_smem (es_roles st r) = [] /\
        rs_wgmma_pending_regs (es_roles st r) = [] /\
        rs_bulk_queue (es_roles st r) = [] /\
        rs_bulk_pending (es_roles st r) = []) /\
      (forall k r, k < NC -> r < SR ->
        (if tpp_init_done (ppc k) r false
         then exists vc, es_mbars st (tr_mfull tp k r) =
                Some (mk_mbar_record 1 (tr_prod k) vc (tpp_fenced_init (ppc k)) 0 0 0 0 0 vc_empty [] (fun _ => None)) /\
                vc (tr_prod k) <= rs_vc (es_roles st (tr_prod k)) (tr_prod k) /\
                (forall c, c < 2 -> tcp_past_bar0 (cpc k c) = true ->
                  vc (tr_prod k) <= rs_vc (es_roles st (tr_role k c)) (tr_prod k))
         else es_mbars st (tr_mfull tp k r) = None) /\
        (if tpp_init_done (ppc k) r true
         then exists vc, es_mbars st (tr_mempty tp k r) =
                Some (mk_mbar_record (tr_empty_arrivals tp) (tr_prod k) vc (tpp_fenced_init (ppc k)) 0 0 0 0 0 vc_empty [] (fun _ => None)) /\
                vc (tr_prod k) <= rs_vc (es_roles st (tr_prod k)) (tr_prod k) /\
                (forall c, c < 2 -> tcp_past_bar0 (cpc k c) = true ->
                  vc (tr_prod k) <= rs_vc (es_roles st (tr_role k c)) (tr_prod k))
         else es_mbars st (tr_mempty tp k r) = None)) /\
      (forall m, (forall k r, k < NC -> r < SR -> m <> tr_mfull tp k r /\ m <> tr_mempty tp k r) ->
        es_mbars st m = None) /\
      (forall k, k < NC ->
        (tpp_past_bar0 (ppc k) = true -> tr_clustered tp = true) /\
        (forall c, c < 2 -> tcp_past_bar0 (cpc k c) = tpp_past_bar0 (ppc k))) /\
      (forall b, es_bars st b = None \/
        exists k, k < NC /\ b = tr_bar0_id k /\ es_bars st b = Some (tr_cta_roles k, tr_cta_threads));

    (* Phase 1: main execution *)
    ti_phase1 : gphase = 1 ->
      (forall k, k < NC -> tpp_in_init (ppc k) = false /\ (tr_clustered tp = true -> ppc k <> TPPDone)) /\
      (forall k c, k < NC -> c < 2 -> tcp_in_init (cpc k c) = false /\ (tr_clustered tp = true -> cpc k c <> TCPDone)) /\
      (* Consumer lockstep bar1 epoch within each CTA *)
      (forall k, k < NC -> bar1_epoch (cpc k 0) = bar1_epoch (cpc k 1)) /\
      (* Unrecognized mbarriers stay None *)
      (forall m, (forall k r, k < NC -> r < SR -> m <> tr_mfull tp k r /\ m <> tr_mempty tp k r) ->
        es_mbars st m = None) /\
      (* Empty mbarriers *)
      (forall k r, k < NC -> r < SR ->
        exists mb, es_mbars st (tr_mempty tp k r) = Some mb /\
          mb_init_arrivals mb = tr_empty_arrivals tp /\
          mb_fenced_init mb = true /\
          mb_pending_tx mb = 0 /\ mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\
          (forall q, q < NC * tr_n_roles_cta -> mbar_visible_to (rs_vc (es_roles st q)) q mb = true) /\
          let pe := mb_phase mb in
          (forall c, c < 2 ->
            pe <= c_arrL (cpc k c) r /\ c_arrL (cpc k c) r <= S pe /\
            (tr_clustered tp = true -> pe <= c_arrR (cpc (1 - k) c) r /\ c_arrR (cpc (1 - k) c) r <= S pe)) /\
          mb_arrived mb =
            128 * (c_arrL (cpc k 0) r - pe) + 128 * (c_arrL (cpc k 1) r - pe) +
            (if tr_clustered tp then 4 * (c_arrR (cpc (1 - k) 0) r - pe) + 4 * (c_arrR (cpc (1 - k) 1) r - pe) else 0) /\
          mb_arrived mb < tr_empty_arrivals tp /\
          tpp_started (ppc k) r <= S pe /\
          (forall p', p' < pe -> exists cvc, mb_completed_vcs mb p' = Some cvc) /\
          True /\
          (forall c, c < 2 -> c_arrL (cpc k c) r = S pe ->
            forall mb_f, es_mbars st (tr_mfull tp k r) = Some mb_f -> mb_phase mb_f = S pe ->
            forall x, In x (tr_raw_stage_slots tp r) ->
              raw_slot_vc_dom (mb_phase_vc mb) (es_slots st (tr_slot tp k x)) (tr_role k c) env_r) /\
          (tr_clustered tp = true -> forall c, c < 2 -> c_arrR (cpc (1 - k) c) r = S pe ->
            forall mb_f, es_mbars st (tr_mfull tp (1 - k) r) = Some mb_f -> mb_phase mb_f = S pe ->
            forall x, In x (tr_raw_stage_slots tp r) ->
              raw_slot_vc_dom (mb_phase_vc mb) (es_slots st (tr_slot tp (1 - k) x)) (tr_role (1 - k) c) env_r) /\
          (forall p' cvc, p' < pe -> mb_completed_vcs mb p' = Some cvc ->
            (tpp_started (ppc k) r = S pe -> S p' = pe ->
              forall q, cvc q <= rs_vc (es_roles st (tr_prod k)) q) /\
            (forall c, c < 2 -> c_fenced (cpc k c) r = S p' ->
              forall mb_f, es_mbars st (tr_mfull tp k r) = Some mb_f -> mb_phase mb_f = S p' ->
              forall x, In x (tr_raw_stage_slots tp r) ->
                raw_slot_vc_dom cvc (es_slots st (tr_slot tp k x)) (tr_role k c) env_r) /\
            (tr_clustered tp = true -> forall c, c < 2 -> c_fenced (cpc (1 - k) c) r = S p' ->
              forall mb_f, es_mbars st (tr_mfull tp (1 - k) r) = Some mb_f -> mb_phase mb_f = S p' ->
              forall x, In x (tr_raw_stage_slots tp r) ->
                raw_slot_vc_dom cvc (es_slots st (tr_slot tp (1 - k) x)) (tr_role (1 - k) c) env_r))) /\
      (* Full mbarriers *)
      (forall k r, k < NC -> r < SR ->
        exists mb, es_mbars st (tr_mfull tp k r) = Some mb /\
          mb_init_arrivals mb = 1 /\
          mb_fenced_init mb = true /\
          (forall q, q < NC * tr_n_roles_cta -> mbar_visible_to (rs_vc (es_roles st q)) q mb = true) /\
          let pf := mb_phase mb in
          pf <= tpp_exp (ppc k) r /\ tpp_exp (ppc k) r <= S pf /\
          mb_arrived mb = tpp_exp (ppc k) r - pf /\
          pf <= tpp_leg_rawA (ppc k) r /\ tpp_leg_rawA (ppc k) r <= S pf /\
          pf <= tpp_leg_ownB (ppc k) r /\ tpp_leg_ownB (ppc k) r <= S pf /\
          (tr_clustered tp = true -> pf <= tpp_leg_peerB (ppc (1 - k)) r /\ tpp_leg_peerB (ppc (1 - k)) r <= S pf) /\
          mb_issued_tmas mb =
            (tpp_leg_rawA (ppc k) r - pf) + (tpp_leg_ownB (ppc k) r - pf) +
            (if tr_clustered tp then tpp_leg_peerB (ppc (1 - k)) r - pf else 0) /\
          Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_raw_stage_slots tp r)) (mb_phase_slots mb) /\
          mb_completed_tmas mb <= mb_issued_tmas mb /\
          (tpp_exp (ppc k) r = pf -> mb_pending_tx mb = 0 /\ mb_completed_tmas mb = 0) /\
          (tpp_exp (ppc k) r = S pf -> mb_pending_tx mb + mb_completed_tmas mb = tr_full_tx tp) /\
          (forall c, c < 2 -> c_entered (cpc k c) r <= pf) /\
          (forall p', p' < pf -> exists cvc, mb_completed_vcs mb p' = Some cvc)) /\
      (* Unfenced reads: ONLY active consumer raw reads *)
      (forall q s0, In (q, s0) (es_unfenced st) ->
        exists k c r x, k < NC /\ c < 2 /\ r < SR /\ q = tr_role k c /\
          s0 = tr_slot tp k x /\ In x (tr_raw_stage_slots tp r) /\
          cons_reading_raw (cpc k c) r = true) /\
      (* Raw TMA slots *)
      (forall k r x, k < NC -> r < SR -> In x (tr_raw_stage_slots tp r) ->
        let sl := es_slots st (tr_slot tp k x) in
        slot_store_fenced st (tr_slot tp k x) = true /\
        forall mb, es_mbars st (tr_mfull tp k r) = Some mb ->
        let pf := mb_phase mb in
        let lc := raw_leg_of ppc k r x in
        (lc = S pf ->
          sl_owner sl = OwnerTma (tr_mfull tp k r) pf /\
          In (tr_slot tp k x) (mb_phase_slots mb) /\
          (forall e, sl_writer sl = Some (env_r, e) -> e <= rs_vc (es_roles st env_r) env_r)) /\
        (lc = pf ->
          (pf = 0 -> sl = empty_slot_record) /\
          (forall p', pf = S p' ->
            sl_proxy sl = VisBoth /\
            sl_owner sl = OwnerNone /\
            (exists e, sl_writer sl = Some (env_r, e) /\
              e <= rs_vc (es_roles st env_r) env_r /\
              forall cvc, mb_completed_vcs mb p' = Some cvc -> e <= cvc env_r) /\
            (forall rr re, In (rr, re) (sl_readers sl) ->
              exists c, c < 2 /\ rr = tr_role k c /\ re <= rs_vc (es_roles st rr) rr)))) /\
      (* Operand slots [opA_c s, opB_c s] *)
      (forall k c s (isB : bool), k < NC -> c < 2 -> s < OP ->
        let ls := if isB then tr_opB_loc tp c s else tr_opA_loc tp c s in
        let s0 := tr_slot tp k ls in
        let sl := es_slots st s0 in
        owner_eq_wgmma wrp st s0 (sl_owner sl) /\
        (forall wr we, sl_writer sl = Some (wr, we) ->
          wr = tr_role k c /\ we <= rs_vc (es_roles st wr) wr) /\
        (s < c_g_written (cpc k c) isB -> sl_writer sl <> None) /\
        (op_just_written (cpc k c) isB s = true ->
          (exists we, sl_writer sl = Some (tr_role k c, we) /\ we <= rs_vc (es_roles st (tr_role k c)) (tr_role k c)) /\
          sl_proxy sl = (if op_fenced_since_write (cpc k c) s then VisBoth else VisGeneric)) /\
        (op_just_written (cpc k c) isB s = false ->
          sl_proxy sl <> VisGeneric /\
          (forall we, sl_writer sl = Some (tr_role k c, we) ->
            sl_proxy sl = VisBoth /\
            forall c', c' < 2 -> we <= rs_vc (es_roles st (tr_role k c')) (tr_role k c))) /\
        (forall rr re, In (rr, re) (sl_readers sl) ->
          exists c', c' < 2 /\ rr = tr_role k c' /\ re <= rs_vc (es_roles st rr) rr /\
            (In s (cons_wgmma_queued (cpc k c')) \/
             op_just_retired (cpc k c') s = true \/
             forall c2, c2 < 2 -> re <= rs_vc (es_roles st (tr_role k c2)) rr))) /\
      (* Double-buffered vote slots [voteA_c p, voteB_c p] *)
      (forall k c p_par (isB : bool), k < NC -> c < 2 -> p_par < 2 ->
        let ls := if isB then tr_voteB_loc tp c p_par else tr_voteA_loc tp c p_par in
        let sl := es_slots st (tr_slot tp k ls) in
        match vote_gen (cpc k c) p_par isB with
        | 0 => sl = empty_slot_record
        | S t' =>
            exists stmp rds,
              sl = flag_slot (mk_flag_bank (tr_role k c) (S t') stmp rds) /\
              stmp <= length (es_syncs st) /\
              (vote_pre_bar1 (cpc k c) t' isB = false ->
                forall c', c' < 2 -> synced_since (es_syncs st) stmp (tr_role k c) (tr_role k c') = true) /\
              (forall rr rsmp, In (rr, rsmp) rds ->
                rsmp <= length (es_syncs st) /\
                (exists c', c' < 2 /\ rr = tr_role k c') /\
                (S t' * B_per_tile < bar1_epoch (cpc k c) ->
                  synced_since (es_syncs st) rsmp rr (tr_role k c) = true))
        end) /\
      (* Producer queues are always empty *)
      (forall k, k < NC ->
        let rs := es_roles st (tr_prod k) in
        rs_wgmma_queue rs = [] /\ rs_wgmma_pending_smem rs = [] /\
        rs_wgmma_pending_regs rs = [] /\ rs_bulk_queue rs = [] /\ rs_bulk_pending rs = []) /\
      (* Consumer queues, clocks, touched regs, and private bulk slot *)
      (forall k c, k < NC -> c < 2 ->
        let rid := tr_role k c in
        let rs := es_roles st rid in
        let bslot := tr_bulk_slot tp k c in
        let bsl := es_slots st bslot in
        Forall2 (fun grp stg =>
          Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp) /\
          Forall (fun rg => In rg (tr_AR tp)) (wg_regs grp))
          (rs_wgmma_queue rs) (cons_wgmma_queued (cpc k c)) /\
        (match cons_wgmma_pending (cpc k c) with
         | None => rs_wgmma_pending_smem rs = [] /\ rs_wgmma_pending_regs rs = []
         | Some stg =>
             Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (rs_wgmma_pending_smem rs) /\
             Forall (fun rg => In rg (tr_AR tp)) (rs_wgmma_pending_regs rs)
         end) /\
        (forall t ck sub, cpc k c = TCPChunk t ck sub ->
          match sub with
          | TCCPre _ | TCCWait1 | TCCBar1Pre | TCCAfterW1 _ | TCCMbarWait => True
          | _ =>
              let g := t * C + ck in
              let r := g mod SR in
              forall mb cvc, es_mbars st (tr_mfull tp k r) = Some mb ->
                mb_completed_vcs mb (g / SR) = Some cvc ->
                forall q, cvc q <= rs_vc rs q
          end) /\
        (forall t ck rem, cpc k c = TCPChunk t ck (TCCWgIss rem) ->
          Forall (fun rg => ~ In rg (tr_AR tp)) (rs_wgmma_touched_regs rs)) /\
        (forall r p', r < SR -> c_fenced (cpc k c) r = S p' ->
          forall mb, es_mbars st (tr_mfull tp k r) = Some mb ->
            mb_phase mb = S p' ->
            forall x, In x (tr_raw_stage_slots tp r) ->
              raw_slot_vc_dom (rs_vc rs) (es_slots st (tr_slot tp k x)) rid env_r) /\
        (* Private bulk slot *)
        (forall wr we, sl_writer bsl = Some (wr, we) -> wr = rid /\ we <= rs_vc rs rid) /\
        (forall rr re, In (rr, re) (sl_readers bsl) -> rr = rid /\ re <= rs_vc rs rid) /\
        (match cons_bulk_stage (cpc k c) with
         | 0 =>
             rs_bulk_pending rs = [] /\
             ((rs_bulk_queue rs = [] /\ sl_owner bsl = OwnerNone /\ sl_proxy bsl <> VisGeneric) \/
              (rs_bulk_queue rs = [[bslot]] /\ sl_owner bsl = OwnerBulkStore rid /\ sl_proxy bsl = VisBoth))
         | 1 =>
             rs_bulk_queue rs = [] /\ rs_bulk_pending rs = [] /\
             sl_owner bsl = OwnerNone /\ sl_proxy bsl <> VisGeneric
         | 2 =>
             rs_bulk_queue rs = [] /\ rs_bulk_pending rs = [] /\
             sl_owner bsl = OwnerNone /\ sl_proxy bsl = VisGeneric /\
             (exists we, sl_writer bsl = Some (rid, we) /\ we <= rs_vc rs rid)
         | 3 =>
             rs_bulk_queue rs = [] /\ rs_bulk_pending rs = [] /\
             sl_owner bsl = OwnerNone /\ sl_proxy bsl = VisBoth /\
             (exists we, sl_writer bsl = Some (rid, we) /\ we <= rs_vc rs rid)
         | _ =>
             rs_bulk_queue rs = [] /\ rs_bulk_pending rs = [bslot] /\
             sl_owner bsl = OwnerBulkStore rid /\ sl_proxy bsl = VisBoth /\
             (exists we, sl_writer bsl = Some (rid, we) /\ we <= rs_vc rs rid)
         end)) /\
      (* Named barriers *)
      (forall b,
        es_bars st b = None \/
        (exists k, k < NC /\ b = tr_bar0_id k /\ es_bars st b = Some (tr_cta_roles k, tr_cta_threads)) \/
        (exists k, k < NC /\ b = tr_bar1_id k /\ es_bars st b = Some (tr_cons_roles k, 256)) \/
        (exists k c, k < NC /\ c < 2 /\ b = tr_cons_bar k c /\ es_bars st b = Some ([tr_role k c], 128)));

    (* Phase 2: cluster done *)
    ti_phase2 : gphase = 2 ->
      tr_clustered tp = true /\
      (forall k, k < NC -> ppc k = TPPDone) /\
      (forall k c, k < NC -> c < 2 -> cpc k c = TCPDone) /\
      tma_quiet st = true /\
      (forall m mb, es_mbars st m = Some mb -> mb_completed_tmas mb = mb_issued_tmas mb)
  }.

  Definition tr_inv (st : epoch_state) (p : role_progs) : Prop :=
    exists ppc cpc gphase, tr_inv_body st p ppc cpc gphase.

  (** ** 6. Initial State Establishment *)

  Lemma tr_inv_init : tr_inv (tr_st0 tp) (tr_progs tp P).
  Proof.
    exists (fun k => TPPInitSc (trp_init_sc P k 2)),
           (fun k c => TCPInitSc (trp_init_sc P k c)),
           0.
    constructor; cbn; try reflexivity; try lia.
    - intros k Hk. unfold tr_prod. rewrite tr_progs_in_bounds by (unfold tr_n_roles_cta; lia).
      unfold tr_role_list, tr_role_init, tr_role_body, prod_pc_acts, cl_end, L. cbn [Nat.eqb Nat.ltb].
      rewrite <- !app_assoc; cbn [app]; reflexivity.
    - intros k c Hk Hc. rewrite tr_progs_in_bounds by (unfold tr_n_roles_cta; lia).
      unfold tr_role_list, tr_role_init, tr_role_body, cons_pc_acts, cl_end, L.
      replace (c =? 2) with false by (symmetry; apply Nat.eqb_neq; lia).
      replace (c <? 2) with true by (symmetry; apply Nat.ltb_lt; lia).
      rewrite <- !app_assoc; cbn [app]; reflexivity.
    - intros r Hr. apply tr_progs_oob; exact Hr.
    - intros k Hk. exact (trp_Hinit_sc tp P Hpok k 2 Hk ltac:(unfold tr_n_roles_cta; lia)).
    - intros k c Hk Hc. exact (trp_Hinit_sc tp P Hpok k c Hk ltac:(unfold tr_n_roles_cta; lia)).
    - intros _. repeat split; intros; try reflexivity; try discriminate; try (left; reflexivity).
  Qed.

  (** ** 7. Injectivity, Disjointness & PC Normalization Helpers *)

  Lemma tr_role_inj : forall k1 lr1 k2 lr2,
    lr1 < tr_n_roles_cta -> lr2 < tr_n_roles_cta ->
    tr_role k1 lr1 = tr_role k2 lr2 -> k1 = k2 /\ lr1 = lr2.
  Proof.
    intros k1 lr1 k2 lr2 H1 H2 Heq. unfold tr_role, tr_n_roles_cta in *. lia.
  Qed.

  Lemma tr_slot_inj : forall k1 x1 k2 x2,
    x1 < S_ -> x2 < S_ ->
    tr_slot tp k1 x1 = tr_slot tp k2 x2 -> k1 = k2 /\ x1 = x2.
  Proof.
    intros k1 x1 k2 x2 H1 H2 Heq.
    destruct (tr_sizes_pos tp Hwf) as (_ & HS & _ & _).
    assert (Hk : k1 = k2).
    { pose proof (f_equal (fun z => z / S_) Heq) as Hd.
      unfold tr_slot in Hd; fold S_ in Hd; rewrite !div_shift in Hd by assumption. exact Hd. }
    subst k2. unfold tr_slot in Heq. split; [reflexivity | lia].
  Qed.

  Lemma tr_mfull_inj : forall k1 r1 k2 r2,
    r1 < SR -> r2 < SR ->
    tr_mfull tp k1 r1 = tr_mfull tp k2 r2 -> k1 = k2 /\ r1 = r2.
  Proof.
    intros k1 r1 k2 r2 H1 H2 Heq.
    pose proof (tr_HSR tp Hwf). unfold tr_mfull, tr_n_mbars_cta, SR in *.
    assert (Hk : k1 = k2).
    { pose proof (f_equal (fun z => z / (2 * tr_SR tp)) Heq) as Hd; cbn beta in Hd.
      rewrite !div_shift in Hd by lia. exact Hd. }
    subst; split; [reflexivity | lia].
  Qed.

  Lemma tr_mempty_inj : forall k1 r1 k2 r2,
    r1 < SR -> r2 < SR ->
    tr_mempty tp k1 r1 = tr_mempty tp k2 r2 -> k1 = k2 /\ r1 = r2.
  Proof.
    intros k1 r1 k2 r2 H1 H2 Heq.
    pose proof (tr_HSR tp Hwf). unfold tr_mempty, tr_n_mbars_cta, SR in *.
    assert (Hk : k1 = k2).
    { replace (k1 * (2 * tr_SR tp) + tr_SR tp + r1) with (k1 * (2 * tr_SR tp) + (tr_SR tp + r1)) in Heq by lia.
      replace (k2 * (2 * tr_SR tp) + tr_SR tp + r2) with (k2 * (2 * tr_SR tp) + (tr_SR tp + r2)) in Heq by lia.
      pose proof (f_equal (fun z => z / (2 * tr_SR tp)) Heq) as Hd; cbn beta in Hd.
      rewrite !div_shift in Hd by lia. exact Hd. }
    subst; split; [reflexivity | lia].
  Qed.

  Lemma tr_mfull_neq_mempty : forall k1 r1 k2 r2,
    r1 < SR -> r2 < SR ->
    tr_mfull tp k1 r1 <> tr_mempty tp k2 r2.
  Proof.
    intros k1 r1 k2 r2 H1 H2 Heq.
    pose proof (tr_HSR tp Hwf). unfold tr_mfull, tr_mempty, tr_n_mbars_cta, SR in *.
    replace (k2 * (2 * tr_SR tp) + tr_SR tp + r2) with (k2 * (2 * tr_SR tp) + (tr_SR tp + r2)) in Heq by lia.
    pose proof (f_equal (fun z => z mod (2 * tr_SR tp)) Heq) as Hm; cbn beta in Hm.
    rewrite !mod_shift in Hm by lia. lia.
  Qed.

  Lemma tr_bar_inj : forall k1 b1 k2 b2,
    b1 < tr_n_bars_cta -> b2 < tr_n_bars_cta ->
    tr_bar k1 b1 = tr_bar k2 b2 -> k1 = k2 /\ b1 = b2.
  Proof.
    intros k1 b1 k2 b2 H1 H2 Heq. unfold tr_bar, tr_n_bars_cta in *. lia.
  Qed.

  Lemma prev_vote_gen_succ : forall t p,
    p < 2 ->
    prev_vote_gen (S t) p = if t mod 2 =? p then S t else prev_vote_gen t p.
  Proof.
    intros t p Hp. unfold prev_vote_gen.
    replace (S t =? 0) with false by reflexivity.
    replace (S t - 1) with t by lia.
    destruct (Nat.eqb_spec (t mod 2) p) as [Heq | Hne]; [reflexivity|].
    destruct t as [|t'].
    - cbn. reflexivity.
    - replace (S t' =? 0) with false by reflexivity.
      replace (S (S t') =? 1) with false by reflexivity.
      replace (S t' - 1) with t' by lia.
      replace (S (S t') - 1) with (S t') by lia.
      destruct (div_mod_step 2 t' ltac:(lia)) as [_ Hm].
      pose proof (Nat.mod_upper_bound t' 2 ltac:(lia)).
      rewrite Hm in Hne.
      destruct (Nat.eqb_spec (S (t' mod 2)) 2) as [H2 | Hn2];
        destruct (Nat.eqb_spec (t' mod 2) p); lia.
  Qed.

  Lemma tr_inv_replace_ppc : forall st p ppc cpc gphase k pc',
    tr_inv_body st p ppc cpc gphase ->
    k < NC ->
    prod_pc_acts k pc' = prod_pc_acts k (ppc k) ->
    ppc_wf k pc' ->
    tpp_in_init pc' = tpp_in_init (ppc k) ->
    (tr_clustered tp = true -> ppc k <> TPPDone -> pc' <> TPPDone) ->
    tpp_fenced_init pc' = tpp_fenced_init (ppc k) ->
    tpp_past_bar0 pc' = tpp_past_bar0 (ppc k) ->
    (forall r is_e, r < SR -> tpp_init_done pc' r is_e = tpp_init_done (ppc k) r is_e) ->
    (forall r, r < SR -> tpp_started pc' r = tpp_started (ppc k) r) ->
    (forall r, r < SR -> tpp_exp pc' r = tpp_exp (ppc k) r) ->
    (forall r, r < SR -> tpp_leg_rawA pc' r = tpp_leg_rawA (ppc k) r) ->
    (forall r, r < SR -> tpp_leg_ownB pc' r = tpp_leg_ownB (ppc k) r) ->
    (forall r, r < SR -> tpp_leg_peerB pc' r = tpp_leg_peerB (ppc k) r) ->
    (gphase = 2 -> pc' = ppc k) ->
    tr_inv_body st p (upd ppc k pc') cpc gphase.
  Proof.
    intros st p ppc cpc gphase k pc' Hinv Hk Hacts Hwf' Hini Hnd Hfen Hpb0 Hid Hst Hexp Hra Hob Hpb Hp2.
    constructor; try exact (ti_n_roles _ _ _ _ _ Hinv); try exact (ti_n_slots _ _ _ _ _ Hinv);
      try exact (ti_threads _ _ _ _ _ Hinv); try exact (ti_progs_cons _ _ _ _ _ Hinv);
      try exact (ti_progs_oob _ _ _ _ _ Hinv); try exact (ti_cpc_wf _ _ _ _ _ Hinv);
      try exact (ti_gphase_bound _ _ _ _ _ Hinv).
    - intros k0 Hk0. unfold upd. destruct (Nat.eqb_spec k0 k) as [->|]; [rewrite Hacts|]; apply (ti_progs_prod _ _ _ _ _ Hinv); assumption.
    - intros k0 Hk0. unfold upd. destruct (Nat.eqb_spec k0 k) as [->|]; [exact Hwf'|apply (ti_ppc_wf _ _ _ _ _ Hinv); assumption].
    - intros Hg0. destruct (ti_phase0 _ _ _ _ _ Hinv Hg0) as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
      repeat match goal with |- _ /\ _ => split end; try assumption.
      + intros k0 Hk0; unfold upd; destruct (Nat.eqb_spec k0 k) as [->|]; [rewrite Hini|]; auto.
      + intros k0 r0 Hk0 Hr0. unfold upd; destruct (Nat.eqb_spec k0 k) as [->|]; [rewrite !Hid, Hfen by exact Hr0|]; apply P6; assumption.
      + intros k0 Hk0; unfold upd; destruct (Nat.eqb_spec k0 k) as [->|]; [rewrite Hpb0|]; apply P8; assumption.
    - intros Hg1. destruct (ti_phase1 _ _ _ _ _ Hinv Hg1) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
      repeat match goal with |- _ /\ _ => split end; try assumption.
      + intros k0 Hk0; unfold upd; destruct (Nat.eqb_spec k0 k) as [->|]; [rewrite Hini; split; [apply Q1; assumption | intros Hcl; apply Hnd; [exact Hcl | apply Q1; assumption]] | apply Q1; assumption].
      + intros k0 r Hk0 Hr. destruct (Q5 k0 r Hk0 Hr) as (mb & Hmb & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15).
        exists mb. split; [exact Hmb|].
        assert (Hst0 : tpp_started (upd ppc k pc' k0) r = tpp_started (ppc k0) r)
          by (unfold upd; destruct (Nat.eqb_spec k0 k) as [->|]; [apply Hst; exact Hr | reflexivity]).
        cbv zeta; split_and; try assumption; try (rewrite Hst0; assumption).
      + intros k0 r Hk0 Hr. destruct (Q6 k0 r Hk0 Hr) as (mb & Hmb & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18).
        exists mb. split; [exact Hmb|].
        assert (He0 : tpp_exp (upd ppc k pc' k0) r = tpp_exp (ppc k0) r)
          by (unfold upd; destruct (Nat.eqb_spec k0 k) as [->|]; [apply Hexp; exact Hr | reflexivity]).
        assert (Hra0 : tpp_leg_rawA (upd ppc k pc' k0) r = tpp_leg_rawA (ppc k0) r)
          by (unfold upd; destruct (Nat.eqb_spec k0 k) as [->|]; [apply Hra; exact Hr | reflexivity]).
        assert (Hob0 : tpp_leg_ownB (upd ppc k pc' k0) r = tpp_leg_ownB (ppc k0) r)
          by (unfold upd; destruct (Nat.eqb_spec k0 k) as [->|]; [apply Hob; exact Hr | reflexivity]).
        assert (Hpb0' : tpp_leg_peerB (upd ppc k pc' (1 - k0)) r = tpp_leg_peerB (ppc (1 - k0)) r)
          by (unfold upd; destruct (Nat.eqb_spec (1 - k0) k) as [->|]; [apply Hpb; exact Hr | reflexivity]).
        cbv zeta; rewrite He0, Hra0, Hob0, Hpb0'. split_and; assumption.
      + intros k0 r x Hk0 Hr Hx. destruct (Q8 k0 r x Hk0 Hr Hx) as [Hsf Hmb].
        split; [exact Hsf|]. intros mb Em.
        assert (Hlc : raw_leg_of (upd ppc k pc') k0 r x = raw_leg_of ppc k0 r x).
        { unfold raw_leg_of, upd.
          destruct (x =? tr_rawA_loc tp r).
          - destruct (Nat.eqb_spec k0 k) as [->|]; [apply Hra; exact Hr | reflexivity].
          - case (tr_clustered tp).
            + destruct (x =? tr_rawB_of_loc tp k0 r).
              * destruct (Nat.eqb_spec k0 k) as [->|]; [apply Hob; exact Hr | reflexivity].
              * destruct (Nat.eqb_spec (1 - k0) k) as [->|]; [apply Hpb; exact Hr | reflexivity].
            + destruct (Nat.eqb_spec k0 k) as [->|]; [apply Hob; exact Hr | reflexivity]. }
        rewrite Hlc. exact (Hmb mb Em).
    - intros Hg2. destruct (ti_phase2 _ _ _ _ _ Hinv Hg2) as (Hcl & Hp & Hc & Htq & Hmbt).
      repeat split; try assumption.
      intros k0 Hk0; unfold upd; destruct (Nat.eqb_spec k0 k) as [->|]; [rewrite (Hp2 Hg2)|]; auto.
  Qed.

  Lemma tr_inv_replace_cpc : forall st p ppc cpc gphase k c pc',
    tr_inv_body st p ppc cpc gphase ->
    k < NC -> c < 2 ->
    cons_pc_acts k c pc' = cons_pc_acts k c (cpc k c) ->
    cpc_wf k c pc' ->
    tcp_in_init pc' = tcp_in_init (cpc k c) ->
    (tr_clustered tp = true -> cpc k c <> TCPDone -> pc' <> TCPDone) ->
    tcp_past_bar0 pc' = tcp_past_bar0 (cpc k c) ->
    bar1_epoch pc' = bar1_epoch (cpc k c) ->
    (forall r, r < SR -> c_entered pc' r = c_entered (cpc k c) r) ->
    (forall r, r < SR -> c_fenced pc' r = c_fenced (cpc k c) r) ->
    (forall r, r < SR -> c_arrL pc' r = c_arrL (cpc k c) r) ->
    (forall r, r < SR -> c_arrR pc' r = c_arrR (cpc k c) r) ->
    (forall r, r < SR -> cons_reading_raw (cpc k c) r = true -> cons_reading_raw pc' r = true) ->
    cons_wgmma_queued pc' = cons_wgmma_queued (cpc k c) ->
    cons_wgmma_pending pc' = cons_wgmma_pending (cpc k c) ->
    (forall s, s < OP -> op_just_retired (cpc k c) s = true -> op_just_retired pc' s = true) ->
    (forall isB s, s < OP -> op_just_written pc' isB s = op_just_written (cpc k c) isB s) ->
    (forall s, s < OP -> op_fenced_since_write pc' s = op_fenced_since_write (cpc k c) s) ->
    (forall isB, c_g_written pc' isB = c_g_written (cpc k c) isB) ->
    (forall p_par isB, p_par < 2 -> vote_gen pc' p_par isB = vote_gen (cpc k c) p_par isB) ->
    (forall t' isB, vote_pre_bar1 pc' t' isB = vote_pre_bar1 (cpc k c) t' isB) ->
    cons_bulk_stage pc' = cons_bulk_stage (cpc k c) ->
    (* For entered raw stage clock domination and touched_regs in TCCWgIss *)
    (forall t ck sub, pc' = TCPChunk t ck sub ->
      match sub with
      | TCCPre _ | TCCWait1 | TCCBar1Pre | TCCAfterW1 _ | TCCMbarWait => True
      | _ => exists sub0, cpc k c = TCPChunk t ck sub0 /\
               match sub0 with
               | TCCPre _ | TCCWait1 | TCCBar1Pre | TCCAfterW1 _ | TCCMbarWait => False
               | _ => True
               end
      end) ->
    (forall t ck rem, pc' = TCPChunk t ck (TCCWgIss rem) ->
      exists rem0, cpc k c = TCPChunk t ck (TCCWgIss rem0)) ->
    (gphase = 2 -> pc' = cpc k c) ->
    tr_inv_body st p ppc (fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0) gphase.
  Proof.
    intros st p ppc cpc gphase k c pc' Hinv Hk Hc Hacts Hwf' Hini Hnd Hpb0 Hb1
      Hent Hfen HarL HarR Hrd Hwq Hwp Hjr Hjw Hfw Hgw Hvgen Hvpb Hbstk Hclk Hiss Hp2.
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    assert (Hkc_eq : forall k0 c0, cpc' k0 c0 = if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0) by reflexivity.
    constructor; try exact (ti_n_roles _ _ _ _ _ Hinv); try exact (ti_n_slots _ _ _ _ _ Hinv);
      try exact (ti_threads _ _ _ _ _ Hinv); try exact (ti_progs_prod _ _ _ _ _ Hinv);
      try exact (ti_progs_oob _ _ _ _ _ Hinv); try exact (ti_ppc_wf _ _ _ _ _ Hinv);
      try exact (ti_gphase_bound _ _ _ _ _ Hinv).
    - intros k0 c0 Hk0 Hc0. unfold cpc'. destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn;
        try rewrite Hacts; apply (ti_progs_cons _ _ _ _ _ Hinv); assumption.
    - intros k0 c0 Hk0 Hc0. unfold cpc'. destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn;
        [exact Hwf' | | |]; apply (ti_cpc_wf _ _ _ _ _ Hinv); assumption.
    - intros Hg0. destruct (ti_phase0 _ _ _ _ _ Hinv Hg0) as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
      repeat match goal with |- _ /\ _ => split end; try assumption.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [rewrite Hini| | |]; auto.
      + intros k0 r Hk0 Hr. destruct (P6 k0 r Hk0 Hr) as [Hmf Hme].
        split; [destruct (tpp_init_done (ppc k0) r false); [destruct Hmf as (vc & A1 & A2 & A3); exists vc; split_and; try assumption | exact Hmf]
               |destruct (tpp_init_done (ppc k0) r true); [destruct Hme as (vc & A1 & A2 & A3); exists vc; split_and; try assumption | exact Hme]];
          intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; try rewrite Hpb0; auto.
      + intros k0 Hk0; destruct (P8 k0 Hk0) as [Hcl Hiff]; split; [exact Hcl|].
        intros c1 Hc1; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [Ek0|]; destruct (Nat.eqb_spec c1 c) as [Ec1|];
          subst; cbn; rewrite ?Hpb0; apply Hiff; exact Hc1.
    - intros Hg1. destruct (ti_phase1 _ _ _ _ _ Hinv Hg1) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
      assert (Hb1_eq : forall k0 c0, bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0))
        by (intros k0 c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [exact Hb1 | reflexivity | reflexivity | reflexivity]).
      assert (Hent_eq : forall k0 c0 r, r < SR -> c_entered (cpc' k0 c0) r = c_entered (cpc k0 c0) r)
        by (intros k0 c0 r Hr; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [apply Hent; exact Hr | reflexivity | reflexivity | reflexivity]).
      assert (Hfen_eq : forall k0 c0 r, r < SR -> c_fenced (cpc' k0 c0) r = c_fenced (cpc k0 c0) r)
        by (intros k0 c0 r Hr; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [apply Hfen; exact Hr | reflexivity | reflexivity | reflexivity]).
      assert (HarL_eq : forall k0 c0 r, r < SR -> c_arrL (cpc' k0 c0) r = c_arrL (cpc k0 c0) r)
        by (intros k0 c0 r Hr; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [apply HarL; exact Hr | reflexivity | reflexivity | reflexivity]).
      assert (HarR_eq : forall k0 c0 r, r < SR -> c_arrR (cpc' k0 c0) r = c_arrR (cpc k0 c0) r)
        by (intros k0 c0 r Hr; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [apply HarR; exact Hr | reflexivity | reflexivity | reflexivity]).
      repeat match goal with |- _ /\ _ => split end; try assumption.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn;
          [rewrite Hini; split; [apply Q2; assumption | intros Hcl; apply Hnd; [exact Hcl | apply Q2; assumption]] | apply Q2; assumption | apply Q2; assumption | apply Q2; assumption].
      + intros k0 Hk0; rewrite !Hb1_eq; apply Q3; exact Hk0.
      + intros k0 r Hk0 Hr. destruct (Q5 k0 r Hk0 Hr) as (mb & Hmb & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15).
        exists mb. split; [exact Hmb|].
        cbv zeta; rewrite !HarL_eq, !HarR_eq by exact Hr.
        split_and; try assumption.
        * intros c0 Hc0. rewrite !HarL_eq, !HarR_eq by exact Hr. exact (R7 c0 Hc0).
        * intros c0 Hc0. rewrite HarL_eq by exact Hr. exact (R13 c0 Hc0).
        * intros Hcl c0 Hc0. rewrite HarR_eq by exact Hr. exact (R14 Hcl c0 Hc0).
        * intros p' cvc Hp' Hcvc. destruct (R15 p' cvc Hp' Hcvc) as (A1 & A2 & A3).
          split_and; [exact A1 | intros c0 Hc0; rewrite Hfen_eq by exact Hr; exact (A2 c0 Hc0) | intros Hcl c0 Hc0; rewrite Hfen_eq by exact Hr; exact (A3 Hcl c0 Hc0)].
      + intros k0 r Hk0 Hr. destruct (Q6 k0 r Hk0 Hr) as (mb & Hmb & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18).
        exists mb. split; [exact Hmb|]. cbv zeta; split_and; try assumption.
        intros c0 Hc0; rewrite Hent_eq by exact Hr; exact (R17 c0 Hc0).
      + intros q s0 Hin. destruct (Q7 q s0 Hin) as (k0 & c0 & r & x & Hk0 & Hc0 & Hr & Hq & Hs0 & Hx & Hrr).
        exists k0, c0, r, x. split_and; try assumption.
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [apply Hrd; assumption | exact Hrr | exact Hrr | exact Hrr].
      + intros k0 c0 s isB Hk0 Hc0 Hs.
        destruct (Q9 k0 c0 s isB Hk0 Hc0 Hs) as (A1 & A2 & A3 & A4 & A5 & A6).
        assert (Hgw0 : c_g_written (cpc' k0 c0) isB = c_g_written (cpc k0 c0) isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [apply Hgw | reflexivity | reflexivity | reflexivity]).
        assert (Hjw0 : op_just_written (cpc' k0 c0) isB s = op_just_written (cpc k0 c0) isB s)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [apply Hjw; exact Hs | reflexivity | reflexivity | reflexivity]).
        assert (Hfw0 : op_fenced_since_write (cpc' k0 c0) s = op_fenced_since_write (cpc k0 c0) s)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [apply Hfw; exact Hs | reflexivity | reflexivity | reflexivity]).
        cbv zeta; rewrite Hgw0, Hjw0, Hfw0. split_and; try assumption.
        intros rr re Hrr. destruct (A6 rr re Hrr) as (c' & Hc' & Hreq & Hre & Hor).
        exists c'. split_and; try assumption.
        destruct Hor as [Hq | [Hjr0 | Hall]].
        * left. unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn; [rewrite Hwq | | |]; exact Hq.
        * right; left. unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn; [apply Hjr; assumption | exact Hjr0 | exact Hjr0 | exact Hjr0].
        * right; right; exact Hall.
      + intros k0 c0 p_par isB Hk0 Hc0 Hpp.
        pose proof (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp) as Hv.
        assert (Hvg0 : vote_gen (cpc' k0 c0) p_par isB = vote_gen (cpc k0 c0) p_par isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [apply Hvgen; exact Hpp | reflexivity | reflexivity | reflexivity]).
        cbv zeta; rewrite Hvg0. destruct (vote_gen (cpc k0 c0) p_par isB) as [|t']; [exact Hv|].
        destruct Hv as (stmp & rds & Hsl & Hst & Hpb1 & Hrds).
        exists stmp, rds. split_and; try assumption.
        * unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [rewrite Hvpb | | |]; exact Hpb1.
        * intros rr rsmp Hin. destruct (Hrds rr rsmp Hin) as (B1 & B2 & B3).
          split_and; try assumption. rewrite Hb1_eq. exact B3.
      + intros k0 c0 Hk0 Hc0.
        destruct (Q12 k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        assert (Hwq0 : cons_wgmma_queued (cpc' k0 c0) = cons_wgmma_queued (cpc k0 c0))
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [exact Hwq | reflexivity | reflexivity | reflexivity]).
        assert (Hwp0 : cons_wgmma_pending (cpc' k0 c0) = cons_wgmma_pending (cpc k0 c0))
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [exact Hwp | reflexivity | reflexivity | reflexivity]).
        assert (Hbs0 : cons_bulk_stage (cpc' k0 c0) = cons_bulk_stage (cpc k0 c0))
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [exact Hbstk | reflexivity | reflexivity | reflexivity]).
        cbv zeta; rewrite Hwq0, Hwp0, Hbs0. split_and; try assumption.
        * intros t ck sub Hpc. unfold cpc' in Hpc.
          destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn in Hpc; [| eapply C3; exact Hpc | eapply C3; exact Hpc | eapply C3; exact Hpc].
          pose proof (Hclk t ck sub Hpc) as Hcl0.
          destruct sub; try exact I; destruct Hcl0 as (sub0 & Hsub0 & Hns);
            pose proof (C3 t ck sub0 Hsub0) as Hc3; destruct sub0; try contradiction; exact Hc3.
        * intros t ck rem Hpc. unfold cpc' in Hpc.
          destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn in Hpc; [| eapply C4; exact Hpc | eapply C4; exact Hpc | eapply C4; exact Hpc].
          destruct (Hiss t ck rem Hpc) as (rem0 & Hrem0). exact (C4 t ck rem0 Hrem0).
        * intros r p' Hr. rewrite Hfen_eq by exact Hr. exact (C5 r p' Hr).
    - intros Hg2. destruct (ti_phase2 _ _ _ _ _ Hinv Hg2) as (Hcl & Hp & Hc' & Htq & Hmbt).
      repeat split; try assumption.
      intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [rewrite (Hp2 Hg2)| | |]; auto.
  Qed.

  (** Head-canonical predicates: [prod_pc_acts] / [cons_pc_acts] exposes its head action directly. *)
  Definition prod_pc_head (pc : tr_prod_pc) : Prop :=
    match pc with
    | TPPInitSc [] | TPPPre [] | TPPPost [] => False
    | TPPChunk _ (TPPre [] | TPMid [] | TPPost []) => False
    | TPPTail _ (TPTailPre [] | TPTailPost []) => False
    | _ => True
    end.

  Definition cons_pc_head (pc : tr_cons_pc) : Prop :=
    match pc with
    | TCPInitSc [] | TCPPre [] | TCPTilePre _ [] | TCPPost [] => False
    | TCPChunk _ _ (TCCPre [] | TCCAfterW1 [] | TCCRdPre [] | TCCRdMid [] | TCCRdPost []
                    | TCCPreWg [] | TCCWgIss [] | TCCPostWg [] | TCCPromoSc []) => False
    | TCPVote _ (TCVPre [] | TCVPost []) => False
    | TCPEpi _ None _ => False
    | TCPEpi _ (Some (TEISc [] | TEIBulkPre [] _ _ | TEIBulkWrSc [] _ | TEIBulkPost [])) _ => False
    | _ => True
    end.

  (** Single-step producer empty-list normalization (no funext). *)
  Lemma tr_norm_prod_once : forall st p ppc cpc gphase k pc',
    tr_inv_body st p ppc cpc gphase -> k < NC ->
    prod_pc_acts k pc' = prod_pc_acts k (ppc k) ->
    ppc_wf k pc' ->
    tpp_in_init pc' = tpp_in_init (ppc k) ->
    (tr_clustered tp = true -> ppc k <> TPPDone -> pc' <> TPPDone) ->
    tpp_fenced_init pc' = tpp_fenced_init (ppc k) ->
    tpp_past_bar0 pc' = tpp_past_bar0 (ppc k) ->
    (forall r is_e, r < SR -> tpp_init_done pc' r is_e = tpp_init_done (ppc k) r is_e) ->
    (forall r, r < SR -> tpp_started pc' r = tpp_started (ppc k) r) ->
    (forall r, r < SR -> tpp_exp pc' r = tpp_exp (ppc k) r) ->
    (forall r, r < SR -> tpp_leg_rawA pc' r = tpp_leg_rawA (ppc k) r) ->
    (forall r, r < SR -> tpp_leg_ownB pc' r = tpp_leg_ownB (ppc k) r) ->
    (forall r, r < SR -> tpp_leg_peerB pc' r = tpp_leg_peerB (ppc k) r) ->
    (gphase = 2 -> pc' = ppc k) ->
    exists ppc', ppc' k = pc' /\ (forall k0, k0 <> k -> ppc' k0 = ppc k0) /\ tr_inv_body st p ppc' cpc gphase.
  Proof.
    intros st p ppc cpc gphase k pc' Hinv Hk H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13.
    exists (upd ppc k pc'). split_and.
    - apply upd_same.
    - intros k0 Hne; apply upd_other; exact Hne.
    - eapply tr_inv_replace_ppc; eassumption.
  Qed.

  Lemma prod_chunks_from_unfold : forall k g,
    g < N ->
    prod_chunks_from k g = tr_prod_chunk_acts tp P k g ++ prod_chunks_from k (S g).
  Proof.
    intros k g Hg. unfold prod_chunks_from.
    replace (N - g) with (S (N - S g)) by lia.
    cbn [seq flat_map]. rewrite <- !app_assoc. reflexivity.
  Qed.

  Lemma prod_tail_from_unfold : forall k d,
    d < SR ->
    prod_tail_from k d = tr_prod_tail_step tp P k d ++ prod_tail_from k (S d).
  Proof.
    intros k d Hd. unfold prod_tail_from.
    replace (SR - d) with (S (SR - S d)) by lia.
    cbn [seq flat_map]. rewrite <- !app_assoc. reflexivity.
  Qed.

  Lemma tr_inv_norm_prod_post : forall st p ppc cpc gphase k,
    tr_inv_body st p ppc cpc gphase -> k < NC -> ppc k = TPPPost [] ->
    exists ppc', prod_pc_head (ppc' k) /\ (forall k0, k0 <> k -> ppc' k0 = ppc k0) /\ tr_inv_body st p ppc' cpc gphase.
  Proof.
    intros st p ppc cpc gphase k Hinv Hk Epc.
    assert (Hnp2 : gphase <> 2) by (intro Hg2; destruct (ti_phase2 _ _ _ _ _ Hinv Hg2) as (_ & Hp & _); specialize (Hp k Hk); congruence).
    case_eq (tr_clustered tp); intros Hcl.
    - destruct (tr_norm_prod_once st p ppc cpc gphase k TPPCSyncEnd Hinv Hk) as (ppc' & Hpk & Hpo & Hi');
        [.. | exists ppc'; split_and; [rewrite Hpk; exact I | exact Hpo | exact Hi']].
      all: intros; rewrite ?Epc; unfold prod_pc_acts, cl_end; rewrite ?Hcl; cbn; try reflexivity; try congruence; try exact Hcl; try exact I; try discriminate.
    - destruct (tr_norm_prod_once st p ppc cpc gphase k TPPDone Hinv Hk) as (ppc' & Hpk & Hpo & Hi');
        [.. | exists ppc'; split_and; [rewrite Hpk; exact I | exact Hpo | exact Hi']].
      all: intros; rewrite ?Epc; unfold prod_pc_acts, cl_end; rewrite ?Hcl; cbn; try reflexivity; try congruence; try exact I; try discriminate.
  Qed.

  Lemma tr_inv_norm_prod_tail : forall st p ppc cpc gphase k d sub,
    tr_inv_body st p ppc cpc gphase -> k < NC -> ppc k = TPPTail d sub ->
    exists ppc', prod_pc_head (ppc' k) /\ (forall k0, k0 <> k -> ppc' k0 = ppc k0) /\ tr_inv_body st p ppc' cpc gphase.
  Proof.
    intros st p ppc cpc gphase k d sub Hinv Hk Epc.
    pose proof (tr_HSR tp Hwf) as HSR.
    pose proof (ti_ppc_wf _ _ _ _ _ Hinv k Hk) as Hwfk. rewrite Epc in Hwfk; cbn in Hwfk.
    destruct Hwfk as [Hd Hsub].
    assert (Hnp2 : gphase <> 2) by (intro Hg2; destruct (ti_phase2 _ _ _ _ _ Hinv Hg2) as (_ & Hp & _); specialize (Hp k Hk); congruence).
    destruct sub as [[|a rem] | | [|a rem]].
    - destruct (tr_norm_prod_once st p ppc cpc gphase k (TPPTail d TPTailWait) Hinv Hk) as (ppc' & Hpk & Hpo & Hi');
        [.. | exists ppc'; split_and; [rewrite Hpk; exact I | exact Hpo | exact Hi']].
      all: intros; rewrite ?Epc; cbn; try reflexivity; try congruence; try (split; [exact Hd | exact I]); try discriminate.
    - exists ppc; split_and; [rewrite Epc; exact I | auto | exact Hinv].
    - exists ppc; split_and; [rewrite Epc; exact I | auto | exact Hinv].
    - destruct (Nat.lt_ge_cases (S d) SR) as [Hlt | Hge].
      + destruct (tr_norm_prod_once st p ppc cpc gphase k (TPPTail (S d) (TPTailPre (trp_prod_tail_pre P k (S d)))) Hinv Hk) as (ppc' & Hpk & Hpo & Hi').
        * rewrite Epc; cbn [prod_pc_acts app]. rewrite (prod_tail_from_unfold k (S d) Hlt).
          unfold tr_prod_tail_step. rewrite <- !app_assoc. reflexivity.
        * cbn; split; [exact Hlt | apply (trp_Hprod_tail_pre tp P Hpok k (S d) Hk Hlt)].
        * rewrite Epc; reflexivity.
        * intros _ _; discriminate.
        * rewrite Epc; reflexivity.
        * rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * congruence.
        * destruct (trp_prod_tail_pre P k (S d)) eqn:Epre.
          -- destruct (tr_norm_prod_once st p ppc' cpc gphase k (TPPTail (S d) TPTailWait) Hi' Hk) as (ppc'' & Hpk'' & Hpo'' & Hi'');
               [.. | exists ppc''; split_and; [rewrite Hpk''; exact I | intros k0 Hne; rewrite Hpo'', Hpo by exact Hne; reflexivity | exact Hi'']].
             all: intros; rewrite ?Hpk; cbn; try reflexivity; try congruence; try (split; [exact Hlt | exact I]); try discriminate.
          -- exists ppc'; split_and; [rewrite Hpk; exact I | exact Hpo | exact Hi'].
      + destruct (tr_norm_prod_once st p ppc cpc gphase k (TPPPost (trp_prod_post P k)) Hinv Hk) as (ppc' & Hpk & Hpo & Hi').
        * rewrite Epc; cbn [prod_pc_acts app]. unfold prod_tail_from.
          replace (SR - S d) with 0 by lia. cbn. reflexivity.
        * cbn; apply (trp_Hprod_post tp P Hpok k Hk).
        * rewrite Epc; reflexivity.
        * intros _ _; discriminate.
        * rewrite Epc; reflexivity.
        * rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * congruence.
        * destruct (trp_prod_post P k) eqn:Epost.
          -- destruct (tr_inv_norm_prod_post st p ppc' cpc gphase k Hi' Hk Hpk) as (ppc'' & Hh & Hpo'' & Hi'').
             exists ppc''; split_and; [exact Hh | intros k0 Hne; rewrite Hpo'', Hpo by exact Hne; reflexivity | exact Hi''].
          -- exists ppc'; split_and; [rewrite Hpk; exact I | exact Hpo | exact Hi'].
    - exists ppc; split_and; [rewrite Epc; exact I | auto | exact Hinv].
  Qed.

  Lemma tr_inv_norm_prod : forall st p ppc cpc gphase k,
    tr_inv_body st p ppc cpc gphase -> k < NC ->
    exists ppc', prod_pc_head (ppc' k) /\ (forall k0, k0 <> k -> ppc' k0 = ppc k0) /\ tr_inv_body st p ppc' cpc gphase.
  Proof.
    intros st p ppc cpc gphase k Hinv Hk.
    pose proof (tr_HSR tp Hwf) as HSR.
    pose proof (ti_ppc_wf _ _ _ _ _ Hinv k Hk) as Hwfk.
    destruct (ppc k) as [[|a rem] | idx ie | | | | [|a rem] | g sub | d sub | [|a rem] | | ] eqn:Epc;
      try (exists ppc; split_and; [rewrite Epc; exact I | auto | exact Hinv]).
    - (* TPPInitSc [] *)
      assert (Hnp2 : gphase <> 2) by (intro Hg2; destruct (ti_phase2 _ _ _ _ _ Hinv Hg2) as (_ & Hp & _); specialize (Hp k Hk); congruence).
      destruct (tr_norm_prod_once st p ppc cpc gphase k (TPPMbar 0 false) Hinv Hk) as (ppc' & Hpk & Hpo & Hi').
      + rewrite Epc; unfold prod_pc_acts, tr_mbar_init_acts; fold SR.
        replace SR with (S (SR - 1)) at 2 by lia. cbn [seq flat_map app].
        rewrite <- !app_assoc; cbn [app]. reflexivity.
      + cbn; lia.
      + rewrite Epc; reflexivity.
      + intros _ _; discriminate.
      + rewrite Epc; reflexivity.
      + rewrite Epc; reflexivity.
      + intros r is_e Hr; rewrite Epc; cbn; rewrite ?andb_false_r; reflexivity.
      + intros; rewrite Epc; reflexivity.
      + intros; rewrite Epc; reflexivity.
      + intros; rewrite Epc; reflexivity.
      + intros; rewrite Epc; reflexivity.
      + intros; rewrite Epc; reflexivity.
      + congruence.
      + exists ppc'; split_and; [rewrite Hpk; exact I | exact Hpo | exact Hi'].
    - (* TPPPre [] *)
      assert (Hnp2 : gphase <> 2) by (intro Hg2; destruct (ti_phase2 _ _ _ _ _ Hinv Hg2) as (_ & Hp & _); specialize (Hp k Hk); congruence).
      destruct (Nat.eq_dec N 0) as [HN0 | HNpos].
      + destruct (tr_norm_prod_once st p ppc cpc gphase k (TPPTail 0 (TPTailPre (trp_prod_tail_pre P k 0))) Hinv Hk) as (ppc' & Hpk & Hpo & Hi').
        * rewrite Epc; cbn [prod_pc_acts app]. unfold prod_chunks_from.
          rewrite (prod_tail_from_unfold k 0 ltac:(lia)). unfold tr_prod_tail_step; fold T C N SR.
          rewrite HN0; cbn [Nat.sub seq flat_map app]. rewrite <- !app_assoc; cbn [app]; reflexivity.
        * cbn; split; [lia | apply (trp_Hprod_tail_pre tp P Hpok k 0 Hk ltac:(lia))].
        * rewrite Epc; reflexivity.
        * intros _ _; discriminate.
        * rewrite Epc; reflexivity.
        * rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; unfold tpp_started; cbn; rewrite HN0; reflexivity.
        * intros; rewrite Epc; unfold tpp_exp; cbn; rewrite HN0; reflexivity.
        * intros; rewrite Epc; unfold tpp_leg_rawA; cbn; rewrite HN0; reflexivity.
        * intros; rewrite Epc; unfold tpp_leg_ownB; cbn; rewrite HN0; reflexivity.
        * intros; rewrite Epc; unfold tpp_leg_peerB; cbn; rewrite HN0; reflexivity.
        * congruence.
        * destruct (tr_inv_norm_prod_tail st p ppc' cpc gphase k 0 _ Hi' Hk Hpk) as (ppc'' & Hh & Hpo'' & Hi'').
          exists ppc''; split_and; [exact Hh | intros k0 Hne; rewrite Hpo'', Hpo by exact Hne; reflexivity | exact Hi''].
      + destruct (tr_norm_prod_once st p ppc cpc gphase k (TPPChunk 0 (TPPre (trp_prod_chunk_pre P k 0))) Hinv Hk) as (ppc' & Hpk & Hpo & Hi').
        * rewrite Epc; cbn [prod_pc_acts app]. rewrite (prod_chunks_from_unfold k 0 ltac:(lia)).
          unfold tr_prod_chunk_acts. rewrite <- !app_assoc; reflexivity.
        * cbn; split; [lia | apply (trp_Hprod_chunk_pre tp P Hpok k 0 Hk ltac:(lia))].
        * rewrite Epc; reflexivity.
        * intros _ _; discriminate.
        * rewrite Epc; reflexivity.
        * rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; unfold tpp_started; cbn; rewrite ?andb_false_r; reflexivity.
        * intros; rewrite Epc; unfold tpp_exp; cbn; rewrite ?andb_false_r; reflexivity.
        * intros; rewrite Epc; unfold tpp_leg_rawA; cbn; rewrite ?andb_false_r; reflexivity.
        * intros; rewrite Epc; unfold tpp_leg_ownB; cbn; rewrite ?andb_false_r; reflexivity.
        * intros; rewrite Epc; unfold tpp_leg_peerB; cbn; rewrite !andb_false_r; reflexivity.
        * congruence.
        * destruct (trp_prod_chunk_pre P k 0) eqn:Epre.
          -- destruct (tr_norm_prod_once st p ppc' cpc gphase k (TPPChunk 0 TPWait) Hi' Hk) as (ppc'' & Hpk'' & Hpo'' & Hi'');
               [.. | exists ppc''; split_and; [rewrite Hpk''; exact I | intros k0 Hne; rewrite Hpo'', Hpo by exact Hne; reflexivity | exact Hi'']].
             all: intros; rewrite ?Hpk; cbn; try reflexivity; try congruence; try (split; [lia | exact I]); try discriminate.
          -- exists ppc'; split_and; [rewrite Hpk; exact I | exact Hpo | exact Hi'].
    - (* TPPChunk g sub *)
      assert (Hnp2 : gphase <> 2) by (intro Hg2; destruct (ti_phase2 _ _ _ _ _ Hinv Hg2) as (_ & Hp & _); specialize (Hp k Hk); congruence).
      cbn in Hwfk; destruct Hwfk as [Hg Hsub].
      destruct sub as [[|a rem] | | [|a rem] | | | | | [|a rem]];
        try (exists ppc; split_and; [rewrite Epc; exact I | auto | exact Hinv]).
      + destruct (tr_norm_prod_once st p ppc cpc gphase k (TPPChunk g TPWait) Hinv Hk) as (ppc' & Hpk & Hpo & Hi');
          [.. | exists ppc'; split_and; [rewrite Hpk; exact I | exact Hpo | exact Hi']].
        all: intros; rewrite ?Epc; cbn; try reflexivity; try congruence; try (split; [exact Hg | exact I]); try discriminate.
      + destruct (tr_norm_prod_once st p ppc cpc gphase k (TPPChunk g TPExp) Hinv Hk) as (ppc' & Hpk & Hpo & Hi');
          [.. | exists ppc'; split_and; [rewrite Hpk; exact I | exact Hpo | exact Hi']].
        all: intros; rewrite ?Epc; cbn; try reflexivity; try congruence; try (split; [exact Hg | exact I]); try discriminate.
      + (* TPPost [] *)
        assert (Hrev_step : forall r, r < SR ->
          rev_of SR g r + (if g mod SR =? r then 1 else 0) = rev_of SR (S g) r).
        { intros r Hr. rewrite rev_of_succ by assumption. rewrite Nat.eqb_sym. destruct (r =? g mod SR); lia. }
        destruct (Nat.lt_ge_cases (S g) N) as [Hlt | Hge].
        * destruct (tr_norm_prod_once st p ppc cpc gphase k (TPPChunk (S g) (TPPre (trp_prod_chunk_pre P k (S g)))) Hinv Hk) as (ppc' & Hpk & Hpo & Hi').
          -- rewrite Epc; cbn [prod_pc_acts app]. rewrite (prod_chunks_from_unfold k (S g) Hlt).
             unfold tr_prod_chunk_acts. rewrite <- !app_assoc; reflexivity.
          -- cbn; split; [exact Hlt | apply (trp_Hprod_chunk_pre tp P Hpok k (S g) Hk Hlt)].
          -- rewrite Epc; reflexivity.
          -- intros _ _; discriminate.
          -- rewrite Epc; reflexivity.
          -- rewrite Epc; reflexivity.
          -- intros; rewrite Epc; reflexivity.
          -- intros r Hr; rewrite Epc; unfold tpp_started; cbn; rewrite ?andb_true_r, ?andb_false_r; rewrite Hrev_step by exact Hr; lia.
          -- intros r Hr; rewrite Epc; unfold tpp_exp; cbn; rewrite ?andb_true_r, ?andb_false_r; rewrite Hrev_step by exact Hr; lia.
          -- intros r Hr; rewrite Epc; unfold tpp_leg_rawA; cbn; rewrite ?andb_true_r, ?andb_false_r; rewrite Hrev_step by exact Hr; lia.
          -- intros r Hr; rewrite Epc; unfold tpp_leg_ownB; cbn; rewrite ?andb_true_r, ?andb_false_r; rewrite Hrev_step by exact Hr; lia.
          -- intros r Hr; rewrite Epc; unfold tpp_leg_peerB; cbn; rewrite ?andb_true_r, ?andb_false_r; rewrite Hrev_step by exact Hr; lia.
          -- congruence.
          -- destruct (trp_prod_chunk_pre P k (S g)) eqn:Epre.
             ++ destruct (tr_norm_prod_once st p ppc' cpc gphase k (TPPChunk (S g) TPWait) Hi' Hk) as (ppc'' & Hpk'' & Hpo'' & Hi'');
                  [.. | exists ppc''; split_and; [rewrite Hpk''; exact I | intros k0 Hne; rewrite Hpo'', Hpo by exact Hne; reflexivity | exact Hi'']].
                all: intros; rewrite ?Hpk; cbn; try reflexivity; try congruence; try (split; [exact Hlt | exact I]); try discriminate.
             ++ exists ppc'; split_and; [rewrite Hpk; exact I | exact Hpo | exact Hi'].
        * assert (HEn : S g = N) by lia.
          destruct (tr_norm_prod_once st p ppc cpc gphase k (TPPTail 0 (TPTailPre (trp_prod_tail_pre P k 0))) Hinv Hk) as (ppc' & Hpk & Hpo & Hi').
          -- rewrite Epc; cbn [prod_pc_acts app]. unfold prod_chunks_from.
             replace (N - S g) with 0 by lia. cbn [seq flat_map app].
             rewrite (prod_tail_from_unfold k 0 ltac:(lia)). unfold tr_prod_tail_step. rewrite <- !app_assoc; reflexivity.
          -- cbn; split; [lia | apply (trp_Hprod_tail_pre tp P Hpok k 0 Hk ltac:(lia))].
          -- rewrite Epc; reflexivity.
          -- intros _ _; discriminate.
          -- rewrite Epc; reflexivity.
          -- rewrite Epc; reflexivity.
          -- intros; rewrite Epc; reflexivity.
          -- intros r Hr; rewrite Epc; unfold tpp_started; cbn; rewrite ?andb_true_r, ?andb_false_r; rewrite Hrev_step, HEn by exact Hr; lia.
          -- intros r Hr; rewrite Epc; unfold tpp_exp; cbn; rewrite ?andb_true_r, ?andb_false_r; rewrite Hrev_step, HEn by exact Hr; lia.
          -- intros r Hr; rewrite Epc; unfold tpp_leg_rawA; cbn; rewrite ?andb_true_r, ?andb_false_r; rewrite Hrev_step, HEn by exact Hr; lia.
          -- intros r Hr; rewrite Epc; unfold tpp_leg_ownB; cbn; rewrite ?andb_true_r, ?andb_false_r; rewrite Hrev_step, HEn by exact Hr; lia.
          -- intros r Hr; rewrite Epc; unfold tpp_leg_peerB; cbn; rewrite ?andb_true_r, ?andb_false_r; rewrite Hrev_step, HEn by exact Hr; lia.
          -- congruence.
          -- destruct (tr_inv_norm_prod_tail st p ppc' cpc gphase k 0 _ Hi' Hk Hpk) as (ppc'' & Hh & Hpo'' & Hi'').
             exists ppc''; split_and; [exact Hh | intros k0 Hne; rewrite Hpo'', Hpo by exact Hne; reflexivity | exact Hi''].
    - (* TPPTail *)
      eapply tr_inv_norm_prod_tail; eassumption.
    - (* TPPPost [] *)
      eapply tr_inv_norm_prod_post; eassumption.
  Qed.

  (** Single-step consumer empty-list normalization (no funext). *)
  Lemma tr_norm_cons_once : forall st p ppc cpc gphase k c pc',
    tr_inv_body st p ppc cpc gphase -> k < NC -> c < 2 ->
    cons_pc_acts k c pc' = cons_pc_acts k c (cpc k c) ->
    cpc_wf k c pc' ->
    tcp_in_init pc' = tcp_in_init (cpc k c) ->
    (tr_clustered tp = true -> cpc k c <> TCPDone -> pc' <> TCPDone) ->
    tcp_past_bar0 pc' = tcp_past_bar0 (cpc k c) ->
    bar1_epoch pc' = bar1_epoch (cpc k c) ->
    (forall r, r < SR -> c_entered pc' r = c_entered (cpc k c) r) ->
    (forall r, r < SR -> c_fenced pc' r = c_fenced (cpc k c) r) ->
    (forall r, r < SR -> c_arrL pc' r = c_arrL (cpc k c) r) ->
    (forall r, r < SR -> c_arrR pc' r = c_arrR (cpc k c) r) ->
    (forall r, r < SR -> cons_reading_raw (cpc k c) r = true -> cons_reading_raw pc' r = true) ->
    cons_wgmma_queued pc' = cons_wgmma_queued (cpc k c) ->
    cons_wgmma_pending pc' = cons_wgmma_pending (cpc k c) ->
    (forall s, s < OP -> op_just_retired (cpc k c) s = true -> op_just_retired pc' s = true) ->
    (forall isB s, s < OP -> op_just_written pc' isB s = op_just_written (cpc k c) isB s) ->
    (forall s, s < OP -> op_fenced_since_write pc' s = op_fenced_since_write (cpc k c) s) ->
    (forall isB, c_g_written pc' isB = c_g_written (cpc k c) isB) ->
    (forall p_par isB, p_par < 2 -> vote_gen pc' p_par isB = vote_gen (cpc k c) p_par isB) ->
    (forall t' isB, vote_pre_bar1 pc' t' isB = vote_pre_bar1 (cpc k c) t' isB) ->
    cons_bulk_stage pc' = cons_bulk_stage (cpc k c) ->
    (forall t ck sub, pc' = TCPChunk t ck sub ->
      match sub with
      | TCCPre _ | TCCWait1 | TCCBar1Pre | TCCAfterW1 _ | TCCMbarWait => True
      | _ => exists sub0, cpc k c = TCPChunk t ck sub0 /\
               match sub0 with
               | TCCPre _ | TCCWait1 | TCCBar1Pre | TCCAfterW1 _ | TCCMbarWait => False
               | _ => True
               end
      end) ->
    (forall t ck rem, pc' = TCPChunk t ck (TCCWgIss rem) ->
      exists rem0, cpc k c = TCPChunk t ck (TCCWgIss rem0)) ->
    (gphase = 2 -> pc' = cpc k c) ->
    exists cpc', cpc' k c = pc' /\
      (forall k0 c0, (k0 <> k \/ c0 <> c) -> cpc' k0 c0 = cpc k0 c0) /\
      tr_inv_body st p ppc cpc' gphase.
  Proof.
    intros st p ppc cpc gphase k c pc' Hinv Hk Hc H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23.
    exists (fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0). split_and.
    - rewrite !Nat.eqb_refl; reflexivity.
    - intros k0 c0 [Hne | Hne];
        [rewrite (proj2 (Nat.eqb_neq k0 k) Hne); reflexivity
        |rewrite (proj2 (Nat.eqb_neq c0 c) Hne), ?andb_false_r; reflexivity].
    - eapply tr_inv_replace_cpc; eassumption.
  Qed.

  Lemma cons_tiles_from_unfold : forall k c t,
    t < T ->
    cons_tiles_from k c t = tr_cons_tile_acts tp P k c t ++ cons_tiles_from k c (S t).
  Proof.
    intros k c t Ht. unfold cons_tiles_from.
    replace (T - t) with (S (T - S t)) by lia.
    cbn [seq flat_map]. rewrite <- !app_assoc. reflexivity.
  Qed.

  Lemma cons_chunks_from_unfold : forall k c t ck,
    ck < C ->
    cons_chunks_from k c t ck = tr_cons_chunk_acts tp P k c t ck ++ cons_chunks_from k c t (S ck).
  Proof.
    intros k c t ck Hck. unfold cons_chunks_from.
    replace (C - ck) with (S (C - S ck)) by lia.
    cbn [seq flat_map]. rewrite <- !app_assoc. reflexivity.
  Qed.

  Ltac tr_cnorm_side Epc :=
    intros; rewrite ?Epc in *; cbn in *; try reflexivity; try congruence; try exact I; try discriminate; try lia.

  Lemma tr_inv_norm_cons_post : forall st p ppc cpc gphase k c,
    tr_inv_body st p ppc cpc gphase -> k < NC -> c < 2 -> cpc k c = TCPPost [] ->
    exists cpc', cons_pc_head (cpc' k c) /\
      (forall k0 c0, (k0 <> k \/ c0 <> c) -> cpc' k0 c0 = cpc k0 c0) /\
      tr_inv_body st p ppc cpc' gphase.
  Proof.
    intros st p ppc cpc gphase k c Hinv Hk Hc Epc.
    assert (Hnp2 : gphase <> 2) by (intro Hg2; destruct (ti_phase2 _ _ _ _ _ Hinv Hg2) as (_ & _ & Hc2 & _); specialize (Hc2 k c Hk Hc); congruence).
    case_eq (tr_clustered tp); intros Hcl.
    - destruct (tr_norm_cons_once st p ppc cpc gphase k c TCPCSyncEnd Hinv Hk Hc) as (cpc' & Hck & Hco & Hi');
        [.. | exists cpc'; split_and; [rewrite Hck; exact I | exact Hco | exact Hi']].
      all: unfold cons_pc_acts, cl_end; rewrite ?Epc, ?Hcl; tr_cnorm_side Epc; try exact Hcl.
    - destruct (tr_norm_cons_once st p ppc cpc gphase k c TCPDone Hinv Hk Hc) as (cpc' & Hck & Hco & Hi');
        [.. | exists cpc'; split_and; [rewrite Hck; exact I | exact Hco | exact Hi']].
      all: unfold cons_pc_acts, cl_end; rewrite ?Epc, ?Hcl; tr_cnorm_side Epc.
  Qed.

  Lemma tr_inv_norm_cons_end : forall st p ppc cpc gphase k c,
    tr_inv_body st p ppc cpc gphase -> k < NC -> c < 2 ->
    (cpc k c = TCPPre [] /\ T = 0) \/ (exists t, cpc k c = TCPEpi t None [] /\ S t = T) ->
    exists cpc', cons_pc_head (cpc' k c) /\
      (forall k0 c0, (k0 <> k \/ c0 <> c) -> cpc' k0 c0 = cpc k0 c0) /\
      tr_inv_body st p ppc cpc' gphase.
  Proof.
    intros st p ppc cpc gphase k c Hinv Hk Hc Hcase.
    pose proof (tr_HSR tp Hwf) as HSR.
    assert (Hnp2 : gphase <> 2).
    { intro Hg2; destruct (ti_phase2 _ _ _ _ _ Hinv Hg2) as (_ & _ & Hc2 & _); specialize (Hc2 k c Hk Hc).
      destruct Hcase as [[E _] | (t & E & _)]; congruence. }
    assert (Hacts_end : cons_pc_acts k c (cpc k c) = cons_end_acts k c).
    { destruct Hcase as [[E HT] | (t & E & HT)].
      - rewrite E; cbn [cons_pc_acts app]; unfold cons_tiles_from; rewrite HT; cbn; reflexivity.
      - rewrite E; cbn [cons_pc_acts flat_map app]; unfold cons_tiles_from; replace (T - S t) with 0 by lia; cbn; reflexivity. }
    assert (Hcnts : tcp_in_init (cpc k c) = false /\ tcp_past_bar0 (cpc k c) = true /\
      bar1_epoch (cpc k c) = T * B_per_tile /\
      (forall r, r < SR -> c_entered (cpc k c) r = rev_of SR N r) /\
      (forall r, r < SR -> c_fenced (cpc k c) r = rev_of SR N r) /\
      (forall r, r < SR -> c_arrL (cpc k c) r = rev_of SR N r) /\
      (forall r, r < SR -> c_arrR (cpc k c) r = rev_of SR N r) /\
      (forall r, r < SR -> cons_reading_raw (cpc k c) r = false) /\
      cons_wgmma_queued (cpc k c) = [] /\ cons_wgmma_pending (cpc k c) = None /\
      (forall s, s < OP -> op_just_retired (cpc k c) s = false) /\
      (forall isB s, s < OP -> op_just_written (cpc k c) isB s = false) /\
      (forall s, s < OP -> op_fenced_since_write (cpc k c) s = false) /\
      (forall isB, c_g_written (cpc k c) isB = N) /\
      (forall p_par isB, p_par < 2 -> vote_gen (cpc k c) p_par isB = prev_vote_gen T p_par) /\
      (forall t' isB, vote_pre_bar1 (cpc k c) t' isB = false) /\
      cons_bulk_stage (cpc k c) = 0).
    { destruct Hcase as [[E HT] | (t & E & HT)]; rewrite E; unfold N;
        split_and; intros;
        cbn [tcp_in_init tcp_past_bar0 bar1_epoch c_entered c_fenced c_arrL c_arrR cons_reading_raw
             cons_wgmma_queued cons_wgmma_pending op_just_retired op_just_written op_fenced_since_write
             c_g_written vote_gen vote_pre_bar1 cons_bulk_stage];
        rewrite ?HT; try rewrite rev_of_0 by exact HSR; cbn; try reflexivity; try lia. }
    destruct Hcnts as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17).
    case_eq (tr_store tp); intros Hst.
    - destruct (tr_norm_cons_once st p ppc cpc gphase k c TCPTailBulkWait Hinv Hk Hc) as (cpc' & Hck & Hco & Hi');
        [.. | exists cpc'; split_and; [rewrite Hck; exact I | exact Hco | exact Hi']].
      all: intros; rewrite ?Hacts_end, ?C1, ?C2, ?C3, ?C4, ?C5, ?C6, ?C7, ?C8, ?C9, ?C10, ?C11, ?C12, ?C13, ?C14, ?C15, ?C16, ?C17 in * by assumption;
        unfold cons_pc_acts, cons_end_acts; rewrite ?Hst; cbn; try reflexivity; try exact Hst; try congruence; try discriminate.
    - destruct (tr_norm_cons_once st p ppc cpc gphase k c (TCPPost (trp_cons_post P k c)) Hinv Hk Hc) as (cpc' & Hck & Hco & Hi').
      all: try (intros; rewrite ?Hacts_end, ?C1, ?C2, ?C3, ?C4, ?C5, ?C6, ?C7, ?C8, ?C9, ?C10, ?C11, ?C12, ?C13, ?C14, ?C15, ?C16, ?C17 in * by assumption;
        unfold cons_pc_acts, cons_end_acts; rewrite ?Hst; cbn; try reflexivity; try congruence; try discriminate;
        try apply (trp_Hcons_post tp P Hpok k c Hk Hc)).
      destruct (trp_cons_post P k c) eqn:Epost.
      + destruct (tr_inv_norm_cons_post st p ppc cpc' gphase k c Hi' Hk Hc Hck) as (cpc'' & Hh & Hco'' & Hi'').
        exists cpc''; split_and; [exact Hh | intros k0 c0 Hne; rewrite Hco'', Hco by exact Hne; reflexivity | exact Hi''].
      + exists cpc'; split_and; [rewrite Hck; exact I | exact Hco | exact Hi'].
  Qed.

  Lemma tr_inv_norm_cons_tile_pre : forall st p ppc cpc gphase k c t,
    tr_inv_body st p ppc cpc gphase -> k < NC -> c < 2 -> cpc k c = TCPTilePre t [] ->
    exists cpc', cons_pc_head (cpc' k c) /\
      (forall k0 c0, (k0 <> k \/ c0 <> c) -> cpc' k0 c0 = cpc k0 c0) /\
      tr_inv_body st p ppc cpc' gphase.
  Proof.
    intros st p ppc cpc gphase k c t Hinv Hk Hc Epc.
    pose proof (trp_HC tp P Hpok) as HC.
    pose proof (ti_cpc_wf _ _ _ _ _ Hinv k c Hk Hc) as Hwfk. rewrite Epc in Hwfk; cbn in Hwfk.
    destruct Hwfk as [Ht _].
    assert (Hnp2 : gphase <> 2) by (intro Hg2; destruct (ti_phase2 _ _ _ _ _ Hinv Hg2) as (_ & _ & Hc2 & _); specialize (Hc2 k c Hk Hc); congruence).
    destruct (tr_norm_cons_once st p ppc cpc gphase k c (TCPChunk t 0 (TCCPre (trp_cons_chunk_pre P k c t 0))) Hinv Hk Hc) as (cpc' & Hck & Hco & Hi').
    - rewrite Epc; cbn [cons_pc_acts app]. rewrite (cons_chunks_from_unfold k c t 0 ltac:(lia)).
      unfold cons_chunk_sub_acts, tr_cons_chunk_acts; fold SR OP C. rewrite <- !app_assoc; cbn [app].
      case (negb (tr_split tp)); case (tr_clustered tp); case (tr_do_promo tp C 0); rewrite <- ?app_assoc; cbn [app]; reflexivity.
    - cbn; split_and; [exact Ht | lia | apply (trp_Hcons_chunk_pre tp P Hpok k c t 0 Hk Hc Ht ltac:(lia))].
    - rewrite Epc; reflexivity.
    - intros _ _; discriminate.
    - rewrite Epc; reflexivity.
    - rewrite Epc; cbn; case (tr_split tp); lia.
    - intros; rewrite Epc; cbn; rewrite Nat.add_0_r; reflexivity.
    - intros; rewrite Epc; cbn; rewrite Nat.add_0_r; reflexivity.
    - intros; rewrite Epc; cbn; rewrite Nat.add_0_r; reflexivity.
    - intros; rewrite Epc; cbn; rewrite Nat.add_0_r; reflexivity.
    - intros; rewrite Epc in *; discriminate.
    - rewrite Epc; reflexivity.
    - rewrite Epc; reflexivity.
    - intros; rewrite Epc in *; discriminate.
    - intros; rewrite Epc; cbn; rewrite ?andb_false_r; reflexivity.
    - intros; rewrite Epc; reflexivity.
    - intros; rewrite Epc; cbn; lia.
    - intros; rewrite Epc; reflexivity.
    - intros; rewrite Epc; reflexivity.
    - rewrite Epc; reflexivity.
    - intros t0 ck0 sub0 Heq; injection Heq as <- <- <-; exact I.
    - intros t0 ck0 rem0 Heq; discriminate.
    - congruence.
    - destruct (trp_cons_chunk_pre P k c t 0) eqn:Epre.
      + destruct (tr_norm_cons_once st p ppc cpc' gphase k c (TCPChunk t 0 TCCWait1) Hi' Hk Hc) as (cpc'' & Hck'' & Hco'' & Hi'');
          [.. | exists cpc''; split_and; [rewrite Hck''; exact I | intros k0 c0 Hne; rewrite Hco'', Hco by exact Hne; reflexivity | exact Hi'']].
        all: intros; rewrite ?Hck in *; cbn in *; try reflexivity; try congruence; try discriminate; try (split_and; [exact Ht | lia | exact I]); try (match goal with H : TCPChunk _ _ _ = TCPChunk _ _ _ |- _ => injection H as <- <- <-; exact I end); try assumption.
      + exists cpc'; split_and; [rewrite Hck; exact I | exact Hco | exact Hi'].
  Qed.

  Lemma tr_inv_norm_cons_epi_list : forall rem_its st p ppc cpc gphase k c t,
    tr_inv_body st p ppc cpc gphase -> k < NC -> c < 2 -> cpc k c = TCPEpi t None rem_its ->
    exists cpc', cons_pc_head (cpc' k c) /\
      (forall k0 c0, (k0 <> k \/ c0 <> c) -> cpc' k0 c0 = cpc k0 c0) /\
      tr_inv_body st p ppc cpc' gphase.
  Proof.
    induction rem_its as [|it rest IH]; intros st p ppc cpc gphase k c t Hinv Hk Hc Epc.
    - pose proof (ti_cpc_wf _ _ _ _ _ Hinv k c Hk Hc) as Hwfk. rewrite Epc in Hwfk; cbn in Hwfk.
      destruct Hwfk as [Ht _].
      assert (Hnp2 : gphase <> 2) by (intro Hg2; destruct (ti_phase2 _ _ _ _ _ Hinv Hg2) as (_ & _ & Hc2 & _); specialize (Hc2 k c Hk Hc); congruence).
      destruct (Nat.lt_ge_cases (S t) T) as [Hlt | Hge].
      + destruct (tr_norm_cons_once st p ppc cpc gphase k c (TCPTilePre (S t) (trp_cons_tile_pre P k c (S t))) Hinv Hk Hc) as (cpc' & Hck & Hco & Hi').
        * rewrite Epc; cbn [cons_pc_acts flat_map app]. rewrite (cons_tiles_from_unfold k c (S t) Hlt).
          unfold tr_cons_tile_acts, cons_chunks_from, cons_tile_after_chunks; rewrite Nat.sub_0_r, <- !app_assoc; reflexivity.
        * cbn; split; [exact Hlt | apply (trp_Hcons_tile_pre tp P Hpok k c (S t) Hk Hc Hlt)].
        * rewrite Epc; reflexivity.
        * intros _ _; discriminate.
        * rewrite Epc; reflexivity.
        * rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc in *; discriminate.
        * rewrite Epc; reflexivity.
        * rewrite Epc; reflexivity.
        * intros; rewrite Epc in *; discriminate.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * rewrite Epc; reflexivity.
        * intros; discriminate.
        * intros; discriminate.
        * congruence.
        * destruct (trp_cons_tile_pre P k c (S t)) eqn:Epre.
          -- destruct (tr_inv_norm_cons_tile_pre st p ppc cpc' gphase k c (S t) Hi' Hk Hc Hck) as (cpc'' & Hh & Hco'' & Hi'').
             exists cpc''; split_and; [exact Hh | intros k0 c0 Hne; rewrite Hco'', Hco by exact Hne; reflexivity | exact Hi''].
          -- exists cpc'; split_and; [rewrite Hck; exact I | exact Hco | exact Hi'].
      + apply tr_inv_norm_cons_end; try assumption. right; exists t; split; [exact Epc | lia].
    - pose proof (ti_cpc_wf _ _ _ _ _ Hinv k c Hk Hc) as Hwfk. rewrite Epc in Hwfk; cbn in Hwfk.
      destruct Hwfk as (Ht & _ & Fepi). inversion Fepi as [|? ? Hit Hrest]; subst.
      assert (Hnp2 : gphase <> 2) by (intro Hg2; destruct (ti_phase2 _ _ _ _ _ Hinv Hg2) as (_ & _ & Hc2 & _); specialize (Hc2 k c Hk Hc); congruence).
      destruct it as [acts | pre_sc wr_sc post_sc]; cbn [tr_epi_item_ok] in Hit.
      + destruct acts as [|a acts'].
        * destruct (tr_norm_cons_once st p ppc cpc gphase k c (TCPEpi t None rest) Hinv Hk Hc) as (cpc' & Hck & Hco & Hi');
            [.. | destruct (IH st p ppc cpc' gphase k c t Hi' Hk Hc Hck) as (cpc'' & Hh & Hco'' & Hi'');
                  exists cpc''; split_and; [exact Hh | intros k0 c0 Hne; rewrite Hco'', Hco by exact Hne; reflexivity | exact Hi'']].
          all: intros; rewrite ?Epc in *; cbn in *; try reflexivity; try congruence; try discriminate; try (split_and; [exact Ht | exact I | exact Hrest]).
        * destruct (tr_norm_cons_once st p ppc cpc gphase k c (TCPEpi t (Some (TEISc (a :: acts'))) rest) Hinv Hk Hc) as (cpc' & Hck & Hco & Hi');
            [.. | exists cpc'; split_and; [rewrite Hck; exact I | exact Hco | exact Hi']].
          all: intros; rewrite ?Epc in *; cbn in *; try rewrite <- !app_assoc; try reflexivity; try congruence; try discriminate;
            try (split_and; [exact Ht | exact Hit | exact Hrest]).
      + destruct Hit as (Hst & Hpre & Hwr & Hpost).
        destruct pre_sc as [|a pre'].
        * destruct (tr_norm_cons_once st p ppc cpc gphase k c (TCPEpi t (Some (TEIBulkWait wr_sc post_sc)) rest) Hinv Hk Hc) as (cpc' & Hck & Hco & Hi');
            [.. | exists cpc'; split_and; [rewrite Hck; exact I | exact Hco | exact Hi']].
          all: intros; rewrite ?Epc in *; cbn in *; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; try reflexivity; try congruence; try discriminate;
            try (split_and; assumption).
        * destruct (tr_norm_cons_once st p ppc cpc gphase k c (TCPEpi t (Some (TEIBulkPre (a :: pre') wr_sc post_sc)) rest) Hinv Hk Hc) as (cpc' & Hck & Hco & Hi');
            [.. | exists cpc'; split_and; [rewrite Hck; exact I | exact Hco | exact Hi']].
          all: intros; rewrite ?Epc in *; cbn in *; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; try reflexivity; try congruence; try discriminate;
            try (split_and; assumption).
  Qed.

  Lemma tr_inv_norm_cons : forall st p ppc cpc gphase k c,
    tr_inv_body st p ppc cpc gphase -> k < NC -> c < 2 ->
    exists cpc', cons_pc_head (cpc' k c) /\
      (forall k0 c0, (k0 <> k \/ c0 <> c) -> cpc' k0 c0 = cpc k0 c0) /\
      tr_inv_body st p ppc cpc' gphase.
  Proof.
    intros st p ppc cpc gphase k c Hinv Hk Hc.
    pose proof (tr_HSR tp Hwf) as HSR. pose proof (tr_OP_bounds tp Hwf) as HOP. pose proof (trp_HC tp P Hpok) as HC.
    pose proof (ti_cpc_wf _ _ _ _ _ Hinv k c Hk Hc) as Hwfk.
    destruct (cpc k c) as [[|a rem] | | | [|a rem] | t [|a rem] | t ck sub | t | t sub | t sub rem_its | | [|a rem] | | ] eqn:Epc;
      try (exists cpc; split_and; [rewrite Epc; exact I | auto | exact Hinv]).
    - (* TCPInitSc [] *)
      assert (Hnp2 : gphase <> 2) by (intro Hg2; destruct (ti_phase2 _ _ _ _ _ Hinv Hg2) as (_ & _ & Hc2 & _); specialize (Hc2 k c Hk Hc); congruence).
      destruct (tr_norm_cons_once st p ppc cpc gphase k c TCPBar0 Hinv Hk Hc) as (cpc' & Hck & Hco & Hi');
        [.. | exists cpc'; split_and; [rewrite Hck; exact I | exact Hco | exact Hi']].
      all: tr_cnorm_side Epc.
    - (* TCPPre [] *)
      assert (Hnp2 : gphase <> 2) by (intro Hg2; destruct (ti_phase2 _ _ _ _ _ Hinv Hg2) as (_ & _ & Hc2 & _); specialize (Hc2 k c Hk Hc); congruence).
      destruct (Nat.eq_dec T 0) as [HT0 | HTpos].
      + apply tr_inv_norm_cons_end; try assumption. left; auto.
      + destruct (tr_norm_cons_once st p ppc cpc gphase k c (TCPTilePre 0 (trp_cons_tile_pre P k c 0)) Hinv Hk Hc) as (cpc' & Hck & Hco & Hi').
        * rewrite Epc; cbn [cons_pc_acts app]. rewrite (cons_tiles_from_unfold k c 0 ltac:(lia)).
          unfold tr_cons_tile_acts, cons_chunks_from, cons_tile_after_chunks; rewrite Nat.sub_0_r, <- !app_assoc; reflexivity.
        * cbn; split; [lia | apply (trp_Hcons_tile_pre tp P Hpok k c 0 Hk Hc ltac:(lia))].
        * rewrite Epc; reflexivity.
        * intros _ _; discriminate.
        * rewrite Epc; reflexivity.
        * rewrite Epc; reflexivity.
        * intros; rewrite Epc; cbn; rewrite rev_of_0 by exact HSR; reflexivity.
        * intros; rewrite Epc; cbn; rewrite rev_of_0 by exact HSR; reflexivity.
        * intros; rewrite Epc; cbn; rewrite rev_of_0 by exact HSR; reflexivity.
        * intros; rewrite Epc; cbn; rewrite rev_of_0 by exact HSR; reflexivity.
        * intros; rewrite Epc in *; discriminate.
        * rewrite Epc; reflexivity.
        * rewrite Epc; reflexivity.
        * intros; rewrite Epc in *; discriminate.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * rewrite Epc; reflexivity.
        * intros; discriminate.
        * intros; discriminate.
        * congruence.
        * destruct (trp_cons_tile_pre P k c 0) eqn:Epre.
          -- destruct (tr_inv_norm_cons_tile_pre st p ppc cpc' gphase k c 0 Hi' Hk Hc Hck) as (cpc'' & Hh & Hco'' & Hi'').
             exists cpc''; split_and; [exact Hh | intros k0 c0 Hne; rewrite Hco'', Hco by exact Hne; reflexivity | exact Hi''].
          -- exists cpc'; split_and; [rewrite Hck; exact I | exact Hco | exact Hi'].
    - (* TCPTilePre t [] *)
      eapply tr_inv_norm_cons_tile_pre; eassumption.
    - (* TCPChunk t ck sub *)
      assert (Hnp2 : gphase <> 2) by (intro Hg2; destruct (ti_phase2 _ _ _ _ _ Hinv Hg2) as (_ & _ & Hc2 & _); specialize (Hc2 k c Hk Hc); congruence).
      cbn in Hwfk; destruct Hwfk as (Ht & Hck & Hsub).
      Ltac norm_cchunk_same st p ppc cpc gphase k c t ck Epc Ht Hck next_sub :=
        destruct (tr_norm_cons_once st p ppc cpc gphase k c (TCPChunk t ck next_sub) ltac:(assumption) ltac:(assumption) ltac:(assumption)) as (cpc' & Hck' & Hco' & Hi');
        [.. | exists cpc'; split_and; [rewrite Hck'; exact I | exact Hco' | exact Hi']];
        intros; rewrite ?Epc in *; cbn in *; try reflexivity; try congruence; try discriminate;
          try (split_and; [exact Ht | exact Hck | exact I]);
          try (match goal with H : TCPChunk _ _ next_sub = TCPChunk _ _ _ |- _ =>
                 inversion H; subst; cbn; (exact I || (eexists; split; [reflexivity | exact I])) end);
          try assumption.
      destruct sub as [[|a rem] | | | [|a rem] | | [|a rem] | | [|a rem] | | [|a rem] | | | | | [|a rem] | | [|a rem] | | [|a rem] | | [|a rem]];
        try (exists cpc; split_and; [rewrite Epc; exact I | auto | exact Hinv]).
      + norm_cchunk_same st p ppc cpc gphase k c t ck Epc Ht Hck TCCWait1.
      + norm_cchunk_same st p ppc cpc gphase k c t ck Epc Ht Hck TCCMbarWait.
      + norm_cchunk_same st p ppc cpc gphase k c t ck Epc Ht Hck TCCWrOpA.
      + norm_cchunk_same st p ppc cpc gphase k c t ck Epc Ht Hck TCCWrOpB.
      + norm_cchunk_same st p ppc cpc gphase k c t ck Epc Ht Hck TCCFenceProxy.
      + norm_cchunk_same st p ppc cpc gphase k c t ck Epc Ht Hck TCCWgFence.
      + norm_cchunk_same st p ppc cpc gphase k c t ck Epc Ht Hck TCCWgComm.
      + (* TCCPostWg [] *)
        case_eq (tr_do_promo tp C ck); intros Hpr.
        * destruct (tr_norm_cons_once st p ppc cpc gphase k c (TCPChunk t ck TCCPromoWait) Hinv Hk Hc) as (cpc' & Hck' & Hco' & Hi');
            [.. | exists cpc'; split_and; [rewrite Hck'; exact I | exact Hco' | exact Hi']].
          all: intros; rewrite ?Epc in *; unfold cons_pc_acts, cons_chunk_sub_acts; rewrite ?Hpr; cbn in *;
            try reflexivity; try congruence; try discriminate;
            try (split_and; [exact Ht | exact Hck | exact Hpr]);
            try (match goal with H : TCPChunk _ _ TCCPromoWait = TCPChunk _ _ _ |- _ => inversion H; subst; cbn; eexists; split; [reflexivity | exact I] end).
        * destruct (Nat.lt_ge_cases (S ck) C) as [Hlt | Hge].
          -- destruct (tr_norm_cons_once st p ppc cpc gphase k c (TCPChunk t (S ck) (TCCPre (trp_cons_chunk_pre P k c t (S ck)))) Hinv Hk Hc) as (cpc' & Hck' & Hco' & Hi').
             ++ rewrite Epc; unfold cons_pc_acts, cons_chunk_sub_acts; rewrite Hpr; cbn [app].
                rewrite (cons_chunks_from_unfold k c t (S ck) Hlt). unfold tr_cons_chunk_acts; fold SR OP C.
                rewrite <- !app_assoc; cbn [app].
                case (negb (tr_split tp)); case (tr_clustered tp); case (tr_do_promo tp C (S ck)); rewrite <- ?app_assoc; cbn [app]; reflexivity.
             ++ cbn; split_and; [exact Ht | exact Hlt | apply (trp_Hcons_chunk_pre tp P Hpok k c t (S ck) Hk Hc Ht Hlt)].
             ++ rewrite Epc; reflexivity.
             ++ intros _ _; discriminate.
             ++ rewrite Epc; reflexivity.
             ++ rewrite Epc; cbn; case (tr_split tp); lia.
             ++ intros; rewrite Epc; cbn; replace (t * C + S ck) with (S (t * C + ck)) by lia; reflexivity.
             ++ intros; rewrite Epc; cbn; replace (t * C + S ck) with (S (t * C + ck)) by lia; reflexivity.
             ++ intros; rewrite Epc; cbn; replace (t * C + S ck) with (S (t * C + ck)) by lia; reflexivity.
             ++ intros; rewrite Epc; cbn; replace (t * C + S ck) with (S (t * C + ck)) by lia; reflexivity.
             ++ intros; rewrite Epc in *; discriminate.
             ++ rewrite Epc; cbn [cons_wgmma_queued]. replace (S ck - 1) with ck by lia. rewrite Hpr; cbn [Nat.eqb orb].
                replace (t * C + S ck - 1) with (t * C + ck) by lia.
                replace (S ck =? 1) with (ck =? 0) by (destruct ck; reflexivity).
                replace (S ck - 2) with (ck - 1) by lia.
                replace (t * C + S ck - 2) with (t * C + ck - 1) by lia.
                destruct ((ck =? 0) || tr_do_promo tp C (ck - 1)); reflexivity.
             ++ rewrite Epc; reflexivity.
             ++ intros s Hs Hjr; rewrite Epc in Hjr; cbn [op_just_retired] in Hjr; case (tr_split tp) in Hjr; discriminate.
             ++ intros; rewrite Epc; cbn; rewrite !andb_false_r; reflexivity.
             ++ intros; rewrite Epc; reflexivity.
             ++ intros; rewrite Epc; cbn; lia.
             ++ intros; rewrite Epc; reflexivity.
             ++ intros; rewrite Epc; reflexivity.
             ++ rewrite Epc; reflexivity.
             ++ intros t0 ck0 sub0 Heq; injection Heq as <- <- <-; exact I.
             ++ intros; discriminate.
             ++ congruence.
             ++ destruct (trp_cons_chunk_pre P k c t (S ck)) eqn:Epre.
                ** destruct (tr_norm_cons_once st p ppc cpc' gphase k c (TCPChunk t (S ck) TCCWait1) Hi' Hk Hc) as (cpc'' & Hck'' & Hco'' & Hi'');
                     [.. | exists cpc''; split_and; [rewrite Hck''; exact I | intros k0 c0 Hne; rewrite Hco'', Hco' by exact Hne; reflexivity | exact Hi'']].
                   all: intros; rewrite ?Hck' in *; cbn in *; try reflexivity; try congruence; try discriminate; try (split_and; [exact Ht | exact Hlt | exact I]); try (match goal with H : TCPChunk _ _ _ = TCPChunk _ _ _ |- _ => injection H as <- <- <-; exact I end); try assumption.
                ** exists cpc'; split_and; [rewrite Hck'; exact I | exact Hco' | exact Hi'].
          -- assert (Hsp : tr_split tp = false).
             { unfold tr_do_promo in Hpr. case_eq (tr_split tp); intros Hsp0; [|reflexivity].
               rewrite Hsp0 in Hpr. replace (ck =? C - 1) with true in Hpr by (symmetry; apply Nat.eqb_eq; lia).
               rewrite orb_true_r in Hpr; discriminate. }
             destruct (tr_norm_cons_once st p ppc cpc gphase k c (TCPTileDrain t) Hinv Hk Hc) as (cpc' & Hck' & Hco' & Hi');
               [.. | exists cpc'; split_and; [rewrite Hck'; exact I | exact Hco' | exact Hi']].
             ++ rewrite Epc; unfold cons_pc_acts, cons_chunk_sub_acts, cons_chunks_from, cons_tile_after_chunks.
                rewrite Hpr, Hsp; replace (C - S ck) with 0 by lia; cbn; reflexivity.
             ++ cbn; auto.
             ++ rewrite Epc; reflexivity.
             ++ intros _ _; discriminate.
             ++ rewrite Epc; reflexivity.
             ++ rewrite Epc; cbn; rewrite Hsp; lia.
             ++ intros; rewrite Epc; cbn; replace (C + t * C) with (S (t * C + ck)) by lia; reflexivity.
             ++ intros; rewrite Epc; cbn; replace (C + t * C) with (S (t * C + ck)) by lia; reflexivity.
             ++ intros; rewrite Epc; cbn; replace (C + t * C) with (S (t * C + ck)) by lia; reflexivity.
             ++ intros; rewrite Epc; cbn; replace (C + t * C) with (S (t * C + ck)) by lia; reflexivity.
             ++ intros; rewrite Epc in *; discriminate.
             ++ rewrite Epc; cbn [cons_wgmma_queued]; unfold tr_do_promo; rewrite Hsp; cbn [andb orb].
                replace (S t * C - 1) with (t * C + ck) by lia.
                destruct (Nat.eqb_spec C 1) as [HC1 | HCn1].
                ** replace ck with 0 by lia; reflexivity.
                ** replace (ck =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
                   replace (S t * C - 2) with (t * C + ck - 1) by lia; reflexivity.
             ++ rewrite Epc; reflexivity.
             ++ intros s Hs Hjr; rewrite Epc in Hjr; cbn [op_just_retired] in Hjr; case (tr_split tp) in Hjr; discriminate.
             ++ intros; rewrite Epc; cbn; rewrite !andb_false_r; reflexivity.
             ++ intros; rewrite Epc; reflexivity.
             ++ intros; rewrite Epc; cbn; lia.
             ++ intros; rewrite Epc; reflexivity.
             ++ intros; rewrite Epc; reflexivity.
             ++ rewrite Epc; reflexivity.
             ++ intros; discriminate.
             ++ intros; discriminate.
             ++ congruence.
      + (* TCCPromoSc [] *)
        destruct Hsub as [Hpr _].
        assert (Hsp : tr_split tp = true) by (unfold tr_do_promo in Hpr; apply andb_prop in Hpr; tauto).
        destruct (Nat.lt_ge_cases (S ck) C) as [Hlt | Hge].
        * destruct (tr_norm_cons_once st p ppc cpc gphase k c (TCPChunk t (S ck) (TCCPre (trp_cons_chunk_pre P k c t (S ck)))) Hinv Hk Hc) as (cpc' & Hck' & Hco' & Hi').
          -- rewrite Epc; unfold cons_pc_acts, cons_chunk_sub_acts; cbn [app].
             rewrite (cons_chunks_from_unfold k c t (S ck) Hlt). unfold tr_cons_chunk_acts; fold SR OP C.
             rewrite <- !app_assoc; cbn [app].
             case (negb (tr_split tp)); case (tr_clustered tp); case (tr_do_promo tp C (S ck)); rewrite <- ?app_assoc; cbn [app]; reflexivity.
          -- cbn; split_and; [exact Ht | exact Hlt | apply (trp_Hcons_chunk_pre tp P Hpok k c t (S ck) Hk Hc Ht Hlt)].
          -- rewrite Epc; reflexivity.
          -- intros _ _; discriminate.
          -- rewrite Epc; reflexivity.
          -- rewrite Epc; cbn; rewrite Hsp; lia.
          -- intros; rewrite Epc; cbn; replace (t * C + S ck) with (S (t * C + ck)) by lia; reflexivity.
          -- intros; rewrite Epc; cbn; replace (t * C + S ck) with (S (t * C + ck)) by lia; reflexivity.
          -- intros; rewrite Epc; cbn; replace (t * C + S ck) with (S (t * C + ck)) by lia; reflexivity.
          -- intros; rewrite Epc; cbn; replace (t * C + S ck) with (S (t * C + ck)) by lia; reflexivity.
          -- intros; rewrite Epc in *; discriminate.
          -- rewrite Epc; cbn [cons_wgmma_queued]; replace (S ck - 1) with ck by lia; rewrite Hpr; reflexivity.
          -- rewrite Epc; reflexivity.
          -- intros s Hs Hjr; rewrite Epc in Hjr; cbn [op_just_retired] in Hjr |- *; rewrite Hsp in Hjr |- *.
             replace (S ck - 1) with ck by lia. rewrite Hpr; cbn [Nat.eqb negb andb].
             replace (t * C + S ck - 1) with (t * C + ck) by lia.
             replace (t * C + S ck - 2) with (t * C + ck - 1) by lia.
             replace (S ck =? 1) with (ck =? 0) by (destruct ck; reflexivity). exact Hjr.
          -- intros; rewrite Epc; cbn; rewrite !andb_false_r; reflexivity.
          -- intros; rewrite Epc; reflexivity.
          -- intros; rewrite Epc; cbn; lia.
          -- intros; rewrite Epc; reflexivity.
          -- intros; rewrite Epc; reflexivity.
          -- rewrite Epc; reflexivity.
          -- intros t0 ck0 sub0 Heq; injection Heq as <- <- <-; exact I.
          -- intros; discriminate.
          -- congruence.
          -- destruct (trp_cons_chunk_pre P k c t (S ck)) eqn:Epre.
             ++ destruct (tr_norm_cons_once st p ppc cpc' gphase k c (TCPChunk t (S ck) TCCWait1) Hi' Hk Hc) as (cpc'' & Hck'' & Hco'' & Hi'');
                  [.. | exists cpc''; split_and; [rewrite Hck''; exact I | intros k0 c0 Hne; rewrite Hco'', Hco' by exact Hne; reflexivity | exact Hi'']].
                all: intros; rewrite ?Hck' in *; cbn in *; try reflexivity; try congruence; try discriminate; try (split_and; [exact Ht | exact Hlt | exact I]); try (match goal with H : TCPChunk _ _ _ = TCPChunk _ _ _ |- _ => injection H as <- <- <-; exact I end); try assumption.
             ++ exists cpc'; split_and; [rewrite Hck'; exact I | exact Hco' | exact Hi'].
        * destruct (tr_norm_cons_once st p ppc cpc gphase k c (TCPVote t (TCVPre (trp_cons_vote_pre P k c t))) Hinv Hk Hc) as (cpc' & Hck' & Hco' & Hi').
          -- rewrite Epc; unfold cons_pc_acts, cons_chunk_sub_acts, cons_chunks_from, cons_tile_after_chunks, cons_vote_sub_acts, tr_cons_vote_acts.
             rewrite Hsp; replace (C - S ck) with 0 by lia; cbn; rewrite <- !app_assoc; reflexivity.
          -- cbn; split; [exact Ht | apply (trp_Hcons_vote_pre tp P Hpok k c t Hk Hc Ht)].
          -- rewrite Epc; reflexivity.
          -- intros _ _; discriminate.
          -- rewrite Epc; reflexivity.
          -- rewrite Epc; cbn; rewrite Hsp; lia.
          -- intros; rewrite Epc; cbn; replace (C + t * C) with (S (t * C + ck)) by lia; reflexivity.
          -- intros; rewrite Epc; cbn; replace (C + t * C) with (S (t * C + ck)) by lia; reflexivity.
          -- intros; rewrite Epc; cbn; replace (C + t * C) with (S (t * C + ck)) by lia; reflexivity.
          -- intros; rewrite Epc; cbn; replace (C + t * C) with (S (t * C + ck)) by lia; reflexivity.
          -- intros; rewrite Epc in *; discriminate.
          -- rewrite Epc; reflexivity.
          -- rewrite Epc; reflexivity.
          -- intros; reflexivity.
          -- intros; rewrite Epc; cbn; rewrite !andb_false_r; reflexivity.
          -- intros; rewrite Epc; reflexivity.
          -- intros; rewrite Epc; cbn; lia.
          -- intros; rewrite Epc; cbn; rewrite !andb_false_r; reflexivity.
          -- intros; rewrite Epc; reflexivity.
          -- rewrite Epc; reflexivity.
          -- intros; discriminate.
          -- intros; discriminate.
          -- congruence.
          -- destruct (trp_cons_vote_pre P k c t) eqn:Epre.
             ++ destruct (tr_norm_cons_once st p ppc cpc' gphase k c (TCPVote t TCVStA) Hi' Hk Hc) as (cpc'' & Hck'' & Hco'' & Hi'');
                  [.. | exists cpc''; split_and; [rewrite Hck''; exact I | intros k0 c0 Hne; rewrite Hco'', Hco' by exact Hne; reflexivity | exact Hi'']].
                all: tr_cnorm_side Hck'; try (split; [exact Ht | exact I]); try assumption.
             ++ exists cpc'; split_and; [rewrite Hck'; exact I | exact Hco' | exact Hi'].
    - (* TCPVote t sub *)
      assert (Hnp2 : gphase <> 2) by (intro Hg2; destruct (ti_phase2 _ _ _ _ _ Hinv Hg2) as (_ & _ & Hc2 & _); specialize (Hc2 k c Hk Hc); congruence).
      cbn in Hwfk; destruct Hwfk as [Ht Hsub].
      destruct sub as [[|a rem] | | | | | | | [|a rem]];
        try (exists cpc; split_and; [rewrite Epc; exact I | auto | exact Hinv]).
      + destruct (tr_norm_cons_once st p ppc cpc gphase k c (TCPVote t TCVStA) Hinv Hk Hc) as (cpc' & Hck & Hco & Hi');
          [.. | exists cpc'; split_and; [rewrite Hck; exact I | exact Hco | exact Hi']].
        all: tr_cnorm_side Epc; try (split; [exact Ht | exact I]).
      + destruct (tr_norm_cons_once st p ppc cpc gphase k c (TCPEpi t None (trp_cons_tile_epi P k c t)) Hinv Hk Hc) as (cpc' & Hck & Hco & Hi').
        * rewrite Epc; cbn; reflexivity.
        * cbn; split_and; [exact Ht | exact I | apply (trp_Hcons_epi tp P Hpok k c t Hk Hc Ht)].
        * rewrite Epc; reflexivity.
        * intros _ _; discriminate.
        * rewrite Epc; reflexivity.
        * rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc in *; discriminate.
        * rewrite Epc; reflexivity.
        * rewrite Epc; reflexivity.
        * intros; rewrite Epc in *; discriminate.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros; rewrite Epc; reflexivity.
        * intros p_par isB Hpp; rewrite Epc; cbn; rewrite ?andb_true_r; apply prev_vote_gen_succ; exact Hpp.
        * intros; rewrite Epc; reflexivity.
        * rewrite Epc; reflexivity.
        * intros; discriminate.
        * intros; discriminate.
        * congruence.
        * destruct (tr_inv_norm_cons_epi_list (trp_cons_tile_epi P k c t) st p ppc cpc' gphase k c t Hi' Hk Hc Hck) as (cpc'' & Hh & Hco'' & Hi'').
          exists cpc''; split_and; [exact Hh | intros k0 c0 Hne; rewrite Hco'', Hco by exact Hne; reflexivity | exact Hi''].
    - (* TCPEpi t sub rem_its *)
      assert (Hnp2 : gphase <> 2) by (intro Hg2; destruct (ti_phase2 _ _ _ _ _ Hinv Hg2) as (_ & _ & Hc2 & _); specialize (Hc2 k c Hk Hc); congruence).
      cbn in Hwfk; destruct Hwfk as (Ht & Hsub & Fepi).
      destruct sub as [sb |].
      + destruct sb as [[|a rem] | [|a rem] wr_sc post_sc | wr_sc post_sc | wr_sc post_sc | [|a rem] post_sc | post_sc | post_sc | post_sc | post_sc | post_sc | [|a rem]];
          try (exists cpc; split_and; [rewrite Epc; exact I | auto | exact Hinv]).
        * destruct (tr_norm_cons_once st p ppc cpc gphase k c (TCPEpi t None rem_its) Hinv Hk Hc) as (cpc' & Hck & Hco & Hi');
            [.. | destruct (tr_inv_norm_cons_epi_list rem_its st p ppc cpc' gphase k c t Hi' Hk Hc Hck) as (cpc'' & Hh & Hco'' & Hi'');
                  exists cpc''; split_and; [exact Hh | intros k0 c0 Hne; rewrite Hco'', Hco by exact Hne; reflexivity | exact Hi'']].
          all: intros; rewrite ?Epc in *; cbn in *; try reflexivity; try congruence; try discriminate; try (split_and; [exact Ht | exact I | exact Fepi]).
        * destruct Hsub as (Hst & _ & Hwr & Hpost).
          destruct (tr_norm_cons_once st p ppc cpc gphase k c (TCPEpi t (Some (TEIBulkWait wr_sc post_sc)) rem_its) Hinv Hk Hc) as (cpc' & Hck & Hco & Hi');
            [.. | exists cpc'; split_and; [rewrite Hck; exact I | exact Hco | exact Hi']].
          all: intros; rewrite ?Epc in *; cbn in *; try reflexivity; try congruence; try discriminate; try (split_and; assumption).
        * destruct Hsub as (Hst & _ & Hpost).
          destruct (tr_norm_cons_once st p ppc cpc gphase k c (TCPEpi t (Some (TEIBulkWr post_sc)) rem_its) Hinv Hk Hc) as (cpc' & Hck & Hco & Hi');
            [.. | exists cpc'; split_and; [rewrite Hck; exact I | exact Hco | exact Hi']].
          all: intros; rewrite ?Epc in *; cbn in *; try reflexivity; try congruence; try discriminate; try (split_and; assumption).
        * destruct (tr_norm_cons_once st p ppc cpc gphase k c (TCPEpi t None rem_its) Hinv Hk Hc) as (cpc' & Hck & Hco & Hi');
            [.. | destruct (tr_inv_norm_cons_epi_list rem_its st p ppc cpc' gphase k c t Hi' Hk Hc Hck) as (cpc'' & Hh & Hco'' & Hi'');
                  exists cpc''; split_and; [exact Hh | intros k0 c0 Hne; rewrite Hco'', Hco by exact Hne; reflexivity | exact Hi'']].
          all: intros; rewrite ?Epc in *; cbn in *; try reflexivity; try congruence; try discriminate; try (split_and; [exact Ht | exact I | exact Fepi]).
      + eapply tr_inv_norm_cons_epi_list; eassumption.
    - (* TCPPost [] *)
      eapply tr_inv_norm_cons_post; eassumption.
  Qed.

  (** Normalize ALL roles simultaneously. *)
  Lemma tr_inv_norm_all : forall st p ppc cpc gphase,
    tr_inv_body st p ppc cpc gphase ->
    exists ppc' cpc',
      (forall k, k < NC -> prod_pc_head (ppc' k)) /\
      (forall k c, k < NC -> c < 2 -> cons_pc_head (cpc' k c)) /\
      tr_inv_body st p ppc' cpc' gphase.
  Proof.
    intros st p ppc cpc gphase Hinv.
    assert (Hnorm_cta : forall k0 ppc0 cpc0,
      k0 < NC -> tr_inv_body st p ppc0 cpc0 gphase ->
      exists ppc1 cpc1,
        prod_pc_head (ppc1 k0) /\ cons_pc_head (cpc1 k0 0) /\ cons_pc_head (cpc1 k0 1) /\
        (forall k', k' <> k0 -> ppc1 k' = ppc0 k') /\
        (forall k' c', k' <> k0 -> cpc1 k' c' = cpc0 k' c') /\
        tr_inv_body st p ppc1 cpc1 gphase).
    { intros k0 ppc0 cpc0 Hk0 Hi0.
      destruct (tr_inv_norm_prod st p ppc0 cpc0 gphase k0 Hi0 Hk0) as (ppc1 & Hp1 & Hpo & Hi1).
      destruct (tr_inv_norm_cons st p ppc1 cpc0 gphase k0 0 Hi1 Hk0 ltac:(lia)) as (cpc1 & Hc0 & Hco0 & Hi2).
      destruct (tr_inv_norm_cons st p ppc1 cpc1 gphase k0 1 Hi2 Hk0 ltac:(lia)) as (cpc2 & Hc1 & Hco1 & Hi3).
      exists ppc1, cpc2. split_and; [exact Hp1 | rewrite Hco1 by (right; lia); exact Hc0 | exact Hc1 | exact Hpo | intros k' c' Hne; rewrite Hco1, Hco0 by (left; exact Hne); reflexivity | exact Hi3]. }
    case_eq (tr_clustered tp); intros Hcl.
    - assert (HNC : NC = 2) by (unfold NC, tr_n_ctas; rewrite Hcl; reflexivity).
      destruct (Hnorm_cta 0 ppc cpc ltac:(lia) Hinv) as (ppc1 & cpc1 & Hp0 & Hc00 & Hc01 & _ & _ & Hi1).
      destruct (Hnorm_cta 1 ppc1 cpc1 ltac:(lia) Hi1) as (ppc2 & cpc2 & Hp1 & Hc10 & Hc11 & Hpo1 & Hco1 & Hi2).
      exists ppc2, cpc2. split_and; [| | exact Hi2].
      + intros k Hk; destruct k as [|[|?]]; [rewrite Hpo1 by lia; exact Hp0 | exact Hp1 | lia].
      + intros k c Hk Hc; destruct k as [|[|?]]; [rewrite Hco1 by lia; destruct c as [|[|?]]; [exact Hc00 | exact Hc01 | lia] | destruct c as [|[|?]]; [exact Hc10 | exact Hc11 | lia] | lia].
    - assert (HNC : NC = 1) by (unfold NC, tr_n_ctas; rewrite Hcl; reflexivity).
      destruct (Hnorm_cta 0 ppc cpc ltac:(lia) Hinv) as (ppc1 & cpc1 & Hp0 & Hc00 & Hc01 & _ & _ & Hi1).
      exists ppc1, cpc1. split_and; [| | exact Hi1].
      + intros k Hk; destruct k as [|?]; [exact Hp0 | lia].
      + intros k c Hk Hc; destruct k as [|?]; [destruct c as [|[|?]]; [exact Hc00 | exact Hc01 | lia] | lia].
  Qed.

  (** ** 8. Unified Ready Relation, Basic Step Helpers & Phase 0 Preservation *)

  Lemma tr_ready_cases : forall st p a p',
    tr_ready st p a p' ->
    (exists r rest, p r = a :: rest /\ act_role a = Some r /\ p' = set_prog p r rest) \/
    (exists b ps n, a = ActBarSync b ps n /\ ps <> [] /\
      (forall r, In r ps -> exists rest, p r = ActBarSync b ps n :: rest) /\ p' = pass_barrier p ps) \/
    (exists ps n, a = ActClusterSync ps n /\ ps <> [] /\
      (forall r, In r ps -> exists rest, p r = ActClusterSync ps n :: rest) /\ p' = pass_barrier p ps) \/
    (exists m mb, a = ActMbarTmaComplete m /\ es_mbars st m = Some mb /\
      mb_completed_tmas mb < mb_issued_tmas mb /\ (tr_clustered tp = true -> 0 < mb_pending_tx mb) /\ p' = p).
  Proof.
    intros st p a p' Hr. unfold tr_ready in Hr.
    case_eq (tr_clustered tp); intros Hcl; rewrite Hcl in Hr.
    - inversion Hr; subst.
      + left; eexists _, _; split_and; eauto.
      + right; left; eexists _, _, _; split_and; eauto.
      + right; right; left; eexists _, _; split_and; eauto.
      + right; right; right; eexists _, _; split_and; [reflexivity | eassumption | assumption | intros _; assumption | reflexivity].
    - inversion Hr; subst.
      + left; eexists _, _; split_and; eauto.
      + right; left; eexists _, _, _; split_and; eauto.
      + right; right; left; eexists _, _; split_and; eauto.
      + right; right; right; eexists _, _; split_and; [reflexivity | eassumption | assumption | intros; discriminate | reflexivity].
  Qed.

  Lemma tr_role_decomp : forall r,
    r < NC * tr_n_roles_cta ->
    (exists k, k < NC /\ r = tr_prod k) \/
    (exists k c, k < NC /\ c < 2 /\ r = tr_role k c).
  Proof.
    intros r Hr.
    assert (HNC : NC = 1 \/ NC = 2) by (unfold NC, tr_n_ctas; case (tr_clustered tp); auto).
    unfold tr_n_roles_cta in Hr.
    destruct r as [|[|[|[|[|[|?]]]]]];
      try (right; exists 0, 0; split_and; [lia | lia | reflexivity]);
      try (right; exists 0, 1; split_and; [lia | lia | reflexivity]);
      try (left; exists 0; split; [lia | reflexivity]);
      try (right; exists 1, 0; split_and; [lia | lia | reflexivity]);
      try (right; exists 1, 1; split_and; [lia | lia | reflexivity]);
      try (left; exists 1; split; [lia | reflexivity]);
      lia.
  Qed.

  Lemma epoch_step_outcome_of_some : forall st a st1,
    epoch_step st a = Some st1 ->
    epoch_step_outcome st a <> StepErr /\ (forall st', epoch_step st a = Some st' -> st' = st1).
  Proof.
    intros st a st1 Hs. split.
    - intro Herr. unfold epoch_step in Hs. unfold epoch_step_outcome in Herr.
      destruct (act_wf st a) eqn:Ew; [|discriminate]. cbn [negb] in Herr.
      destruct a; try (rewrite Hs in Herr; discriminate).
      cbn in Hs. destruct (es_mbars st m) as [mb|]; [|discriminate].
      destruct (mbar_visible_to (rs_vc (es_roles st r)) r mb); [|discriminate].
      destruct (Bool.eqb (Nat.odd (mb_phase mb)) parity); [discriminate|].
      destruct (mb_phase mb) as [|prev]; [discriminate|].
      destruct (mb_completed_vcs mb prev); discriminate.
    - intros st' Hs'; congruence.
  Qed.

  Lemma mbar_visible_to_mono : forall vc1 vc2 r mb,
    (forall q, vc1 q <= vc2 q) ->
    mbar_visible_to vc1 r mb = true ->
    mbar_visible_to vc2 r mb = true.
  Proof.
    intros vc1 vc2 r mb Hle Hv. unfold mbar_visible_to in *.
    destruct (Nat.eqb r (mb_init_role mb)); [reflexivity|].
    apply andb_prop in Hv as [Hf Ha]. rewrite Hf; cbn [andb].
    apply vc_happens_after_iff in Ha; apply vc_happens_after_iff; specialize (Hle (mb_init_role mb)); lia.
  Qed.

  Lemma raw_slot_vc_dom_mono : forall vc1 vc2 sl r env_r0,
    (forall q, vc1 q <= vc2 q) ->
    raw_slot_vc_dom vc1 sl r env_r0 ->
    raw_slot_vc_dom vc2 sl r env_r0.
  Proof.
    intros vc1 vc2 sl r env_r0 Hle [Hw Hr]. split.
    - intros e He; specialize (Hw e He); specialize (Hle env_r0); lia.
    - intros e He; specialize (Hr e He); specialize (Hle r); lia.
  Qed.

  Lemma tr_mbar_dec : forall m,
    (exists k r, k < NC /\ r < SR /\ m = tr_mfull tp k r) \/
    (exists k r, k < NC /\ r < SR /\ m = tr_mempty tp k r) \/
    (forall k r, k < NC -> r < SR -> m <> tr_mfull tp k r /\ m <> tr_mempty tp k r).
  Proof.
    intros m.
    pose proof (tr_HSR tp Hwf).
    destruct (Nat.lt_ge_cases m (NC * M_)) as [Hlt | Hge].
    - set (k := m / M_). set (lm := m mod M_).
      assert (HMpos : 0 < M_) by (unfold M_, tr_n_mbars_cta, SR; lia).
      assert (Hk : k < NC).
      { unfold k. apply Nat.Div0.div_lt_upper_bound. rewrite Nat.mul_comm; exact Hlt. }
      assert (Hlm : lm < M_) by (unfold lm; apply Nat.mod_upper_bound; lia).
      assert (Hm : m = k * M_ + lm).
      { pose proof (Nat.div_mod m M_ ltac:(lia)) as Hdm. unfold k, lm; lia. }
      destruct (Nat.lt_ge_cases lm SR) as [Hr | Hr].
      + left; exists k, lm; split_and; [exact Hk | exact Hr | change (tr_mfull tp k lm) with (k * M_ + lm); exact Hm].
      + right; left; exists k, (lm - SR); split_and; [exact Hk | unfold M_, tr_n_mbars_cta, SR in *; lia | change (tr_mempty tp k (lm - SR)) with (k * M_ + SR + (lm - SR)); lia].
    - right; right; intros k r Hk Hr; split;
        assert (HkM : k * M_ + M_ <= NC * M_) by (replace (k * M_ + M_) with (S k * M_) by lia; apply Nat.mul_le_mono_r; lia);
        [change (tr_mfull tp k r) with (k * M_ + r) | change (tr_mempty tp k r) with (k * M_ + SR + r)];
        assert (HM2 : M_ = 2 * SR) by reflexivity; lia.
  Qed.

  Lemma tr_tma_quiet_from_zero : forall st,
    (forall k r, k < NC -> r < SR ->
      (forall mb, es_mbars st (tr_mfull tp k r) = Some mb -> mb_completed_tmas mb = mb_issued_tmas mb) /\
      (forall mb, es_mbars st (tr_mempty tp k r) = Some mb -> mb_completed_tmas mb = mb_issued_tmas mb)) ->
    (forall m, (forall k r, k < NC -> r < SR -> m <> tr_mfull tp k r /\ m <> tr_mempty tp k r) ->
      es_mbars st m = None) ->
    tma_quiet st = true.
  Proof.
    intros st Hmb Hnone. unfold tma_quiet. apply forallb_forall. intros m _.
    destruct (tr_mbar_dec m) as [(k & r & Hk & Hr & ->) | [(k & r & Hk & Hr & ->) | Hoth]].
    - destruct (es_mbars st (tr_mfull tp k r)) as [mb|] eqn:Em; [|reflexivity].
      apply Nat.eqb_eq, (proj1 (Hmb k r Hk Hr) mb Em).
    - destruct (es_mbars st (tr_mempty tp k r)) as [mb|] eqn:Em; [|reflexivity].
      apply Nat.eqb_eq, (proj2 (Hmb k r Hk Hr) mb Em).
    - rewrite (Hnone m Hoth). reflexivity.
  Qed.

  Lemma tr_bar0_wf : forall st k,
    es_n_roles st = NC * tr_n_roles_cta ->
    es_n_slots st = NC * S_ ->
    es_role_threads st = tr_threads ->
    k < NC ->
    act_wf st (tr_bar0 k) = true.
  Proof.
    intros st k Hnr Hns Hth Hk.
    unfold act_wf; rewrite (tr_layout_okb _ _ Hnr Hth); cbn [andb].
    unfold tr_bar0, tr_bar0_id, tr_bar, tr_cta_roles, tr_cta_threads, tr_role, tr_prod.
    unfold act_shape_ok, role_ok, nodupb, nat_in_list, role_threads_sum.
    rewrite Hnr, Hth.
    assert (HNC : NC = 1 \/ NC = 2) by (unfold NC, tr_n_ctas; case (tr_clustered tp); auto).
    destruct k as [|[|?]]; [| |lia]; unfold tr_threads, tr_n_roles_cta, tr_n_bars_cta;
      cbn; destruct HNC as [H1|H2]; rewrite ?H1, ?H2; try lia; reflexivity.
  Qed.

  Lemma tr_bar1_wf : forall st k,
    es_n_roles st = NC * tr_n_roles_cta ->
    es_n_slots st = NC * S_ ->
    es_role_threads st = tr_threads ->
    k < NC ->
    act_wf st (tr_bar1 k) = true.
  Proof.
    intros st k Hnr Hns Hth Hk.
    unfold act_wf; rewrite (tr_layout_okb _ _ Hnr Hth); cbn [andb].
    unfold tr_bar1, tr_bar1_id, tr_bar, tr_cons_roles, tr_role.
    unfold act_shape_ok, role_ok, nodupb, nat_in_list, role_threads_sum.
    rewrite Hnr, Hth.
    assert (HNC : NC = 1 \/ NC = 2) by (unfold NC, tr_n_ctas; case (tr_clustered tp); auto).
    destruct k as [|[|?]]; [| |lia]; unfold tr_threads, tr_n_roles_cta, tr_n_bars_cta;
      cbn; destruct HNC as [H1|H2]; rewrite ?H1, ?H2; try lia; reflexivity.
  Qed.

  Lemma tr_cons_bar_wf : forall st k c,
    es_n_roles st = NC * tr_n_roles_cta ->
    es_n_slots st = NC * S_ ->
    es_role_threads st = tr_threads ->
    k < NC -> c < 2 ->
    act_wf st (ActBarSync (tr_cons_bar k c) [tr_role k c] 128) = true.
  Proof.
    intros st k c Hnr Hns Hth Hk Hc.
    unfold act_wf; rewrite (tr_layout_okb _ _ Hnr Hth); cbn [andb].
    unfold tr_cons_bar, tr_bar, tr_role.
    unfold act_shape_ok, role_ok, nodupb, nat_in_list, role_threads_sum.
    rewrite Hnr, Hth.
    assert (HNC : NC = 1 \/ NC = 2) by (unfold NC, tr_n_ctas; case (tr_clustered tp); auto).
    destruct k as [|[|?]]; [| |lia]; destruct c as [|[|?]]; [| |lia| | |lia];
      unfold tr_threads, tr_n_roles_cta, tr_n_bars_cta;
      cbn; destruct HNC as [H1|H2]; rewrite ?H1, ?H2; try lia; reflexivity.
  Qed.

  Lemma tr_csync_wf : forall st,
    tr_clustered tp = true ->
    es_n_roles st = NC * tr_n_roles_cta ->
    es_n_slots st = NC * S_ ->
    es_role_threads st = tr_threads ->
    act_wf st (csync L) = true.
  Proof.
    intros st Hcl Hnr Hns Hth.
    unfold act_wf; rewrite (tr_layout_okb _ _ Hnr Hth); cbn [andb].
    unfold csync, PtxClusterWf.all_roles, cl_T, L, tr_layout.
    unfold act_shape_ok, role_ok, nodupb, nat_in_list, role_threads_sum.
    rewrite Hnr, Hth.
    unfold NC, tr_n_ctas; rewrite Hcl; unfold tr_threads, tr_n_roles_cta; cbn; reflexivity.
  Qed.

  Lemma tr_phase0_no_tma : forall st p ppc cpc,
    tr_inv_body st p ppc cpc 0 ->
    forall m mb, es_mbars st m = Some mb -> mb_issued_tmas mb = 0.
  Proof.
    intros st p ppc cpc Hinv m mb Em.
    destruct (ti_phase0 _ _ _ _ _ Hinv eq_refl) as (_ & _ & _ & _ & _ & Hmb & Hnone & _ & _).
    destruct (tr_mbar_dec m) as [(k & r & Hk & Hr & ->) | [(k & r & Hk & Hr & ->) | Hoth]].
    - destruct (Hmb k r Hk Hr) as [Hf _].
      destruct (tpp_init_done (ppc k) r false); [destruct Hf as (vc & Ef & _); rewrite Ef in Em; injection Em as <-; reflexivity | rewrite Hf in Em; discriminate].
    - destruct (Hmb k r Hk Hr) as [_ He].
      destruct (tpp_init_done (ppc k) r true); [destruct He as (vc & Ee & _); rewrite Ee in Em; injection Em as <-; reflexivity | rewrite He in Em; discriminate].
    - rewrite (Hnone m Hoth) in Em; discriminate.
  Qed.

  Lemma tpp_pre_zeros : forall rem r,
    tpp_started (TPPPre rem) r = 0 /\ tpp_exp (TPPPre rem) r = 0 /\
    tpp_leg_rawA (TPPPre rem) r = 0 /\ tpp_leg_ownB (TPPPre rem) r = 0 /\
    tpp_leg_peerB (TPPPre rem) r = 0.
  Proof.
    intros rem r; pose proof (tr_HSR tp Hwf);
      unfold tpp_started, tpp_exp, tpp_leg_rawA, tpp_leg_ownB, tpp_leg_peerB;
      cbn; rewrite !andb_false_r, !rev_of_0 by (unfold SR; lia); split_and; lia.
  Qed.

  Lemma tr_phase0_bar0_to_phase1_one_cta : forall st p ppc cpc,
    tr_clustered tp = false ->
    tr_inv_body st p ppc cpc 0 ->
    ppc 0 = TPPBar0 -> cpc 0 0 = TCPBar0 -> cpc 0 1 = TCPBar0 ->
    let st' := bar_sync_apply (bar_bind st (tr_bar0_id 0) (tr_cta_roles 0) tr_cta_threads) (tr_cta_roles 0) in
    tr_inv st' (pass_barrier p (tr_cta_roles 0)).
  Proof.
    intros st p ppc cpc Hcl Hinv Hp0 Hc0 Hc1 st'.
    assert (HNC : NC = 1) by (unfold NC, tr_n_ctas; rewrite Hcl; reflexivity).
    destruct (ti_phase0 _ _ _ _ _ Hinv eq_refl) as (_ & _ & Hsl0 & Hunf0 & Hq0 & Hmb0 & Hnone0 & _ & Hbar0).
    set (stB := bar_bind st (tr_bar0_id 0) (tr_cta_roles 0) tr_cta_threads).
    assert (HstB_meta :
      es_n_roles stB = es_n_roles st /\ es_n_slots stB = es_n_slots st /\
      es_role_threads stB = es_role_threads st /\ es_roles stB = es_roles st /\
      es_slots stB = es_slots st /\ es_mbars stB = es_mbars st /\
      es_mbar_ids stB = es_mbar_ids st /\ es_unfenced stB = es_unfenced st).
    { unfold stB, bar_bind; destruct (es_bars st (tr_bar0_id 0)); cbn; repeat split. }
    destruct HstB_meta as (Bn & Bs & Bth & Bro & Bsl & Bmb & Bmbi & Bunf).
    assert (Hst'_meta : forall r,
      rs_wgmma_queue (es_roles st' r) = rs_wgmma_queue (es_roles st r) /\
      rs_wgmma_pending_smem (es_roles st' r) = rs_wgmma_pending_smem (es_roles st r) /\
      rs_wgmma_pending_regs (es_roles st' r) = rs_wgmma_pending_regs (es_roles st r) /\
      rs_bulk_queue (es_roles st' r) = rs_bulk_queue (es_roles st r) /\
      rs_bulk_pending (es_roles st' r) = rs_bulk_pending (es_roles st r) /\
      es_slots st' = es_slots st /\ es_mbars st' = es_mbars st /\
      es_unfenced st' = es_unfenced st /\ es_n_roles st' = es_n_roles st /\
      es_n_slots st' = es_n_slots st /\ es_role_threads st' = es_role_threads st /\
      es_bars st' = es_bars stB).
    { intros r. destruct (bar_sync_keeps_queues stB (tr_cta_roles 0) r) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
      destruct (bar_sync_keeps_bulk_syncs stB (tr_cta_roles 0) r) as (B1 & B2 & _).
      fold st' in A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, B1, B2.
      rewrite Bro, Bsl, Bmb, Bunf, Bn, Bs, Bth in *; repeat split; assumption. }
    destruct (Hst'_meta 0) as (_ & _ & _ & _ & _ & Esl' & Emb' & Eunf' & Enr' & Ens' & Eth' & Ebar').
    exists (fun k => TPPPre (trp_prod_pre P k)), (fun k c => TCPPre (trp_cons_pre P k c)), 1.
    constructor.
    - rewrite Enr', (ti_n_roles _ _ _ _ _ Hinv); reflexivity.
    - rewrite Ens', (ti_n_slots _ _ _ _ _ Hinv); reflexivity.
    - rewrite Eth', (ti_threads _ _ _ _ _ Hinv); reflexivity.
    - intros k Hk; replace k with 0 by lia. unfold pass_barrier.
      rewrite (ti_progs_prod _ _ _ _ _ Hinv 0 ltac:(lia)), Hp0.
      unfold tr_cta_roles, tr_prod, tr_role, nat_in_list; cbn [nat_in_list Nat.eqb orb prod_pc_acts tl app].
      rewrite Hcl; cbn [app]. unfold tr_prod_body, prod_chunks_from, prod_tail_from, N, SR; rewrite !Nat.sub_0_r, <- !app_assoc; reflexivity.
    - intros k c Hk Hc; replace k with 0 by lia. unfold pass_barrier.
      rewrite (ti_progs_cons _ _ _ _ _ Hinv 0 c ltac:(lia) Hc).
      destruct c as [|[|?]]; [rewrite Hc0 | rewrite Hc1 | lia];
        unfold tr_cta_roles, tr_prod, tr_role, nat_in_list; cbn [nat_in_list Nat.eqb orb cons_pc_acts tl app];
        rewrite Hcl; cbn [app]; unfold tr_cons_body, cons_tiles_from, T; rewrite !Nat.sub_0_r, <- !app_assoc; reflexivity.
    - intros r Hr; unfold pass_barrier.
      rewrite (ti_progs_oob _ _ _ _ _ Hinv r Hr).
      destruct (nat_in_list r (tr_cta_roles 0)); reflexivity.
    - intros k Hk; cbn; apply (trp_Hprod_pre tp P Hpok k Hk).
    - intros k c Hk Hc; cbn; apply (trp_Hcons_pre tp P Hpok k c Hk Hc).
    - rewrite Hcl; lia.
    - intros; discriminate.
    - intros _. split_and.
      + intros k Hk; cbn; split; [reflexivity | rewrite Hcl; discriminate].
      + intros k c Hk Hc; cbn; split; [reflexivity | rewrite Hcl; discriminate].
      + intros k Hk; reflexivity.
      + intros m Hm. rewrite Emb'. exact (Hnone0 m Hm).
      + (* Empty mbarriers *)
        intros k r Hk Hr; assert (k = 0) by lia; subst k.
        destruct (Hmb0 0 r Hk Hr) as [_ He]. rewrite Hp0 in He; cbn in He.
        destruct He as (vc & Ee & Hvc & _).
        rewrite Emb'.
        eexists; split; [exact Ee | cbv zeta; split_and; [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | | | | | | | | | | ]].
        * intros q Hq. unfold mbar_visible_to; cbn [mb_init_role mb_fenced_init mb_init_vc andb].
          destruct (Nat.eqb_spec q 2); [reflexivity|].
          apply vc_happens_after_iff.
          eapply Nat.le_trans; [exact Hvc|].
          assert (Hinq : In q (tr_cta_roles 0)) by (unfold tr_cta_roles, tr_prod, tr_role, tr_n_roles_cta in *; destruct q as [|[|[|?]]]; cbn; auto; lia).
          assert (Hinp : In (tr_prod 0) (tr_cta_roles 0)) by (unfold tr_cta_roles, tr_prod, tr_role; cbn; auto).
          pose proof (bar_sync_vc_ge stB (tr_cta_roles 0) q (tr_prod 0) Hinq Hinp) as Hbg.
          fold st' in Hbg; rewrite Bro in Hbg; exact Hbg.
        * intros c Hc; cbn; split_and; [lia | lia | rewrite Hcl; discriminate].
        * cbn; rewrite Hcl; reflexivity.
        * cbn; unfold tr_empty_arrivals; rewrite Hcl; lia.
        * rewrite (proj1 (tpp_pre_zeros _ _)); cbn; lia.
        * intros p' Hp'; cbn in Hp'; lia.
        * exact I.
        * intros c Hc Har; cbn in Har; lia.
        * rewrite Hcl; discriminate.
        * intros p' cvc Hp'; cbn in Hp'; lia.
      + (* Full mbarriers *)
        intros k r Hk Hr; assert (k = 0) by lia; subst k.
        destruct (Hmb0 0 r Hk Hr) as [Hf _]. rewrite Hp0 in Hf; cbn in Hf.
        destruct Hf as (vc & Ef & Hvc & _).
        destruct (tpp_pre_zeros (trp_prod_pre P 0) r) as (Zst & Zex & Zra & Zob & Zpb).
        rewrite Emb'.
        eexists; split; [exact Ef | cbv zeta; split_and; [reflexivity | reflexivity | | | | | | | | | | | | | | | | ]].
        * intros q Hq. unfold mbar_visible_to; cbn [mb_init_role mb_fenced_init mb_init_vc andb].
          destruct (Nat.eqb_spec q 2); [reflexivity|].
          apply vc_happens_after_iff.
          eapply Nat.le_trans; [exact Hvc|].
          assert (Hinq : In q (tr_cta_roles 0)) by (unfold tr_cta_roles, tr_prod, tr_role, tr_n_roles_cta in *; destruct q as [|[|[|?]]]; cbn; auto; lia).
          assert (Hinp : In (tr_prod 0) (tr_cta_roles 0)) by (unfold tr_cta_roles, tr_prod, tr_role; cbn; auto).
          pose proof (bar_sync_vc_ge stB (tr_cta_roles 0) q (tr_prod 0) Hinq Hinp) as Hbg.
          fold st' in Hbg; rewrite Bro in Hbg; exact Hbg.
        * rewrite Zex; cbn; lia.
        * rewrite Zex; cbn; lia.
        * rewrite Zex; cbn; reflexivity.
        * rewrite Zra; cbn; lia.
        * rewrite Zra; cbn; lia.
        * rewrite Zob; cbn; lia.
        * rewrite Zob; cbn; lia.
        * rewrite Hcl; discriminate.
        * rewrite Zra, Zob, Hcl; cbn; reflexivity.
        * cbn; constructor.
        * cbn; lia.
        * intros _; cbn; split; reflexivity.
        * rewrite Zex; cbn; lia.
        * intros c Hc; cbn; lia.
        * intros p' Hp'; cbn in Hp'; lia.
      + (* Unfenced *)
        intros q s0 Hin. rewrite Eunf', Hunf0 in Hin; destruct Hin.
      + (* Raw slots *)
        intros k r x Hk Hr Hx; assert (k = 0) by lia; subst k.
        rewrite Esl'; split.
        * unfold slot_store_fenced; rewrite Esl', Hsl0; reflexivity.
        * intros mb Em. rewrite Emb' in Em.
          destruct (Hmb0 0 r Hk Hr) as [Hf _]; rewrite Hp0 in Hf; cbn in Hf.
          destruct Hf as (vc & Ef & _); cbn in Em; rewrite Ef in Em; injection Em as <-; cbn.
          destruct (tpp_pre_zeros (trp_prod_pre P 0) r) as (_ & _ & Zra & Zob & _).
          assert (Hlc : raw_leg_of (fun k0 => TPPPre (trp_prod_pre P k0)) 0 r x = 0)
            by (unfold raw_leg_of; rewrite Hcl; destruct (x =? _); [exact Zra | exact Zob]).
          rewrite Hlc; split; [lia | split; [intros _; exact (Hsl0 _) | intros; discriminate]].
      + (* Operand slots *)
        intros k c s isB Hk Hc Hs.
        cbv zeta; rewrite Esl', Hsl0; cbn [sl_owner sl_writer sl_readers sl_proxy owner_eq_wgmma c_g_written op_just_written].
        split_and.
        * intros q Hq. destruct (Hst'_meta q) as (Q1 & Q2 & _).
          destruct (Hq0 q Hq) as (Z1 & Z2 & _). unfold wgq_of; rewrite Q1, Q2, Z1, Z2; reflexivity.
        * intros; discriminate.
        * lia.
        * discriminate.
        * intros _; split; [discriminate | intros; discriminate].
        * intros rr re [].
      + (* Vote slots *)
        intros k c p_par isB Hk Hc Hpp; cbv zeta; cbn [vote_gen].
        rewrite Esl', Hsl0; reflexivity.
      + (* Producer queues *)
        intros k Hk; cbv zeta; destruct (Hst'_meta (tr_prod k)) as (Q1 & Q2 & Q3 & Q4 & Q5 & _).
        destruct (Hq0 (tr_prod k) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)) as (Z1 & Z2 & Z3 & Z4 & Z5).
        rewrite Q1, Q2, Q3, Q4, Q5, Z1, Z2, Z3, Z4, Z5; repeat split.
      + (* Consumer queues & bulk *)
        intros k c Hk Hc; cbv zeta; destruct (Hst'_meta (tr_role k c)) as (Q1 & Q2 & Q3 & Q4 & Q5 & Hsl' & _).
        destruct (Hq0 (tr_role k c) ltac:(unfold tr_role, tr_n_roles_cta; lia)) as (Z1 & Z2 & Z3 & Z4 & Z5).
        rewrite Q1, Q2, Q3, Q4, Q5, Z1, Z2, Z3, Z4, Z5, Hsl', Hsl0; cbn [cons_wgmma_queued cons_wgmma_pending c_fenced cons_bulk_stage sl_writer sl_readers sl_owner sl_proxy].
        split_and; [constructor | reflexivity | reflexivity | intros; discriminate | intros; discriminate | intros; discriminate | intros; discriminate | intros ? ? [] | reflexivity | left; split_and; [reflexivity | reflexivity | discriminate]].
      + (* Barriers *)
        intros b. rewrite Ebar'.
        unfold stB; rewrite bar_bind_bars.
        destruct (Nat.eqb_spec b (tr_bar0_id 0)) as [->|Hne].
        * destruct (Hbar0 (tr_bar0_id 0)) as [Hn | (k' & Hk' & _ & Hs')].
          -- rewrite Hn; right; left; exists 0; split_and; [lia | reflexivity | reflexivity].
          -- rewrite Hs'; replace k' with 0 by lia; right; left; exists 0; split_and; [lia | reflexivity | reflexivity].
        * destruct (Hbar0 b) as [Hn | (k' & Hk' & Eb & Hs')]; [left; exact Hn | right; left; exists k'; split_and; assumption].
    - intros; discriminate.
  Qed.

  Lemma tr_phase0_csync_to_phase1_cluster : forall st p ppc cpc,
    tr_clustered tp = true ->
    tr_inv_body st p ppc cpc 0 ->
    (forall k, k < 2 -> ppc k = TPPCSync0) ->
    (forall k c, k < 2 -> c < 2 -> cpc k c = TCPCSync0) ->
    let st' := bar_sync_apply st (PtxClusterWf.all_roles L) in
    tr_inv st' (pass_barrier p (PtxClusterWf.all_roles L)).
  Proof.
    intros st p ppc cpc Hcl Hinv Hpc Hcc st'.
    assert (HNC : NC = 2) by (unfold NC, tr_n_ctas; rewrite Hcl; reflexivity).
    destruct (ti_phase0 _ _ _ _ _ Hinv eq_refl) as (_ & _ & Hsl0 & Hunf0 & Hq0 & Hmb0 & Hnone0 & _ & Hbar0).
    assert (Hst'_meta : forall r,
      rs_wgmma_queue (es_roles st' r) = rs_wgmma_queue (es_roles st r) /\
      rs_wgmma_pending_smem (es_roles st' r) = rs_wgmma_pending_smem (es_roles st r) /\
      rs_wgmma_pending_regs (es_roles st' r) = rs_wgmma_pending_regs (es_roles st r) /\
      rs_bulk_queue (es_roles st' r) = rs_bulk_queue (es_roles st r) /\
      rs_bulk_pending (es_roles st' r) = rs_bulk_pending (es_roles st r) /\
      es_slots st' = es_slots st /\ es_mbars st' = es_mbars st /\
      es_unfenced st' = es_unfenced st /\ es_n_roles st' = es_n_roles st /\
      es_n_slots st' = es_n_slots st /\ es_role_threads st' = es_role_threads st /\
      es_bars st' = es_bars st).
    { intros r. destruct (bar_sync_keeps_queues st (PtxClusterWf.all_roles L) r) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
      destruct (bar_sync_keeps_bulk_syncs st (PtxClusterWf.all_roles L) r) as (B1 & B2 & _).
      fold st' in A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, B1, B2.
      repeat split; assumption. }
    destruct (Hst'_meta 0) as (_ & _ & _ & _ & _ & Esl' & Emb' & Eunf' & Enr' & Ens' & Eth' & Ebar').
    assert (Hin_cl : forall q, q < 6 -> In q (PtxClusterWf.all_roles L)).
    { intros q Hq; unfold PtxClusterWf.all_roles, L, tr_layout; cbn; lia. }
    exists (fun k => TPPPre (trp_prod_pre P k)), (fun k c => TCPPre (trp_cons_pre P k c)), 1.
    constructor.
    - rewrite Enr', (ti_n_roles _ _ _ _ _ Hinv); reflexivity.
    - rewrite Ens', (ti_n_slots _ _ _ _ _ Hinv); reflexivity.
    - rewrite Eth', (ti_threads _ _ _ _ _ Hinv); reflexivity.
    - intros k Hk; unfold pass_barrier.
      rewrite (ti_progs_prod _ _ _ _ _ Hinv k Hk), (Hpc k ltac:(lia)).
      rewrite (proj2 (nat_in_list_true_iff _ _) (Hin_cl (tr_prod k) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia))).
      cbn [prod_pc_acts tl]. unfold tr_prod_body, prod_chunks_from, prod_tail_from, N, SR; rewrite !Nat.sub_0_r, <- !app_assoc; reflexivity.
    - intros k c Hk Hc; unfold pass_barrier.
      rewrite (ti_progs_cons _ _ _ _ _ Hinv k c Hk Hc), (Hcc k c ltac:(lia) Hc).
      rewrite (proj2 (nat_in_list_true_iff _ _) (Hin_cl (tr_role k c) ltac:(unfold tr_role, tr_n_roles_cta; lia))).
      cbn [cons_pc_acts tl]. unfold tr_cons_body, cons_tiles_from, T; rewrite !Nat.sub_0_r, <- !app_assoc; reflexivity.
    - intros r Hr; unfold pass_barrier.
      rewrite (ti_progs_oob _ _ _ _ _ Hinv r Hr).
      destruct (nat_in_list r (PtxClusterWf.all_roles L)); reflexivity.
    - intros k Hk; cbn; apply (trp_Hprod_pre tp P Hpok k Hk).
    - intros k c Hk Hc; cbn; apply (trp_Hcons_pre tp P Hpok k c Hk Hc).
    - rewrite Hcl; lia.
    - intros; discriminate.
    - intros _. split_and.
      + intros k Hk; cbn; split; [reflexivity | intros _; discriminate].
      + intros k c Hk Hc; cbn; split; [reflexivity | intros _; discriminate].
      + intros k Hk; reflexivity.
      + intros m Hm. rewrite Emb'. exact (Hnone0 m Hm).
      + (* Empty mbarriers *)
        intros k r Hk Hr.
        destruct (Hmb0 k r Hk Hr) as [_ He]. rewrite (Hpc k ltac:(lia)) in He; cbn in He.
        destruct He as (vc & Ee & Hvc & _).
        rewrite Emb'.
        eexists; split; [exact Ee | cbv zeta; split_and; [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | | | | | | | | | | ]].
        * intros q Hq. unfold mbar_visible_to; cbn [mb_init_role mb_fenced_init mb_init_vc andb].
          destruct (Nat.eqb_spec q (tr_prod k)); [reflexivity|].
          apply vc_happens_after_iff.
          eapply Nat.le_trans; [exact Hvc|].
          apply bar_sync_vc_ge; [apply Hin_cl; unfold tr_n_roles_cta in Hq; lia | apply Hin_cl; unfold tr_prod, tr_role, tr_n_roles_cta; lia].
        * intros c Hc; cbn; split_and; [lia | lia | intros _; split; lia].
        * cbn; rewrite Hcl; reflexivity.
        * cbn; unfold tr_empty_arrivals; rewrite Hcl; lia.
        * rewrite (proj1 (tpp_pre_zeros _ _)); cbn; lia.
        * intros p' Hp'; cbn in Hp'; lia.
        * exact I.
        * intros c Hc Har; cbn in Har; lia.
        * intros _ c Hc Har; cbn in Har; lia.
        * intros p' cvc Hp'; cbn in Hp'; lia.
      + (* Full mbarriers *)
        intros k r Hk Hr.
        destruct (Hmb0 k r Hk Hr) as [Hf _]. rewrite (Hpc k ltac:(lia)) in Hf; cbn in Hf.
        destruct Hf as (vc & Ef & Hvc & _).
        destruct (tpp_pre_zeros (trp_prod_pre P k) r) as (Zst & Zex & Zra & Zob & _).
        destruct (tpp_pre_zeros (trp_prod_pre P (1 - k)) r) as (_ & _ & _ & _ & Zpb).
        rewrite Emb'.
        eexists; split; [exact Ef | cbv zeta; split_and; [reflexivity | reflexivity | | | | | | | | | | | | | | | | ]].
        * intros q Hq. unfold mbar_visible_to; cbn [mb_init_role mb_fenced_init mb_init_vc andb].
          destruct (Nat.eqb_spec q (tr_prod k)); [reflexivity|].
          apply vc_happens_after_iff.
          eapply Nat.le_trans; [exact Hvc|].
          apply bar_sync_vc_ge; [apply Hin_cl; unfold tr_n_roles_cta in Hq; lia | apply Hin_cl; unfold tr_prod, tr_role, tr_n_roles_cta; lia].
        * rewrite Zex; cbn; lia.
        * rewrite Zex; cbn; lia.
        * rewrite Zex; cbn; reflexivity.
        * rewrite Zra; cbn; lia.
        * rewrite Zra; cbn; lia.
        * rewrite Zob; cbn; lia.
        * rewrite Zob; cbn; lia.
        * intros _; rewrite Zpb; cbn; split; lia.
        * rewrite Zra, Zob, Zpb, Hcl; cbn; reflexivity.
        * cbn; constructor.
        * cbn; lia.
        * intros _; cbn; split; reflexivity.
        * rewrite Zex; cbn; lia.
        * intros c Hc; cbn; lia.
        * intros p' Hp'; cbn in Hp'; lia.
      + (* Unfenced *)
        intros q s0 Hin. rewrite Eunf', Hunf0 in Hin; destruct Hin.
      + (* Raw slots *)
        intros k r x Hk Hr Hx.
        rewrite Esl'; split.
        * unfold slot_store_fenced; rewrite Esl', Hsl0; reflexivity.
        * intros mb Em. rewrite Emb' in Em.
          destruct (Hmb0 k r Hk Hr) as [Hf _]; rewrite (Hpc k ltac:(lia)) in Hf; cbn in Hf.
          destruct Hf as (vc & Ef & _); cbn in Em; rewrite Ef in Em; injection Em as <-; cbn.
          destruct (tpp_pre_zeros (trp_prod_pre P k) r) as (_ & _ & Zra & Zob & _).
          destruct (tpp_pre_zeros (trp_prod_pre P (1 - k)) r) as (_ & _ & _ & _ & Zpb).
          assert (Hlc : raw_leg_of (fun k0 => TPPPre (trp_prod_pre P k0)) k r x = 0)
            by (unfold raw_leg_of; rewrite Hcl; destruct (x =? _); [exact Zra | destruct (x =? _); [exact Zob | exact Zpb]]).
          rewrite Hlc; split; [lia | split; [intros _; exact (Hsl0 _) | intros; discriminate]].
      + (* Operand slots *)
        intros k c s isB Hk Hc Hs.
        cbv zeta; rewrite Esl', Hsl0; cbn [sl_owner sl_writer sl_readers sl_proxy owner_eq_wgmma c_g_written op_just_written].
        split_and.
        * intros q Hq. destruct (Hst'_meta q) as (Q1 & Q2 & _).
          destruct (Hq0 q Hq) as (Z1 & Z2 & _). unfold wgq_of; rewrite Q1, Q2, Z1, Z2; reflexivity.
        * intros; discriminate.
        * lia.
        * discriminate.
        * intros _; split; [discriminate | intros; discriminate].
        * intros rr re [].
      + (* Vote slots *)
        intros k c p_par isB Hk Hc Hpp; cbv zeta; cbn [vote_gen].
        rewrite Esl', Hsl0; reflexivity.
      + (* Producer queues *)
        intros k Hk; cbv zeta; destruct (Hst'_meta (tr_prod k)) as (Q1 & Q2 & Q3 & Q4 & Q5 & _).
        destruct (Hq0 (tr_prod k) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)) as (Z1 & Z2 & Z3 & Z4 & Z5).
        rewrite Q1, Q2, Q3, Q4, Q5, Z1, Z2, Z3, Z4, Z5; repeat split.
      + (* Consumer queues & bulk *)
        intros k c Hk Hc; cbv zeta; destruct (Hst'_meta (tr_role k c)) as (Q1 & Q2 & Q3 & Q4 & Q5 & Hsl' & _).
        destruct (Hq0 (tr_role k c) ltac:(unfold tr_role, tr_n_roles_cta; lia)) as (Z1 & Z2 & Z3 & Z4 & Z5).
        rewrite Q1, Q2, Q3, Q4, Q5, Z1, Z2, Z3, Z4, Z5, Hsl', Hsl0; cbn [cons_wgmma_queued cons_wgmma_pending c_fenced cons_bulk_stage sl_writer sl_readers sl_owner sl_proxy].
        split_and; [constructor | reflexivity | reflexivity | intros; discriminate | intros; discriminate | intros; discriminate | intros; discriminate | intros ? ? [] | reflexivity | left; split_and; [reflexivity | reflexivity | discriminate]].
      + (* Barriers *)
        intros b. rewrite Ebar'.
        destruct (Hbar0 b) as [Hn | (k' & Hk' & Eb & Hs')]; [left; exact Hn | right; left; exists k'; split_and; assumption].
    - intros; discriminate.
  Qed.

  Lemma tr_inv_step_phase0 : forall st p ppc cpc a p',
    tr_inv_body st p ppc cpc 0 ->
    (forall k, k < NC -> prod_pc_head (ppc k)) ->
    (forall k c, k < NC -> c < 2 -> cons_pc_head (cpc k c)) ->
    tr_ready st p a p' ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> tr_inv st' p').
  Proof.
    intros st p ppc cpc a p' Hinv Hph Hch Hrd.
    destruct (ti_phase0 _ _ _ _ _ Hinv eq_refl) as (Hpi & Hci & Hsl0 & Hunf0 & Hq0 & Hmb0 & Hnone0 & Hpast0 & Hbar0).
    destruct (tr_ready_cases _ _ _ _ Hrd) as
      [(r & rest & Epr & Har & ->) |
      [(b & ps & n & -> & Hpsne & Hps & ->) |
      [(ps & n & -> & Hpsne & Hps & ->) |
       (m & mb & -> & Em & Hlt & _ & _)]]].
    - (* Role action *)
      assert (Hr_lt : r < NC * tr_n_roles_cta).
      { destruct (Nat.lt_ge_cases r (NC * tr_n_roles_cta)); [assumption | rewrite (ti_progs_oob _ _ _ _ _ Hinv r ltac:(lia)) in Epr; discriminate]. }
      destruct (tr_role_decomp r Hr_lt) as [(k & Hk & ->) | (k & c & Hk & Hc & ->)].
      + (* Producer role in phase 0 *)
        specialize (Hpi k Hk); specialize (Hph k Hk).
        pose proof (ti_ppc_wf _ _ _ _ _ Hinv k Hk) as Hwfk.
        rewrite (ti_progs_prod _ _ _ _ _ Hinv k Hk) in Epr.
        destruct (ppc k) as [l | r is_empty | | | | | | | | |] eqn:Epk; cbn in Hpi, Hph, Hwfk; try discriminate.
        * (* TPPInitSc (a0 :: rem) *)
          destruct l as [|a0 rem]; [contradiction|].
          cbn [prod_pc_acts app] in Epr; injection Epr as -> <-.
          cbn [forallb] in Hwfk; apply andb_prop in Hwfk as [Hsc Hrem].
          assert (Hwf_a : act_wf st a = true).
          { unfold is_sc_r in Hsc; destruct a; try discriminate; apply Nat.eqb_eq in Hsc; subst;
            apply (tr_act_wf_simple tp st _ (ti_n_roles _ _ _ _ _ Hinv) (ti_n_slots _ _ _ _ _ Hinv) (ti_threads _ _ _ _ _ Hinv));
            unfold tr_prod, tr_role, tr_n_roles_cta; lia. }
          assert (Hstep : exists st1, epoch_step st a = Some st1 /\
            es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\ es_role_threads st1 = es_role_threads st /\
            (forall q, rs_vc (es_roles st1 q) = rs_vc (es_roles st q) /\
              rs_wgmma_queue (es_roles st1 q) = rs_wgmma_queue (es_roles st q) /\
              rs_wgmma_pending_smem (es_roles st1 q) = rs_wgmma_pending_smem (es_roles st q) /\
              rs_wgmma_pending_regs (es_roles st1 q) = rs_wgmma_pending_regs (es_roles st q) /\
              rs_bulk_queue (es_roles st1 q) = rs_bulk_queue (es_roles st q) /\
              rs_bulk_pending (es_roles st1 q) = rs_bulk_pending (es_roles st q)) /\
            es_slots st1 = es_slots st /\ es_mbars st1 = es_mbars st /\ es_bars st1 = es_bars st /\ es_unfenced st1 = es_unfenced st).
          { unfold is_sc_r in Hsc; destruct a; try discriminate; apply Nat.eqb_eq in Hsc; subst;
            destruct (Hq0 (tr_prod k) Hr_lt) as (Z1 & _ & Z3 & _);
            rewrite epoch_step_unfold_wf by exact Hwf_a; cbn;
            rewrite (reg_in_flight_nil _ _ Z3 Z1).
            - exists st; split_and; try reflexivity; intro q; split_and; reflexivity.
            - eexists; split; [reflexivity | split_and; try reflexivity; intro q; cbn; destruct (Nat.eqb_spec q (tr_prod k)) as [->|]; split_and; reflexivity]. }
          destruct Hstep as (st1 & Hs1 & En & Es & Eth & Hrq & Esl & Emb & Eba & Eunf).
          destruct (epoch_step_outcome_of_some _ _ _ Hs1) as [Hne Huniq].
          split; [exact Hne | intros st' Hs'; rewrite (Huniq st' Hs')].
          exists (fun k0 => if k0 =? k then TPPInitSc rem else ppc k0), cpc, 0.
          constructor;
            try (rewrite En; exact (ti_n_roles _ _ _ _ _ Hinv));
            try (rewrite Es; exact (ti_n_slots _ _ _ _ _ Hinv));
            try (rewrite Eth; exact (ti_threads _ _ _ _ _ Hinv)).
          -- intros k0 Hk0; unfold set_prog; destruct (Nat.eqb_spec k0 k) as [->|Hne0].
             ++ rewrite Nat.eqb_refl; reflexivity.
             ++ rewrite (proj2 (Nat.eqb_neq (tr_prod k0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)); apply (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
          -- intros k0 c0 Hk0 Hc0; unfold set_prog.
             rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)); apply (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0).
          -- intros r0 Hr0; unfold set_prog.
             rewrite (proj2 (Nat.eqb_neq r0 (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta in *; lia)); apply (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
          -- intros k0 Hk0; destruct (Nat.eqb_spec k0 k) as [->|]; [exact Hrem | apply (ti_ppc_wf _ _ _ _ _ Hinv k0 Hk0)].
          -- exact (ti_cpc_wf _ _ _ _ _ Hinv).
          -- exact (ti_gphase_bound _ _ _ _ _ Hinv).
          -- intros _. split_and.
             ++ intros k0 Hk0; destruct (Nat.eqb_spec k0 k) as [->|]; [reflexivity | apply (proj1 (ti_phase0 _ _ _ _ _ Hinv eq_refl) k0 Hk0)].
             ++ exact Hci.
             ++ rewrite Esl; exact Hsl0.
             ++ rewrite Eunf; exact Hunf0.
             ++ intros q Hq; destruct (Hrq q) as (_ & Q1 & Q2 & Q3 & Q4 & Q5); rewrite Q1, Q2, Q3, Q4, Q5; exact (Hq0 q Hq).
             ++ intros k0 r0 Hk0 Hr0; rewrite Emb.
                destruct (Nat.eqb_spec k0 k) as [->|Hne0].
                ** pose proof (Hmb0 k r0 Hk0 Hr0) as Hmk; rewrite Epk in Hmk; cbn in Hmk |- *. exact Hmk.
                ** destruct (Hmb0 k0 r0 Hk0 Hr0) as [Hf He]; split.
                   --- destruct (tpp_init_done (ppc k0) r0 false); [destruct Hf as (vc & E1 & E2 & E3); exists vc; rewrite (proj1 (Hrq (tr_prod k0))); split_and; [exact E1 | exact E2 | intros c0 Hc0 Hp0; rewrite (proj1 (Hrq (tr_role k0 c0))); exact (E3 c0 Hc0 Hp0)] | exact Hf].
                   --- destruct (tpp_init_done (ppc k0) r0 true); [destruct He as (vc & E1 & E2 & E3); exists vc; rewrite (proj1 (Hrq (tr_prod k0))); split_and; [exact E1 | exact E2 | intros c0 Hc0 Hp0; rewrite (proj1 (Hrq (tr_role k0 c0))); exact (E3 c0 Hc0 Hp0)] | exact He].
             ++ rewrite Emb; exact Hnone0.
             ++ intros k0 Hk0; destruct (Nat.eqb_spec k0 k) as [->|]; [pose proof (Hpast0 k Hk0) as Hp; rewrite Epk in Hp; exact Hp | exact (Hpast0 k0 Hk0)].
             ++ rewrite Eba; exact Hbar0.
          -- intros; discriminate.
          -- intros; discriminate.
        * (* TPPMbar r is_empty *)
          rename Hwfk into Hr0.
          destruct is_empty; cbn [prod_pc_acts app] in Epr; injection Epr as <- <-.
          -- (* Init empty r: TPPMbar r true -> if S r <? SR then TPPMbar (S r) false else TPPFence *)
             assert (Hwf_a : act_wf st (ActMbarInit (tr_prod k) (tr_mempty tp k r) (tr_empty_arrivals tp)) = true)
               by (apply (tr_act_wf_simple tp st _ (ti_n_roles _ _ _ _ _ Hinv) (ti_n_slots _ _ _ _ _ Hinv) (ti_threads _ _ _ _ _ Hinv)); exact Hr_lt).
             destruct (Hmb0 k r Hk Hr0) as [_ He]; rewrite Epk in He; cbn [tpp_init_done negb] in He; rewrite Nat.ltb_irrefl, !andb_false_r in He; cbn [orb] in He.
             assert (Harr : tr_empty_arrivals tp =? 0 = false) by (unfold tr_empty_arrivals; case (tr_clustered tp); reflexivity).
             assert (Hs1 : epoch_step st (ActMbarInit (tr_prod k) (tr_mempty tp k r) (tr_empty_arrivals tp)) =
               Some (upd_mbar (upd_role st (tr_prod k) (set_role_vc (es_roles st (tr_prod k)) (vc_inc (tr_prod k) (rs_vc (es_roles st (tr_prod k))))))
                       (tr_mempty tp k r)
                       (mk_mbar_record (tr_empty_arrivals tp) (tr_prod k) (vc_inc (tr_prod k) (rs_vc (es_roles st (tr_prod k)))) false 0 0 0 0 0 vc_empty [] (fun _ => None)))).
             { rewrite epoch_step_unfold_wf by exact Hwf_a; cbn; rewrite Harr, He; reflexivity. }
             destruct (epoch_step_outcome_of_some _ _ _ Hs1) as [Hne Huniq].
             split; [exact Hne | intros st' Hs'; rewrite (Huniq st' Hs')].
             set (pc_next := if S r <? SR then TPPMbar (S r) false else TPPFence).
             exists (fun k0 => if k0 =? k then pc_next else ppc k0), cpc, 0.
             constructor; cbn beta; cbn [es_n_roles es_n_slots es_role_threads es_roles es_slots es_mbars es_bars es_unfenced upd_mbar upd_role set_role_vc rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_bulk_queue rs_bulk_pending]; try apply (ti_n_roles _ _ _ _ _ Hinv); try apply (ti_n_slots _ _ _ _ _ Hinv); try apply (ti_threads _ _ _ _ _ Hinv); try apply (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
             ++ intros k0 Hk0; unfold set_prog; destruct (Nat.eqb_spec k0 k) as [->|Hne0].
                ** rewrite Nat.eqb_refl; unfold pc_next. destruct (Nat.ltb_spec (S r) SR); cbn [prod_pc_acts].
                   --- replace (SR - S r) with (S (SR - S (S r))) by lia; cbn [seq flat_map app]; rewrite <- ?app_assoc; reflexivity.
                   --- replace (SR - S r) with 0 by lia; reflexivity.
                ** rewrite (proj2 (Nat.eqb_neq (tr_prod k0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)); apply (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
             ++ intros k0 c0 Hk0 Hc0; unfold set_prog.
                rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)); apply (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0).
             ++ intros q Hq; unfold set_prog.
                rewrite (proj2 (Nat.eqb_neq q (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta in *; lia)); apply (ti_progs_oob _ _ _ _ _ Hinv q Hq).
             ++ intros k0 Hk0; destruct (Nat.eqb_spec k0 k) as [->|]; [unfold pc_next; destruct (Nat.ltb_spec (S r) SR); cbn; auto | apply (ti_ppc_wf _ _ _ _ _ Hinv k0 Hk0)].
             ++ exact (ti_cpc_wf _ _ _ _ _ Hinv).
             ++ intros _. split_and; try exact Hci; try exact Hsl0; try exact Hunf0; try exact Hbar0.
                ** intros k0 Hk0; destruct (Nat.eqb_spec k0 k) as [->|]; [unfold pc_next; destruct (S r <? SR); reflexivity | apply (proj1 (ti_phase0 _ _ _ _ _ Hinv eq_refl) k0 Hk0)].
                ** intros q Hq; destruct (Nat.eqb_spec q (tr_prod k)) as [->|]; exact (Hq0 _ Hq).
                ** intros k0 r1 Hk0 Hr1; destruct (Nat.eqb_spec k0 k) as [->|Hne0].
                   --- pose proof (Hmb0 k r1 Hk0 Hr1) as [Hf1 He1]; rewrite Epk in Hf1, He1; cbn [tpp_init_done tpp_fenced_init negb] in Hf1, He1.
                       assert (Hfi : tpp_fenced_init pc_next = false) by (unfold pc_next; destruct (S r <? SR); reflexivity).
                       assert (Hdf : tpp_init_done pc_next r1 false = (r1 <? S r)).
                       { unfold pc_next; destruct (Nat.ltb_spec (S r) SR); [cbn; rewrite !andb_false_r, orb_false_r; reflexivity | symmetry; apply Nat.ltb_lt; lia]. }
                       assert (Hde : tpp_init_done pc_next r1 true = (r1 <? S r)).
                       { unfold pc_next; destruct (Nat.ltb_spec (S r) SR); [cbn; rewrite !andb_false_r, orb_false_r; reflexivity | symmetry; apply Nat.ltb_lt; lia]. }
                       assert (Hdf_old : (r1 <? r) || (r1 =? r) = (r1 <? S r)).
                       { destruct (Nat.ltb_spec r1 r), (Nat.eqb_spec r1 r), (Nat.ltb_spec r1 (S r)); try lia; reflexivity. }
                       rewrite !andb_true_r, Hdf_old in Hf1; rewrite !andb_false_r, !andb_true_r, orb_false_r in He1.
                       rewrite Hfi, Hdf, Hde; split.
                       +++ destruct (Nat.ltb_spec r1 (S r)).
                           *** destruct Hf1 as (vc & Ef & Hvc & Hc0).
                               exists vc; rewrite (proj2 (Nat.eqb_neq (tr_mfull tp k r1) (tr_mempty tp k r)) (tr_mfull_neq_mempty k r1 k r Hr1 Hr0)).
                               rewrite Nat.eqb_refl; split_and; [exact Ef | eapply Nat.le_trans; [exact Hvc | apply vc_inc_ge] |].
                               intros c0 Hc0' Hp0; rewrite (proj2 (Nat.eqb_neq (tr_role k c0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)); exact (Hc0 c0 Hc0' Hp0).
                           *** rewrite (proj2 (Nat.eqb_neq (tr_mfull tp k r1) (tr_mempty tp k r)) (tr_mfull_neq_mempty k r1 k r Hr1 Hr0)); exact Hf1.
                       +++ destruct (Nat.eq_dec r1 r) as [->|Hner].
                           *** rewrite (proj2 (Nat.ltb_lt r (S r)) ltac:(lia)), !Nat.eqb_refl.
                               eexists; split_and; [reflexivity | cbn [rs_vc set_role_vc]; lia |].
                               intros c0 Hc0' Hp0; destruct (Hpast0 k Hk0) as [_ Hiff]; specialize (Hiff c0 Hc0'); rewrite Epk in Hiff; cbn in Hiff; congruence.
                           *** rewrite (proj2 (Nat.eqb_neq (tr_mempty tp k r1) (tr_mempty tp k r)) ltac:(intro H; apply tr_mempty_inj in H; lia)).
                               destruct (Nat.ltb_spec r1 (S r)), (Nat.ltb_spec r1 r); try lia.
                               ---- destruct He1 as (vc & Ee1 & Hvc & Hc0); exists vc; rewrite Nat.eqb_refl; split_and; [exact Ee1 | eapply Nat.le_trans; [exact Hvc | apply vc_inc_ge] | intros c0 Hc0' Hp0; rewrite (proj2 (Nat.eqb_neq (tr_role k c0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)); exact (Hc0 c0 Hc0' Hp0)].
                               ---- exact He1.
                   --- destruct (Hmb0 k0 r1 Hk0 Hr1) as [Hf1 He1].
                       rewrite (proj2 (Nat.eqb_neq (tr_mfull tp k0 r1) (tr_mempty tp k r)) (tr_mfull_neq_mempty k0 r1 k r Hr1 Hr0)).
                       rewrite (proj2 (Nat.eqb_neq (tr_mempty tp k0 r1) (tr_mempty tp k r)) ltac:(intro H; apply tr_mempty_inj in H; lia)).
                       rewrite (proj2 (Nat.eqb_neq (tr_prod k0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)).
                       split.
                       +++ destruct (tpp_init_done (ppc k0) r1 false); [destruct Hf1 as (vc & E1 & E2 & E3); exists vc; split_and; [exact E1 | exact E2 | intros c0 Hc0' Hp0; rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)); exact (E3 c0 Hc0' Hp0)] | exact Hf1].
                       +++ destruct (tpp_init_done (ppc k0) r1 true); [destruct He1 as (vc & E1 & E2 & E3); exists vc; split_and; [exact E1 | exact E2 | intros c0 Hc0' Hp0; rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)); exact (E3 c0 Hc0' Hp0)] | exact He1].
                ** intros m0 Hm0. rewrite (proj2 (Nat.eqb_neq m0 (tr_mempty tp k r)) (proj2 (Hm0 k r Hk Hr0))). exact (Hnone0 m0 Hm0).
                ** intros k0 Hk0; destruct (Nat.eqb_spec k0 k) as [->|]; [|exact (Hpast0 k0 Hk0)].
                   pose proof (Hpast0 k Hk0) as Hp; rewrite Epk in Hp; unfold pc_next; destruct (S r <? SR); exact Hp.
          -- (* Init full r: TPPMbar r false -> TPPMbar r true *)
             assert (Hwf_a : act_wf st (ActMbarInit (tr_prod k) (tr_mfull tp k r) 1) = true)
               by (apply (tr_act_wf_simple tp st _ (ti_n_roles _ _ _ _ _ Hinv) (ti_n_slots _ _ _ _ _ Hinv) (ti_threads _ _ _ _ _ Hinv)); exact Hr_lt).
             destruct (Hmb0 k r Hk Hr0) as [Hf _]; rewrite Epk in Hf; cbn [tpp_init_done negb] in Hf; rewrite Nat.ltb_irrefl, !andb_false_r in Hf; cbn [orb] in Hf.
             assert (Hs1 : epoch_step st (ActMbarInit (tr_prod k) (tr_mfull tp k r) 1) =
               Some (upd_mbar (upd_role st (tr_prod k) (set_role_vc (es_roles st (tr_prod k)) (vc_inc (tr_prod k) (rs_vc (es_roles st (tr_prod k))))))
                       (tr_mfull tp k r)
                       (mk_mbar_record 1 (tr_prod k) (vc_inc (tr_prod k) (rs_vc (es_roles st (tr_prod k)))) false 0 0 0 0 0 vc_empty [] (fun _ => None)))).
             { rewrite epoch_step_unfold_wf by exact Hwf_a; cbn; rewrite Hf; reflexivity. }
             destruct (epoch_step_outcome_of_some _ _ _ Hs1) as [Hne Huniq].
             split; [exact Hne | intros st' Hs'; rewrite (Huniq st' Hs')].
             exists (fun k0 => if k0 =? k then TPPMbar r true else ppc k0), cpc, 0.
             constructor; cbn beta; cbn [es_n_roles es_n_slots es_role_threads es_roles es_slots es_mbars es_bars es_unfenced upd_mbar upd_role set_role_vc rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_bulk_queue rs_bulk_pending]; try apply (ti_n_roles _ _ _ _ _ Hinv); try apply (ti_n_slots _ _ _ _ _ Hinv); try apply (ti_threads _ _ _ _ _ Hinv); try apply (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
             ++ intros k0 Hk0; unfold set_prog; destruct (Nat.eqb_spec k0 k) as [->|Hne0].
                ** rewrite Nat.eqb_refl; reflexivity.
                ** rewrite (proj2 (Nat.eqb_neq (tr_prod k0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)); apply (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
             ++ intros k0 c0 Hk0 Hc0; unfold set_prog.
                rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)); apply (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0).
             ++ intros q Hq; unfold set_prog.
                rewrite (proj2 (Nat.eqb_neq q (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta in *; lia)); apply (ti_progs_oob _ _ _ _ _ Hinv q Hq).
             ++ intros k0 Hk0; destruct (Nat.eqb_spec k0 k) as [->|]; [exact Hr0 | apply (ti_ppc_wf _ _ _ _ _ Hinv k0 Hk0)].
             ++ exact (ti_cpc_wf _ _ _ _ _ Hinv).
             ++ intros _. split_and; try exact Hci; try exact Hsl0; try exact Hunf0; try exact Hbar0.
                ** intros k0 Hk0; destruct (Nat.eqb_spec k0 k) as [->|]; [reflexivity | apply (proj1 (ti_phase0 _ _ _ _ _ Hinv eq_refl) k0 Hk0)].
                ** intros q Hq; destruct (Nat.eqb_spec q (tr_prod k)) as [->|]; exact (Hq0 _ Hq).
                ** intros k0 r1 Hk0 Hr1; destruct (Nat.eqb_spec k0 k) as [->|Hne0].
                   --- pose proof (Hmb0 k r1 Hk0 Hr1) as [Hf1 He1]; rewrite Epk in Hf1, He1.
                       assert (Hdf_old : tpp_init_done (TPPMbar r false) r1 false = (r1 <? r)) by (cbn [tpp_init_done negb]; rewrite !andb_false_r, orb_false_r; reflexivity).
                       assert (Hde_old : tpp_init_done (TPPMbar r false) r1 true = (r1 <? r)) by (cbn [tpp_init_done negb]; rewrite !andb_false_r, orb_false_r; reflexivity).
                       assert (Hdf_new : tpp_init_done (TPPMbar r true) r1 false = (r1 <? S r)).
                       { cbn [tpp_init_done negb]; rewrite !andb_true_r; destruct (Nat.ltb_spec r1 r), (Nat.eqb_spec r1 r), (Nat.ltb_spec r1 (S r)); try lia; reflexivity. }
                       assert (Hde_new : tpp_init_done (TPPMbar r true) r1 true = (r1 <? r)) by (cbn [tpp_init_done negb]; rewrite !andb_false_r, !andb_true_r, orb_false_r; reflexivity).
                       rewrite Hdf_old in Hf1; rewrite Hde_old in He1; cbn [tpp_fenced_init] in Hf1, He1.
                       cbn iota; rewrite Hdf_new, Hde_new; cbn [tpp_fenced_init]; split.
                       +++ destruct (Nat.eq_dec r1 r) as [->|Hner].
                           *** rewrite (proj2 (Nat.ltb_lt r (S r)) ltac:(lia)), !Nat.eqb_refl.
                               eexists; split_and; [reflexivity | cbn [rs_vc set_role_vc]; lia |].
                               intros c0 Hc0' Hp0; destruct (Hpast0 k Hk0) as [_ Hiff]; specialize (Hiff c0 Hc0'); rewrite Epk in Hiff; cbn in Hiff; congruence.
                           *** rewrite (proj2 (Nat.eqb_neq (tr_mfull tp k r1) (tr_mfull tp k r)) ltac:(intro H; apply tr_mfull_inj in H; lia)).
                               destruct (Nat.ltb_spec r1 (S r)), (Nat.ltb_spec r1 r); try lia.
                               ---- destruct Hf1 as (vc & Ef1 & Hvc & Hc0); exists vc; rewrite Nat.eqb_refl; split_and; [exact Ef1 | eapply Nat.le_trans; [exact Hvc | apply vc_inc_ge] | intros c0 Hc0' Hp0; rewrite (proj2 (Nat.eqb_neq (tr_role k c0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)); exact (Hc0 c0 Hc0' Hp0)].
                               ---- exact Hf1.
                       +++ rewrite (proj2 (Nat.eqb_neq (tr_mempty tp k r1) (tr_mfull tp k r)) ltac:(intro H; symmetry in H; exact (tr_mfull_neq_mempty k r k r1 Hr0 Hr1 H))).
                           destruct (Nat.ltb_spec r1 r); [destruct He1 as (vc & Ee1 & Hvc & Hc0); exists vc; rewrite Nat.eqb_refl; split_and; [exact Ee1 | eapply Nat.le_trans; [exact Hvc | apply vc_inc_ge] | intros c0 Hc0' Hp0; rewrite (proj2 (Nat.eqb_neq (tr_role k c0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)); exact (Hc0 c0 Hc0' Hp0)] | exact He1].
                   --- destruct (Hmb0 k0 r1 Hk0 Hr1) as [Hf1 He1].
                       rewrite (proj2 (Nat.eqb_neq (tr_mfull tp k0 r1) (tr_mfull tp k r)) ltac:(intro H; apply tr_mfull_inj in H; lia)).
                       rewrite (proj2 (Nat.eqb_neq (tr_mempty tp k0 r1) (tr_mfull tp k r)) ltac:(intro H; symmetry in H; exact (tr_mfull_neq_mempty k r k0 r1 Hr0 Hr1 H))).
                       rewrite (proj2 (Nat.eqb_neq (tr_prod k0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)).
                       split.
                       +++ destruct (tpp_init_done (ppc k0) r1 false); [destruct Hf1 as (vc & E1 & E2 & E3); exists vc; split_and; [exact E1 | exact E2 | intros c0 Hc0' Hp0; rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)); exact (E3 c0 Hc0' Hp0)] | exact Hf1].
                       +++ destruct (tpp_init_done (ppc k0) r1 true); [destruct He1 as (vc & E1 & E2 & E3); exists vc; split_and; [exact E1 | exact E2 | intros c0 Hc0' Hp0; rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)); exact (E3 c0 Hc0' Hp0)] | exact He1].
                ** intros m0 Hm0. rewrite (proj2 (Nat.eqb_neq m0 (tr_mfull tp k r)) (proj1 (Hm0 k r Hk Hr0))). exact (Hnone0 m0 Hm0).
                ** intros k0 Hk0; destruct (Nat.eqb_spec k0 k) as [->|]; [|exact (Hpast0 k0 Hk0)].
                   pose proof (Hpast0 k Hk0) as Hp; rewrite Epk in Hp; exact Hp.
        * (* TPPFence *)
          cbn [prod_pc_acts] in Epr; injection Epr as <- <-.
          assert (Hwf_a : act_wf st (ActFenceMbarInit (tr_prod k)) = true)
            by (apply (tr_act_wf_simple tp st _ (ti_n_roles _ _ _ _ _ Hinv) (ti_n_slots _ _ _ _ _ Hinv) (ti_threads _ _ _ _ _ Hinv)); exact Hr_lt).
          set (st1 := mk_epoch_state (es_n_roles st) (es_n_slots st) (es_role_threads st) (es_roles st) (es_slots st)
            (fun m => match es_mbars st m with
              | Some mb => if Nat.eqb (mb_init_role mb) (tr_prod k)
                  then Some (mk_mbar_record (mb_init_arrivals mb) (mb_init_role mb) (rs_vc (es_roles st (tr_prod k))) true
                               (mb_phase mb) (mb_arrived mb) (mb_pending_tx mb) (mb_issued_tmas mb) (mb_completed_tmas mb)
                               (mb_phase_vc mb) (mb_phase_slots mb) (mb_completed_vcs mb))
                  else Some mb
              | None => None end)
            (es_mbar_ids st) (es_bars st) (es_syncs st) (es_unfenced st)).
          assert (Hs1 : epoch_step st (ActFenceMbarInit (tr_prod k)) = Some st1)
            by (rewrite epoch_step_unfold_wf by exact Hwf_a; reflexivity).
          destruct (epoch_step_outcome_of_some _ _ _ Hs1) as [Hne Huniq].
          split; [exact Hne | intros st' Hs'; rewrite (Huniq st' Hs')].
          exists (fun k0 => if k0 =? k then TPPBar0 else ppc k0), cpc, 0.
          constructor; cbn beta; cbn [es_n_roles es_n_slots es_role_threads es_roles es_slots es_mbars es_bars es_unfenced]; try apply (ti_n_roles _ _ _ _ _ Hinv); try apply (ti_n_slots _ _ _ _ _ Hinv); try apply (ti_threads _ _ _ _ _ Hinv); try apply (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
          -- intros k0 Hk0; unfold set_prog; destruct (Nat.eqb_spec k0 k) as [->|]; [rewrite Nat.eqb_refl; reflexivity | rewrite (proj2 (Nat.eqb_neq (tr_prod k0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)); apply (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0)].
          -- intros k0 c0 Hk0 Hc0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)); apply (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0).
          -- intros q Hq; unfold set_prog; rewrite (proj2 (Nat.eqb_neq q (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta in *; lia)); apply (ti_progs_oob _ _ _ _ _ Hinv q Hq).
          -- intros k0 Hk0; destruct (Nat.eqb_spec k0 k) as [->|]; [exact I | apply (ti_ppc_wf _ _ _ _ _ Hinv k0 Hk0)].
          -- exact (ti_cpc_wf _ _ _ _ _ Hinv).
          -- intros _. split_and; try exact Hci; try exact Hsl0; try exact Hunf0; try exact Hq0; try exact Hbar0.
             ++ intros k0 Hk0; destruct (Nat.eqb_spec k0 k) as [->|]; [reflexivity | apply (proj1 (ti_phase0 _ _ _ _ _ Hinv eq_refl) k0 Hk0)].
             ++ intros k0 r1 Hk0 Hr1; unfold st1; cbn [es_mbars es_roles]; destruct (Nat.eqb_spec k0 k) as [->|Hne0].
                ** pose proof (Hmb0 k r1 Hk0 Hr1) as [Hf1 He1]; rewrite Epk in Hf1, He1; cbn in Hf1, He1 |- *.
                   destruct Hf1 as (vc1 & Ef1 & _ & _); destruct He1 as (vc2 & Ee1 & _ & _).
                   split; [rewrite Ef1, Nat.eqb_refl; eexists; split_and; [reflexivity | lia | intros c0 Hc0' Hp0; destruct (Hpast0 k Hk0) as [_ Hiff]; specialize (Hiff c0 Hc0'); rewrite Epk in Hiff; cbn in Hiff; congruence]
                          |rewrite Ee1, Nat.eqb_refl; eexists; split_and; [reflexivity | lia | intros c0 Hc0' Hp0; destruct (Hpast0 k Hk0) as [_ Hiff]; specialize (Hiff c0 Hc0'); rewrite Epk in Hiff; cbn in Hiff; congruence]].
                ** destruct (Hmb0 k0 r1 Hk0 Hr1) as [Hf1 He1]; split.
                   --- destruct (tpp_init_done (ppc k0) r1 false); [destruct Hf1 as (vc & Ef1 & Hvc & Hc0); rewrite Ef1; cbn; rewrite (proj2 (Nat.eqb_neq (tr_prod k0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)); exists vc; split_and; [reflexivity | exact Hvc | exact Hc0] | rewrite Hf1; reflexivity].
                   --- destruct (tpp_init_done (ppc k0) r1 true); [destruct He1 as (vc & Ee1 & Hvc & Hc0); rewrite Ee1; cbn; rewrite (proj2 (Nat.eqb_neq (tr_prod k0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)); exists vc; split_and; [reflexivity | exact Hvc | exact Hc0] | rewrite He1; reflexivity].
             ++ intros m0 Hm0; unfold st1; cbn [es_mbars]; rewrite (Hnone0 m0 Hm0); reflexivity.
             ++ intros k0 Hk0; destruct (Nat.eqb_spec k0 k) as [->|]; [pose proof (Hpast0 k Hk0) as Hp; rewrite Epk in Hp; exact Hp | exact (Hpast0 k0 Hk0)].
        * (* TPPBar0: ActBarSync is not ReadyRole *)
          cbn [prod_pc_acts] in Epr; injection Epr as <- <-; discriminate.
        * (* TPPCSync0: ActClusterSync is not ReadyRole *)
          cbn [prod_pc_acts] in Epr; injection Epr as <- <-; discriminate.
      + (* Consumer role in phase 0 *)
        specialize (Hci k c Hk Hc); specialize (Hch k c Hk Hc).
        pose proof (ti_cpc_wf _ _ _ _ _ Hinv k c Hk Hc) as Hwfk.
        rewrite (ti_progs_cons _ _ _ _ _ Hinv k c Hk Hc) in Epr.
        destruct (cpc k c) as [l | | | | | | | | | | | |] eqn:Eck; cbn in Hci, Hch, Hwfk; try discriminate.
        * (* TCPInitSc (a0 :: rem) *)
          destruct l as [|a0 rem]; [contradiction|].
          cbn [cons_pc_acts app] in Epr; injection Epr as -> <-.
          cbn [forallb] in Hwfk; apply andb_prop in Hwfk as [Hsc Hrem].
          assert (Hwf_a : act_wf st a = true).
          { unfold is_sc_r in Hsc; destruct a; try discriminate; apply Nat.eqb_eq in Hsc; subst;
            apply (tr_act_wf_simple tp st _ (ti_n_roles _ _ _ _ _ Hinv) (ti_n_slots _ _ _ _ _ Hinv) (ti_threads _ _ _ _ _ Hinv));
            exact Hr_lt. }
          assert (Hstep : exists st1, epoch_step st a = Some st1 /\
            es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\ es_role_threads st1 = es_role_threads st /\
            (forall q, rs_vc (es_roles st1 q) = rs_vc (es_roles st q) /\
              rs_wgmma_queue (es_roles st1 q) = rs_wgmma_queue (es_roles st q) /\
              rs_wgmma_pending_smem (es_roles st1 q) = rs_wgmma_pending_smem (es_roles st q) /\
              rs_wgmma_pending_regs (es_roles st1 q) = rs_wgmma_pending_regs (es_roles st q) /\
              rs_bulk_queue (es_roles st1 q) = rs_bulk_queue (es_roles st q) /\
              rs_bulk_pending (es_roles st1 q) = rs_bulk_pending (es_roles st q)) /\
            es_slots st1 = es_slots st /\ es_mbars st1 = es_mbars st /\ es_bars st1 = es_bars st /\ es_unfenced st1 = es_unfenced st).
          { unfold is_sc_r in Hsc; destruct a; try discriminate; apply Nat.eqb_eq in Hsc; subst;
            destruct (Hq0 (tr_role k c) Hr_lt) as (Z1 & _ & Z3 & _);
            rewrite epoch_step_unfold_wf by exact Hwf_a; cbn;
            rewrite (reg_in_flight_nil _ _ Z3 Z1).
            - exists st; split_and; try reflexivity; intro q; split_and; reflexivity.
            - eexists; split; [reflexivity | split_and; try reflexivity; intro q; cbn; destruct (Nat.eqb_spec q (tr_role k c)) as [->|]; split_and; reflexivity]. }
          destruct Hstep as (st1 & Hs1 & En & Es & Eth & Hrq & Esl & Emb & Eba & Eunf).
          destruct (epoch_step_outcome_of_some _ _ _ Hs1) as [Hne Huniq].
          split; [exact Hne | intros st' Hs'; rewrite (Huniq st' Hs')].
          exists ppc, (fun k0 c0 => if (k0 =? k) && (c0 =? c) then TCPInitSc rem else cpc k0 c0), 0.
          constructor;
            try (rewrite En; exact (ti_n_roles _ _ _ _ _ Hinv));
            try (rewrite Es; exact (ti_n_slots _ _ _ _ _ Hinv));
            try (rewrite Eth; exact (ti_threads _ _ _ _ _ Hinv)).
          -- intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq (tr_prod k0) (tr_role k c)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)); apply (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
          -- intros k0 c0 Hk0 Hc0; unfold set_prog.
             destruct (Nat.eqb_spec k0 k) as [->|Hnek]; destruct (Nat.eqb_spec c0 c) as [->|Hnec]; cbn;
               [rewrite Nat.eqb_refl; reflexivity
               |rewrite (proj2 (Nat.eqb_neq (tr_role k c0) (tr_role k c)) ltac:(unfold tr_role, tr_n_roles_cta; lia)); apply (ti_progs_cons _ _ _ _ _ Hinv k c0 Hk0 Hc0)
               |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c) (tr_role k c)) ltac:(unfold tr_role, tr_n_roles_cta; lia)); apply (ti_progs_cons _ _ _ _ _ Hinv k0 c Hk0 Hc0)
               |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) (tr_role k c)) ltac:(unfold tr_role, tr_n_roles_cta; lia)); apply (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
          -- intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 (tr_role k c)) ltac:(unfold tr_role, tr_n_roles_cta in *; lia)); apply (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
          -- exact (ti_ppc_wf _ _ _ _ _ Hinv).
          -- intros k0 c0 Hk0 Hc0; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [exact Hrem | | |]; apply (ti_cpc_wf _ _ _ _ _ Hinv); assumption.
          -- exact (ti_gphase_bound _ _ _ _ _ Hinv).
          -- intros _. split_and; try exact Hpi; try (rewrite Esl; exact Hsl0); try (rewrite Eunf; exact Hunf0); try (rewrite Emb; exact Hnone0); try (rewrite Eba; exact Hbar0).
             ++ intros k0 c0 Hk0 Hc0; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [reflexivity | | |]; apply (proj1 (proj2 (ti_phase0 _ _ _ _ _ Hinv eq_refl))); assumption.
             ++ intros q Hq; destruct (Hrq q) as (_ & Q1 & Q2 & Q3 & Q4 & Q5); rewrite Q1, Q2, Q3, Q4, Q5; exact (Hq0 q Hq).
             ++ intros k0 r0 Hk0 Hr0; rewrite Emb; destruct (Hmb0 k0 r0 Hk0 Hr0) as [Hf He]; split.
                ** destruct (tpp_init_done (ppc k0) r0 false); [destruct Hf as (vc & E1 & E2 & E3); exists vc; rewrite (proj1 (Hrq (tr_prod k0))); split_and; [exact E1 | exact E2 | intros c0 Hc0 Hp0; rewrite (proj1 (Hrq (tr_role k0 c0))); destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn in Hp0; try discriminate; apply E3; assumption] | exact Hf].
                ** destruct (tpp_init_done (ppc k0) r0 true); [destruct He as (vc & E1 & E2 & E3); exists vc; rewrite (proj1 (Hrq (tr_prod k0))); split_and; [exact E1 | exact E2 | intros c0 Hc0 Hp0; rewrite (proj1 (Hrq (tr_role k0 c0))); destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn in Hp0; try discriminate; apply E3; assumption] | exact He].
             ++ intros k0 Hk0; destruct (Hpast0 k0 Hk0) as [H1 H2]; split; [exact H1|].
                intros c0 Hc0; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [specialize (H2 c Hc); rewrite Eck in H2; exact H2 | exact (H2 c0 Hc0) | exact (H2 c Hc0) | exact (H2 c0 Hc0)].
          -- intros; discriminate.
          -- intros; discriminate.
        * cbn [cons_pc_acts] in Epr; injection Epr as <- <-; discriminate.
        * cbn [cons_pc_acts] in Epr; injection Epr as <- <-; discriminate.
    - (* BarSync in phase 0 *)
      assert (Hr0_ex : exists r0, In r0 ps) by (destruct ps as [|r0 ?]; [contradiction | exists r0; left; reflexivity]).
      destruct Hr0_ex as [r0 Hin0].
      destruct (Hps r0 Hin0) as (rest0 & Epr0).
      assert (Hr0_lt : r0 < NC * tr_n_roles_cta).
      { destruct (Nat.lt_ge_cases r0 (NC * tr_n_roles_cta)); [assumption | rewrite (ti_progs_oob _ _ _ _ _ Hinv r0 ltac:(lia)) in Epr0; discriminate]. }
      assert (Hb_eq : exists k, k < NC /\ b = tr_bar0_id k /\ ps = tr_cta_roles k /\ n = tr_cta_threads).
      { destruct (tr_role_decomp r0 Hr0_lt) as [(k & Hk & ->) | (k & c & Hk & Hc & ->)].
        - specialize (Hpi k Hk); specialize (Hph k Hk).
          rewrite (ti_progs_prod _ _ _ _ _ Hinv k Hk) in Epr0.
          destruct (ppc k) as [l | r is_empty | | | | | | | | |] eqn:Epk; cbn in Hpi, Hph; try discriminate;
            [destruct l as [|a0 rem]; [contradiction | cbn in Epr0; injection Epr0 as Ea _; pose proof (ti_ppc_wf _ _ _ _ _ Hinv k Hk) as Hw; rewrite Epk in Hw; cbn in Hw; apply andb_prop in Hw as [Hsc _]; rewrite Ea in Hsc; discriminate]
            |destruct is_empty; cbn [prod_pc_acts app] in Epr0; discriminate
            |cbn [prod_pc_acts] in Epr0; unfold tr_bar0 in Epr0; injection Epr0 as <- <- <- _; exists k; split_and; [exact Hk | reflexivity | reflexivity | reflexivity]].
        - specialize (Hci k c Hk Hc); specialize (Hch k c Hk Hc).
          rewrite (ti_progs_cons _ _ _ _ _ Hinv k c Hk Hc) in Epr0.
          destruct (cpc k c) as [l | | | | | | | | | | | |] eqn:Eck; cbn in Hci, Hch; try discriminate;
            [destruct l as [|a0 rem]; [contradiction | cbn in Epr0; injection Epr0 as Ea _; pose proof (ti_cpc_wf _ _ _ _ _ Hinv k c Hk Hc) as Hw; rewrite Eck in Hw; cbn in Hw; apply andb_prop in Hw as [Hsc _]; rewrite Ea in Hsc; discriminate]
            |cbn [cons_pc_acts] in Epr0; unfold tr_bar0 in Epr0; injection Epr0 as <- <- <- _; exists k; split_and; [exact Hk | reflexivity | reflexivity | reflexivity]]. }
      destruct Hb_eq as (k & Hk & -> & -> & ->).
      (* Show producer k is at TPPBar0 and both consumers of k are at TCPBar0 *)
      assert (Hpk_bar : ppc k = TPPBar0).
      { destruct (Hps (tr_prod k) ltac:(unfold tr_cta_roles, tr_prod; cbn; right; right; left; reflexivity)) as (rest & Ep).
        rewrite (ti_progs_prod _ _ _ _ _ Hinv k Hk) in Ep.
        specialize (Hpi k Hk); specialize (Hph k Hk).
        destruct (ppc k) as [l | r is_empty | | | | | | | | |] eqn:Epk; cbn in Hpi, Hph; try discriminate;
          [destruct l as [|a0 rem]; [contradiction | cbn in Ep; injection Ep as Ea _; pose proof (ti_ppc_wf _ _ _ _ _ Hinv k Hk) as Hw; rewrite Epk in Hw; cbn in Hw; apply andb_prop in Hw as [Hsc _]; rewrite Ea in Hsc; discriminate]
          |destruct is_empty; cbn [prod_pc_acts app] in Ep; discriminate
          |reflexivity]. }
      assert (Hck_bar : forall c, c < 2 -> cpc k c = TCPBar0).
      { intros c Hc. destruct (Hps (tr_role k c) ltac:(unfold tr_cta_roles; destruct c as [|[|?]]; cbn; auto; lia)) as (rest & Ep).
        rewrite (ti_progs_cons _ _ _ _ _ Hinv k c Hk Hc) in Ep.
        specialize (Hci k c Hk Hc); specialize (Hch k c Hk Hc).
        destruct (cpc k c) as [l | | | | | | | | | | | |] eqn:Eck; cbn in Hci, Hch; try discriminate;
          [destruct l as [|a0 rem]; [contradiction | cbn in Ep; injection Ep as Ea _; pose proof (ti_cpc_wf _ _ _ _ _ Hinv k c Hk Hc) as Hw; rewrite Eck in Hw; cbn in Hw; apply andb_prop in Hw as [Hsc _]; rewrite Ea in Hsc; discriminate]
          |reflexivity]. }
      assert (Hwf_b : act_wf st (tr_bar0 k) = true)
        by (apply tr_bar0_wf; [exact (ti_n_roles _ _ _ _ _ Hinv) | exact (ti_n_slots _ _ _ _ _ Hinv) | exact (ti_threads _ _ _ _ _ Hinv) | exact Hk]).
      assert (Hbok : bar_ok st (tr_bar0_id k) (tr_cta_roles k) tr_cta_threads = true).
      { destruct (Hbar0 (tr_bar0_id k)) as [Hn | (k' & Hk' & Eb & Hs')].
        - apply bar_ok_fresh; exact Hn.
        - unfold tr_bar0_id in Eb; apply tr_bar_inj in Eb; [|unfold tr_n_bars_cta; lia|unfold tr_n_bars_cta; lia].
          destruct Eb as [-> _]; apply bar_ok_bound_same; exact Hs'. }
      set (st' := bar_sync_apply (bar_bind st (tr_bar0_id k) (tr_cta_roles k) tr_cta_threads) (tr_cta_roles k)).
      assert (Hs1 : epoch_step st (tr_bar0 k) = Some st').
      { rewrite epoch_step_unfold_wf by exact Hwf_b; unfold tr_bar0, tr_cta_roles; cbn [epoch_step_core]; fold (tr_cta_roles k); rewrite Hbok; reflexivity. }
      destruct (epoch_step_outcome_of_some _ _ _ Hs1) as [Hne Huniq].
      split; [exact Hne | intros st1 Hs1'; rewrite (Huniq st1 Hs1')].
      case_eq (tr_clustered tp); intros Hcl.
      + (* 2-CTA cluster: stay in Phase 0, CTA k advances to TPPCSync0 / TCPCSync0 *)
        set (stB := bar_bind st (tr_bar0_id k) (tr_cta_roles k) tr_cta_threads).
        assert (HstB_meta : es_n_roles stB = es_n_roles st /\ es_n_slots stB = es_n_slots st /\
          es_role_threads stB = es_role_threads st /\ es_roles stB = es_roles st /\
          es_slots stB = es_slots st /\ es_mbars stB = es_mbars st /\ es_unfenced stB = es_unfenced st)
          by (unfold stB, bar_bind; destruct (es_bars st (tr_bar0_id k)); cbn; repeat split).
        destruct HstB_meta as (Bn & Bs & Bth & Bro & Bsl & Bmb & Bunf).
        assert (Hst'_meta : forall r,
          rs_wgmma_queue (es_roles st' r) = rs_wgmma_queue (es_roles st r) /\
          rs_wgmma_pending_smem (es_roles st' r) = rs_wgmma_pending_smem (es_roles st r) /\
          rs_wgmma_pending_regs (es_roles st' r) = rs_wgmma_pending_regs (es_roles st r) /\
          rs_bulk_queue (es_roles st' r) = rs_bulk_queue (es_roles st r) /\
          rs_bulk_pending (es_roles st' r) = rs_bulk_pending (es_roles st r) /\
          es_slots st' = es_slots st /\ es_mbars st' = es_mbars st /\
          es_unfenced st' = es_unfenced st /\ es_n_roles st' = es_n_roles st /\
          es_n_slots st' = es_n_slots st /\ es_role_threads st' = es_role_threads st /\
          es_bars st' = es_bars stB).
        { intros r; destruct (bar_sync_keeps_queues stB (tr_cta_roles k) r) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
          destruct (bar_sync_keeps_bulk_syncs stB (tr_cta_roles k) r) as (B1 & B2 & _).
          fold st' in A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, B1, B2.
          rewrite Bro, Bsl, Bmb, Bunf, Bn, Bs, Bth in *; repeat split; assumption. }
        destruct (Hst'_meta 0) as (_ & _ & _ & _ & _ & Esl' & Emb' & Eunf' & Enr' & Ens' & Eth' & Ebar').
        exists (fun k0 => if k0 =? k then TPPCSync0 else ppc k0),
               (fun k0 c0 => if k0 =? k then TCPCSync0 else cpc k0 c0), 0.
        constructor;
          try (rewrite Enr', (ti_n_roles _ _ _ _ _ Hinv); reflexivity);
          try (rewrite Ens', (ti_n_slots _ _ _ _ _ Hinv); reflexivity);
          try (rewrite Eth', (ti_threads _ _ _ _ _ Hinv); reflexivity);
          try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
        * intros k0 Hk0; unfold pass_barrier; destruct (Nat.eqb_spec k0 k) as [->|Hne0].
          -- rewrite (ti_progs_prod _ _ _ _ _ Hinv k Hk), Hpk_bar.
             rewrite (proj2 (nat_in_list_true_iff (tr_prod k) (tr_cta_roles k)) ltac:(unfold tr_cta_roles, tr_prod; cbn; auto)).
             unfold prod_pc_acts; rewrite Hcl; cbn; reflexivity.
          -- assert (Hni : nat_in_list (tr_prod k0) (tr_cta_roles k) = false)
               by (destruct (nat_in_list _ _) eqn:E; [apply nat_in_list_true_iff in E; unfold tr_cta_roles, tr_prod, tr_role, tr_n_roles_cta in E; cbn in E; lia | reflexivity]).
             rewrite Hni; apply (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
        * intros k0 c0 Hk0 Hc0; unfold pass_barrier; destruct (Nat.eqb_spec k0 k) as [->|Hne0].
          -- rewrite (ti_progs_cons _ _ _ _ _ Hinv k c0 Hk Hc0), (Hck_bar c0 Hc0).
             rewrite (proj2 (nat_in_list_true_iff (tr_role k c0) (tr_cta_roles k)) ltac:(unfold tr_cta_roles; destruct c0 as [|[|?]]; cbn; auto; lia)).
             unfold cons_pc_acts; rewrite Hcl; cbn; reflexivity.
          -- assert (Hni : nat_in_list (tr_role k0 c0) (tr_cta_roles k) = false)
               by (destruct (nat_in_list _ _) eqn:E; [apply nat_in_list_true_iff in E; unfold tr_cta_roles, tr_prod, tr_role, tr_n_roles_cta in E; cbn in E; lia | reflexivity]).
             rewrite Hni; apply (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0).
        * intros r1 Hr1; unfold pass_barrier; rewrite (ti_progs_oob _ _ _ _ _ Hinv r1 Hr1); destruct (nat_in_list _ _); reflexivity.
        * intros k0 Hk0; destruct (Nat.eqb_spec k0 k) as [->|]; [exact Hcl | apply (ti_ppc_wf _ _ _ _ _ Hinv k0 Hk0)].
        * intros k0 c0 Hk0 Hc0; destruct (Nat.eqb_spec k0 k) as [->|]; [exact Hcl | apply (ti_cpc_wf _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
        * intros _. split_and.
          -- intros k0 Hk0; destruct (Nat.eqb_spec k0 k) as [->|]; [reflexivity | apply Hpi; exact Hk0].
          -- intros k0 c0 Hk0 Hc0; destruct (Nat.eqb_spec k0 k) as [->|]; [reflexivity | apply Hci; assumption].
          -- rewrite Esl'; exact Hsl0.
          -- rewrite Eunf'; exact Hunf0.
          -- intros q Hq; destruct (Hst'_meta q) as (Q1 & Q2 & Q3 & Q4 & Q5 & _); rewrite Q1, Q2, Q3, Q4, Q5; exact (Hq0 q Hq).
          -- intros k0 r1 Hk0 Hr1; rewrite Emb'.
             destruct (Nat.eqb_spec k0 k) as [->|Hne0].
             ++ pose proof (Hmb0 k r1 Hk0 Hr1) as [Hf1 He1]; rewrite Hpk_bar in Hf1, He1; cbn in Hf1, He1 |- *.
                destruct Hf1 as (vc1 & Ef1 & Hvc1 & _); destruct He1 as (vc2 & Ee1 & Hvc2 & _).
                assert (Hinp : In (tr_prod k) (tr_cta_roles k)) by (unfold tr_cta_roles, tr_prod; cbn; right; right; left; reflexivity).
                assert (Hinc : forall c0, c0 < 2 -> In (tr_role k c0) (tr_cta_roles k))
                  by (intros c0 Hc0; unfold tr_cta_roles; destruct c0 as [|[|?]]; cbn; auto; lia).
                split.
                ** exists vc1; split_and; [exact Ef1 | eapply Nat.le_trans; [exact Hvc1 | pose proof (bar_sync_vc_mono stB (tr_cta_roles k) (tr_prod k) (tr_prod k) Hinp) as Hm; fold st' in Hm; rewrite Bro in Hm; exact Hm] |].
                   intros c0 Hc0 _; eapply Nat.le_trans; [exact Hvc1 | pose proof (bar_sync_vc_ge stB (tr_cta_roles k) (tr_role k c0) (tr_prod k) (Hinc c0 Hc0) Hinp) as Hg; fold st' in Hg; rewrite Bro in Hg; exact Hg].
                ** exists vc2; split_and; [exact Ee1 | eapply Nat.le_trans; [exact Hvc2 | pose proof (bar_sync_vc_mono stB (tr_cta_roles k) (tr_prod k) (tr_prod k) Hinp) as Hm; fold st' in Hm; rewrite Bro in Hm; exact Hm] |].
                   intros c0 Hc0 _; eapply Nat.le_trans; [exact Hvc2 | pose proof (bar_sync_vc_ge stB (tr_cta_roles k) (tr_role k c0) (tr_prod k) (Hinc c0 Hc0) Hinp) as Hg; fold st' in Hg; rewrite Bro in Hg; exact Hg].
             ++ assert (Hni_p : ~ In (tr_prod k0) (tr_cta_roles k)) by (unfold tr_cta_roles, tr_prod, tr_role, tr_n_roles_cta; cbn; lia).
                assert (Hni_c : forall c0, c0 < 2 -> ~ In (tr_role k0 c0) (tr_cta_roles k)) by (intros c0 Hc0; unfold tr_cta_roles, tr_prod, tr_role, tr_n_roles_cta; cbn; lia).
                pose proof (bar_sync_vc_outside stB (tr_cta_roles k) (tr_prod k0) Hni_p) as Hvp; rewrite Bro in Hvp; change (bar_sync_apply stB (tr_cta_roles k)) with st' in Hvp.
                destruct (Hmb0 k0 r1 Hk0 Hr1) as [Hf1 He1]; split.
                ** destruct (tpp_init_done (ppc k0) r1 false); [destruct Hf1 as (vc & E1 & E2 & E3); exists vc; rewrite Hvp; split_and; [exact E1 | exact E2 | intros c0 Hc0 Hp0; pose proof (bar_sync_vc_outside stB (tr_cta_roles k) (tr_role k0 c0) (Hni_c c0 Hc0)) as Hvc0; rewrite Bro in Hvc0; change (bar_sync_apply stB (tr_cta_roles k)) with st' in Hvc0; rewrite Hvc0; exact (E3 c0 Hc0 Hp0)] | exact Hf1].
                ** destruct (tpp_init_done (ppc k0) r1 true); [destruct He1 as (vc & E1 & E2 & E3); exists vc; rewrite Hvp; split_and; [exact E1 | exact E2 | intros c0 Hc0 Hp0; pose proof (bar_sync_vc_outside stB (tr_cta_roles k) (tr_role k0 c0) (Hni_c c0 Hc0)) as Hvc0; rewrite Bro in Hvc0; change (bar_sync_apply stB (tr_cta_roles k)) with st' in Hvc0; rewrite Hvc0; exact (E3 c0 Hc0 Hp0)] | exact He1].
          -- rewrite Emb'; exact Hnone0.
          -- intros k0 Hk0; destruct (Nat.eqb_spec k0 k) as [->|]; [split; [intros _; exact Hcl | intros c0 Hc0; reflexivity] | exact (Hpast0 k0 Hk0)].
          -- intros b0; rewrite Ebar'.
             unfold stB; rewrite bar_bind_bars.
             destruct (Nat.eqb_spec b0 (tr_bar0_id k)) as [->|].
             ++ destruct (Hbar0 (tr_bar0_id k)) as [Hn | (k' & Hk' & Eb & Hs')].
                ** rewrite Hn; right; exists k; split_and; [exact Hk | reflexivity | reflexivity].
                ** rewrite Hs'; unfold tr_bar0_id in Eb; apply tr_bar_inj in Eb; [|unfold tr_n_bars_cta; lia|unfold tr_n_bars_cta; lia]; destruct Eb as [-> _]; right; exists k'; split_and; [exact Hk' | reflexivity | reflexivity].
             ++ exact (Hbar0 b0).
      + (* 1-CTA: transition Phase 0 -> Phase 1 *)
        assert (Hk0 : k = 0) by (unfold NC, tr_n_ctas in Hk; rewrite Hcl in Hk; lia); subst k.
        apply (tr_phase0_bar0_to_phase1_one_cta st p ppc cpc Hcl Hinv Hpk_bar (Hck_bar 0 ltac:(lia)) (Hck_bar 1 ltac:(lia))).
    - (* ClusterSync in phase 0 *)
      assert (Hr0_ex : exists r0, In r0 ps) by (destruct ps as [|r0 ?]; [contradiction | exists r0; left; reflexivity]).
      destruct Hr0_ex as [r0 Hin0].
      destruct (Hps r0 Hin0) as (rest0 & Epr0).
      assert (Hr0_lt : r0 < NC * tr_n_roles_cta).
      { destruct (Nat.lt_ge_cases r0 (NC * tr_n_roles_cta)); [assumption | rewrite (ti_progs_oob _ _ _ _ _ Hinv r0 ltac:(lia)) in Epr0; discriminate]. }
      assert (Hcl_cs : tr_clustered tp = true /\ ps = PtxClusterWf.all_roles L /\ n = cl_T L).
      { destruct (tr_role_decomp r0 Hr0_lt) as [(k & Hk & ->) | (k & c & Hk & Hc & ->)].
        - specialize (Hpi k Hk); specialize (Hph k Hk); pose proof (ti_ppc_wf _ _ _ _ _ Hinv k Hk) as Hw.
          rewrite (ti_progs_prod _ _ _ _ _ Hinv k Hk) in Epr0.
          destruct (ppc k) as [l | r is_empty | | | | | | | | |] eqn:Epk; cbn in Hpi, Hph, Hw; try discriminate;
            [destruct l as [|a0 rem]; [contradiction | cbn in Epr0; injection Epr0 as Ea _; apply andb_prop in Hw as [Hsc _]; rewrite Ea in Hsc; discriminate]
            |destruct is_empty; cbn [prod_pc_acts app] in Epr0; discriminate
            |cbn [prod_pc_acts] in Epr0; unfold csync in Epr0; injection Epr0 as <- <- _; split_and; [exact Hw | reflexivity | reflexivity]].
        - specialize (Hci k c Hk Hc); specialize (Hch k c Hk Hc); pose proof (ti_cpc_wf _ _ _ _ _ Hinv k c Hk Hc) as Hw.
          rewrite (ti_progs_cons _ _ _ _ _ Hinv k c Hk Hc) in Epr0.
          destruct (cpc k c) as [l | | | | | | | | | | | |] eqn:Eck; cbn in Hci, Hch, Hw; try discriminate;
            [destruct l as [|a0 rem]; [contradiction | cbn in Epr0; injection Epr0 as Ea _; apply andb_prop in Hw as [Hsc _]; rewrite Ea in Hsc; discriminate]
            |cbn [cons_pc_acts] in Epr0; unfold csync in Epr0; injection Epr0 as <- <- _; split_and; [exact Hw | reflexivity | reflexivity]]. }
      destruct Hcl_cs as (Hcl & -> & ->).
      assert (HNC : NC = 2) by (unfold NC, tr_n_ctas; rewrite Hcl; reflexivity).
      assert (Hpc : forall k, k < 2 -> ppc k = TPPCSync0).
      { intros k Hk. destruct (Hps (tr_prod k) ltac:(unfold PtxClusterWf.all_roles, L, tr_layout; cbn; unfold tr_prod, tr_role, tr_n_roles_cta; lia)) as (rest & Ep).
        rewrite (ti_progs_prod _ _ _ _ _ Hinv k ltac:(lia)) in Ep.
        specialize (Hpi k ltac:(lia)); specialize (Hph k ltac:(lia)); pose proof (ti_ppc_wf _ _ _ _ _ Hinv k ltac:(lia)) as Hw.
        destruct (ppc k) as [l | r is_empty | | | | | | | | |] eqn:Epk; cbn in Hpi, Hph, Hw; try discriminate;
          [destruct l as [|a0 rem]; [contradiction | cbn in Ep; injection Ep as Ea _; apply andb_prop in Hw as [Hsc _]; rewrite Ea in Hsc; discriminate]
          |destruct is_empty; cbn [prod_pc_acts app] in Ep; discriminate | reflexivity]. }
      assert (Hcc : forall k c, k < 2 -> c < 2 -> cpc k c = TCPCSync0).
      { intros k c Hk Hc. destruct (Hps (tr_role k c) ltac:(unfold PtxClusterWf.all_roles, L, tr_layout; cbn; unfold tr_role, tr_n_roles_cta; lia)) as (rest & Ep).
        rewrite (ti_progs_cons _ _ _ _ _ Hinv k c ltac:(lia) Hc) in Ep.
        specialize (Hci k c ltac:(lia) Hc); specialize (Hch k c ltac:(lia) Hc); pose proof (ti_cpc_wf _ _ _ _ _ Hinv k c ltac:(lia) Hc) as Hw.
        destruct (cpc k c) as [l | | | | | | | | | | | |] eqn:Eck; cbn in Hci, Hch, Hw; try discriminate;
          [destruct l as [|a0 rem]; [contradiction | cbn in Ep; injection Ep as Ea _; apply andb_prop in Hw as [Hsc _]; rewrite Ea in Hsc; discriminate]
          | reflexivity]. }
      assert (Hwf_cs : act_wf st (csync L) = true)
        by (apply tr_csync_wf; [exact Hcl | exact (ti_n_roles _ _ _ _ _ Hinv) | exact (ti_n_slots _ _ _ _ _ Hinv) | exact (ti_threads _ _ _ _ _ Hinv)]).
      assert (Htq : tma_quiet st = true).
      { apply tr_tma_quiet_from_zero; [|exact Hnone0].
        intros k r Hk Hr; split; intros mb Em; pose proof (tr_phase0_no_tma _ _ _ _ Hinv _ _ Em) as Hz;
          destruct (Hmb0 k r Hk Hr) as [Hf He]; rewrite (Hpc k ltac:(lia)) in Hf, He; cbn in Hf, He;
          [destruct Hf as (vc & Ef & _); rewrite Ef in Em; injection Em as <-; reflexivity
          |destruct He as (vc & Ee & _); rewrite Ee in Em; injection Em as <-; reflexivity]. }
      assert (Hs1 : epoch_step st (csync L) = Some (bar_sync_apply st (PtxClusterWf.all_roles L))).
      { rewrite epoch_step_unfold_wf by exact Hwf_cs; unfold csync; cbn [epoch_step_core].
        unfold PtxClusterWf.all_roles, L, tr_layout; cbn [cl_n seq]; fold (PtxClusterWf.all_roles L); rewrite Htq; reflexivity. }
      destruct (epoch_step_outcome_of_some _ _ _ Hs1) as [Hne Huniq].
      split; [exact Hne | intros st1 Hs1'; rewrite (Huniq st1 Hs1')].
      apply (tr_phase0_csync_to_phase1_cluster st p ppc cpc Hcl Hinv Hpc Hcc).
    - (* TmaComplete in phase 0: impossible *)
      pose proof (tr_phase0_no_tma _ _ _ _ Hinv m mb Em); lia.
  Qed.

  (** ** 9. Phase 1 Helpers, TMA Completion, and Producer Preservation *)

  Lemma tpp_counters_order : forall pc r,
    tpp_leg_peerB pc r <= tpp_leg_ownB pc r /\
    tpp_leg_ownB pc r <= tpp_leg_rawA pc r /\
    tpp_leg_rawA pc r <= tpp_exp pc r /\
    tpp_exp pc r <= tpp_started pc r.
  Proof.
    intros pc r.
    unfold tpp_leg_peerB, tpp_leg_ownB, tpp_leg_rawA, tpp_exp, tpp_started.
    destruct pc as [| | | | | | g sub | | | |]; cbn; try (rewrite !andb_false_r; lia).
    destruct sub; cbn; destruct (g mod SR =? r); cbn; lia.
  Qed.

  Lemma cpc_counters_order : forall pc r,
    r < SR ->
    c_arrR pc r <= c_arrL pc r /\
    c_arrL pc r <= c_fenced pc r /\
    c_fenced pc r <= c_entered pc r.
  Proof.
    intros pc r Hr.
    pose proof (tr_HSR tp Hwf).
    destruct pc as [| | | | | t ck sub | | | | | | |]; cbn; try lia.
    assert (Hle : rev_of SR (t * C + ck) r <= rev_of SR (S (t * C + ck)) r).
    { rewrite rev_of_succ; [destruct (r =? (t * C + ck) mod SR); lia | unfold SR; exact (tr_HSR tp Hwf) | exact Hr]. }
    destruct sub; lia.
  Qed.

  Lemma cons_reading_raw_lt : forall pc r,
    r < SR ->
    cons_reading_raw pc r = true ->
    c_fenced pc r < c_entered pc r.
  Proof.
    intros pc r Hr Hrr.
    destruct pc as [| | | | | t ck sub | | | | | | |]; cbn in Hrr; try discriminate.
    destruct sub; try discriminate;
      (apply Nat.eqb_eq in Hrr; cbn; rewrite rev_of_succ; [rewrite Hrr, Nat.eqb_refl; lia | unfold SR; exact (tr_HSR tp Hwf) | exact Hr]).
  Qed.

  Lemma tr_raw_stage_slots_disj : forall r1 r2 x,
    r1 < SR -> r2 < SR ->
    In x (tr_raw_stage_slots tp r1) -> In x (tr_raw_stage_slots tp r2) ->
    r1 = r2.
  Proof.
    intros r1 r2 x Hr1 Hr2 H1 H2.
    unfold tr_raw_stage_slots, tr_rawA_loc, tr_rawB0_loc, tr_rawB1_loc in H1, H2.
    case_eq (tr_clustered tp); intros Hcl; rewrite Hcl in H1, H2; cbn in H1, H2;
      unfold SR in *; intuition lia.
  Qed.

  Lemma tr_raw_slot_bounds : forall r x,
    r < SR -> In x (tr_raw_stage_slots tp r) -> x < 3 * SR.
  Proof.
    intros r x Hr Hx. unfold tr_raw_stage_slots, tr_rawA_loc, tr_rawB0_loc, tr_rawB1_loc in Hx.
    case_eq (tr_clustered tp); intros Hcl; rewrite Hcl in Hx; cbn in Hx; unfold SR in *; intuition lia.
  Qed.

  Lemma tr_op_slot_bounds : forall c s (isB : bool),
    c < 2 -> s < OP ->
    let ls := if isB then tr_opB_loc tp c s else tr_opA_loc tp c s in
    3 * SR <= ls /\ ls < 3 * SR + 4 * OP.
  Proof.
    intros c s isB Hc Hs; cbv zeta; unfold tr_opA_loc, tr_opB_loc, tr_opA0_loc, tr_opA1_loc, tr_opB0_loc, tr_opB1_loc, tr_op_base, SR, OP in *; destruct isB; destruct c as [|[|?]]; cbn [Nat.eqb]; lia.
  Qed.

  Lemma tr_vote_slot_bounds : forall c p_par (isB : bool),
    c < 2 -> p_par < 2 ->
    let ls := if isB then tr_voteB_loc tp c p_par else tr_voteA_loc tp c p_par in
    3 * SR + 4 * OP <= ls /\ ls < 3 * SR + 4 * OP + 8.
  Proof.
    intros c p_par isB Hc Hp; cbv zeta; unfold tr_voteA_loc, tr_voteB_loc, tr_voteA0_loc, tr_voteB0_loc, tr_voteA1_loc, tr_voteB1_loc, tr_vote_base, SR, OP in *;
      destruct isB; destruct c as [|[|?]]; cbn [Nat.eqb]; lia.
  Qed.

  Lemma tr_bulk_slot_bounds : forall c,
    c < 2 ->
    3 * SR + 4 * OP + 8 <= tr_bulk_loc tp c /\ tr_bulk_loc tp c < S_.
  Proof.
    intros c Hc; unfold tr_bulk_loc, tr_bulk_base, S_, tr_S, SR, OP in *; lia.
  Qed.

  Lemma tr_raw_slot_lt_S : forall r x,
    r < SR -> In x (tr_raw_stage_slots tp r) -> x < S_.
  Proof.
    intros r x Hr Hx; pose proof (tr_raw_slot_bounds r x Hr Hx); unfold S_, tr_S, SR, OP in *; lia.
  Qed.

  Lemma tr_op_slot_lt_S : forall c s (isB : bool),
    c < 2 -> s < OP -> (if isB then tr_opB_loc tp c s else tr_opA_loc tp c s) < S_.
  Proof.
    intros c s isB Hc Hs; pose proof (tr_op_slot_bounds c s isB Hc Hs) as Hb; cbv zeta in Hb; unfold S_, tr_S, SR, OP in *; destruct isB; lia.
  Qed.

  Lemma tr_vote_slot_lt_S : forall c p_par (isB : bool),
    c < 2 -> p_par < 2 -> (if isB then tr_voteB_loc tp c p_par else tr_voteA_loc tp c p_par) < S_.
  Proof.
    intros c p_par isB Hc Hp; pose proof (tr_vote_slot_bounds c p_par isB Hc Hp) as Hb; cbv zeta in Hb; unfold S_, tr_S, SR, OP in *; destruct isB; lia.
  Qed.

  Lemma tr_op_slot_inj : forall c1 s1 (isB1 : bool) c2 s2 (isB2 : bool),
    c1 < 2 -> s1 < OP -> c2 < 2 -> s2 < OP ->
    (if isB1 then tr_opB_loc tp c1 s1 else tr_opA_loc tp c1 s1) =
    (if isB2 then tr_opB_loc tp c2 s2 else tr_opA_loc tp c2 s2) ->
    c1 = c2 /\ s1 = s2 /\ isB1 = isB2.
  Proof.
    intros c1 s1 isB1 c2 s2 isB2 Hc1 Hs1 Hc2 Hs2 Heq.
    unfold tr_opA_loc, tr_opB_loc, tr_opA0_loc, tr_opA1_loc, tr_opB0_loc, tr_opB1_loc, tr_op_base, SR, OP in *.
    destruct isB1, isB2; destruct c1 as [|[|?]], c2 as [|[|?]]; cbn [Nat.eqb] in *; try lia; repeat split; lia.
  Qed.

  Lemma tr_vote_slot_inj : forall c1 p1 (isB1 : bool) c2 p2 (isB2 : bool),
    c1 < 2 -> p1 < 2 -> c2 < 2 -> p2 < 2 ->
    (if isB1 then tr_voteB_loc tp c1 p1 else tr_voteA_loc tp c1 p1) =
    (if isB2 then tr_voteB_loc tp c2 p2 else tr_voteA_loc tp c2 p2) ->
    c1 = c2 /\ p1 = p2 /\ isB1 = isB2.
  Proof.
    intros c1 p1 isB1 c2 p2 isB2 Hc1 Hp1 Hc2 Hp2 Heq.
    unfold tr_voteA_loc, tr_voteB_loc, tr_voteA0_loc, tr_voteB0_loc, tr_voteA1_loc, tr_voteB1_loc, tr_vote_base, SR, OP in *.
    destruct isB1, isB2; destruct c1 as [|[|?]], c2 as [|[|?]]; cbn [Nat.eqb] in *; try lia; repeat split; lia.
  Qed.

  Lemma tr_raw_leg_eq_rawA : forall ppc k r,
    raw_leg_of ppc k r (tr_rawA_loc tp r) = tpp_leg_rawA (ppc k) r.
  Proof. intros; unfold raw_leg_of; rewrite Nat.eqb_refl; reflexivity. Qed.

  Lemma tr_raw_leg_eq_ownB : forall ppc k r,
    r < SR ->
    raw_leg_of ppc k r (if tr_clustered tp then tr_rawB_of_loc tp k r else tr_rawB0_loc tp r) =
    tpp_leg_ownB (ppc k) r.
  Proof.
    intros ppc k r Hr; unfold raw_leg_of, tr_rawA_loc, tr_rawB_of_loc, tr_rawB0_loc, tr_rawB1_loc.
    pose proof (tr_HSR tp Hwf).
    case_eq (tr_clustered tp); intros Hcl.
    - destruct (k =? 0);
        [destruct (Nat.eqb_spec (tr_SR tp + r) r); [lia | rewrite Nat.eqb_refl; reflexivity]
        |destruct (Nat.eqb_spec (2 * tr_SR tp + r) r); [lia | rewrite Nat.eqb_refl; reflexivity]].
    - destruct (Nat.eqb_spec (tr_SR tp + r) r); [lia | reflexivity].
  Qed.

  Lemma tr_raw_leg_eq_peerB : forall ppc k r,
    tr_clustered tp = true -> k < 2 -> r < SR ->
    raw_leg_of ppc (1 - k) r (tr_rawB_of_loc tp k r) = tpp_leg_peerB (ppc k) r.
  Proof.
    intros ppc k r Hcl Hk Hr; unfold raw_leg_of, tr_rawA_loc, tr_rawB_of_loc, tr_rawB0_loc, tr_rawB1_loc.
    pose proof (tr_HSR tp Hwf). rewrite Hcl.
    destruct k as [|[|?]]; [| |lia]; cbn [Nat.sub Nat.eqb].
    - destruct (Nat.eqb_spec (tr_SR tp + r) r); [lia|].
      destruct (Nat.eqb_spec (tr_SR tp + r) (2 * tr_SR tp + r)); [lia | reflexivity].
    - destruct (Nat.eqb_spec (2 * tr_SR tp + r) r); [lia|].
      destruct (Nat.eqb_spec (2 * tr_SR tp + r) (tr_SR tp + r)); [lia | reflexivity].
  Qed.

  (** Helper: Phase 1 scalar action step on Producer [k]. *)
  Lemma tr_inv_p1_scalar_prod : forall st p ppc cpc k a rest pc',
    tr_inv_body st p ppc cpc 1 -> k < NC ->
    p (tr_prod k) = a :: rest -> is_sc_r (tr_prod k) a = true ->
    prod_pc_acts k pc' = rest ->
    ppc_wf k pc' ->
    tpp_in_init pc' = false ->
    (tr_clustered tp = true -> pc' <> TPPDone) ->
    (forall r, r < SR -> tpp_started pc' r = tpp_started (ppc k) r) ->
    (forall r, r < SR -> tpp_exp pc' r = tpp_exp (ppc k) r) ->
    (forall r, r < SR -> tpp_leg_rawA pc' r = tpp_leg_rawA (ppc k) r) ->
    (forall r, r < SR -> tpp_leg_ownB pc' r = tpp_leg_ownB (ppc k) r) ->
    (forall r, r < SR -> tpp_leg_peerB pc' r = tpp_leg_peerB (ppc k) r) ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> tr_inv st' (set_prog p (tr_prod k) rest)).
  Proof.
    intros st p ppc cpc k a rest pc' Hinv Hk Epr Hsc Hacts Hwf' Hini Hnd Hst Hexp Hra Hob Hpb.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    assert (Hr_lt : tr_prod k < NC * tr_n_roles_cta) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia).
    assert (Hwf_a : act_wf st a = true).
    { unfold is_sc_r in Hsc; destruct a; try discriminate; apply Nat.eqb_eq in Hsc; subst;
      apply (tr_act_wf_simple tp st _ (ti_n_roles _ _ _ _ _ Hinv) (ti_n_slots _ _ _ _ _ Hinv) (ti_threads _ _ _ _ _ Hinv)); exact Hr_lt. }
    assert (Hstep : exists st1, epoch_step st a = Some st1 /\
      es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\ es_role_threads st1 = es_role_threads st /\
      es_slots st1 = es_slots st /\ es_mbars st1 = es_mbars st /\ es_bars st1 = es_bars st /\
      es_syncs st1 = es_syncs st /\ es_unfenced st1 = es_unfenced st /\
      (forall q, q <> tr_prod k -> es_roles st1 q = es_roles st q) /\
      (rs_vc (es_roles st1 (tr_prod k)) = rs_vc (es_roles st (tr_prod k)) /\
       rs_wgmma_queue (es_roles st1 (tr_prod k)) = rs_wgmma_queue (es_roles st (tr_prod k)) /\
       rs_wgmma_pending_smem (es_roles st1 (tr_prod k)) = rs_wgmma_pending_smem (es_roles st (tr_prod k)) /\
       rs_wgmma_pending_regs (es_roles st1 (tr_prod k)) = rs_wgmma_pending_regs (es_roles st (tr_prod k)) /\
       rs_bulk_queue (es_roles st1 (tr_prod k)) = rs_bulk_queue (es_roles st (tr_prod k)) /\
       rs_bulk_pending (es_roles st1 (tr_prod k)) = rs_bulk_pending (es_roles st (tr_prod k)))).
    { unfold is_sc_r in Hsc; destruct a; try discriminate; apply Nat.eqb_eq in Hsc; subst;
      destruct (Q11 k Hk) as (Z1 & _ & Z3 & _);
      rewrite epoch_step_unfold_wf by exact Hwf_a; cbn; rewrite (reg_in_flight_nil _ _ Z3 Z1).
      - exists st; split_and; try reflexivity; auto.
      - eexists; split; [reflexivity | split_and; try reflexivity; [intros q Hq; cbn; rewrite (proj2 (Nat.eqb_neq q (tr_prod k)) Hq); reflexivity | cbn; rewrite Nat.eqb_refl; reflexivity | cbn; rewrite Nat.eqb_refl; reflexivity | cbn; rewrite Nat.eqb_refl; reflexivity | cbn; rewrite Nat.eqb_refl; reflexivity | cbn; rewrite Nat.eqb_refl; reflexivity | cbn; rewrite Nat.eqb_refl; reflexivity]]. }
    destruct Hstep as (st1 & Hs1 & En & Es & Eth & Esl & Emb & Eba & Esyn & Eunf & Hro & (Hv & Hq1 & Hq2 & Hq3 & Hq4 & Hq5)).
    destruct (epoch_step_outcome_of_some _ _ _ Hs1) as [Hne Huniq].
    split; [exact Hne | intros st' Hs'; rewrite (Huniq st' Hs')].
    assert (Hvc_all : forall q, rs_vc (es_roles st1 q) = rs_vc (es_roles st q))
      by (intros q; destruct (Nat.eq_dec q (tr_prod k)) as [->|Hnq]; [exact Hv | rewrite Hro by exact Hnq; reflexivity]).
    assert (Hwg_all : forall q, wgq_of (es_roles st1 q) = wgq_of (es_roles st q))
      by (intros q; destruct (Nat.eq_dec q (tr_prod k)) as [->|Hnq]; [unfold wgq_of; rewrite Hq1, Hq2; reflexivity | rewrite Hro by exact Hnq; reflexivity]).
    exists (upd ppc k pc'), cpc, 1.
    constructor; try (rewrite En; exact (ti_n_roles _ _ _ _ _ Hinv)); try (rewrite Es; exact (ti_n_slots _ _ _ _ _ Hinv));
      try (rewrite Eth; exact (ti_threads _ _ _ _ _ Hinv)); try exact (ti_cpc_wf _ _ _ _ _ Hinv); try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
    - intros k0 Hk0; unfold set_prog, upd; destruct (Nat.eqb_spec k0 k) as [->|Hne0];
        [rewrite Nat.eqb_refl; symmetry; exact Hacts
        |rewrite (proj2 (Nat.eqb_neq (tr_prod k0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)); apply (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0)].
    - intros k0 c0 Hk0 Hc0; unfold set_prog;
        rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia));
        apply (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0).
    - intros r0 Hr0; unfold set_prog;
        rewrite (proj2 (Nat.eqb_neq r0 (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta in *; lia));
        apply (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
    - intros k0 Hk0; unfold upd; destruct (Nat.eqb_spec k0 k) as [->|]; [exact Hwf' | apply (ti_ppc_wf _ _ _ _ _ Hinv k0 Hk0)].
    - intros _. split_and; try exact Q2; try exact Q3; try (rewrite Emb; exact Q4); try (rewrite Eunf; exact Q7); try (rewrite Eba; exact Q13).
      + intros k0 Hk0; unfold upd; destruct (Nat.eqb_spec k0 k) as [->|]; [split; [exact Hini | exact Hnd] | apply Q1; exact Hk0].
      + intros k0 r Hk0 Hr; rewrite Emb, Esl.
        destruct (Q5 k0 r Hk0 Hr) as (mb & Emb0 & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15).
        assert (Hst0 : tpp_started (upd ppc k pc' k0) r = tpp_started (ppc k0) r)
          by (unfold upd; destruct (Nat.eqb_spec k0 k) as [->|]; [apply Hst; exact Hr | reflexivity]).
        exists mb; split; [exact Emb0 | cbv zeta; rewrite Hst0; split_and; try assumption].
        * intros q Hq; rewrite Hvc_all; exact (R6 q Hq).
        * intros p' cvc Hp' Hcvc; destruct (R15 p' cvc Hp' Hcvc) as (A1 & A2 & A3); split_and; [intros H1 H2 q; rewrite Hvc_all; exact (A1 H1 H2 q) | exact A2 | exact A3].
      + intros k0 r Hk0 Hr; rewrite Emb.
        destruct (Q6 k0 r Hk0 Hr) as (mb & Emb0 & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18).
        assert (He0 : tpp_exp (upd ppc k pc' k0) r = tpp_exp (ppc k0) r) by (unfold upd; destruct (Nat.eqb_spec k0 k) as [->|]; [apply Hexp; exact Hr | reflexivity]).
        assert (Hra0 : tpp_leg_rawA (upd ppc k pc' k0) r = tpp_leg_rawA (ppc k0) r) by (unfold upd; destruct (Nat.eqb_spec k0 k) as [->|]; [apply Hra; exact Hr | reflexivity]).
        assert (Hob0 : tpp_leg_ownB (upd ppc k pc' k0) r = tpp_leg_ownB (ppc k0) r) by (unfold upd; destruct (Nat.eqb_spec k0 k) as [->|]; [apply Hob; exact Hr | reflexivity]).
        assert (Hpb0 : tpp_leg_peerB (upd ppc k pc' (1 - k0)) r = tpp_leg_peerB (ppc (1 - k0)) r) by (unfold upd; destruct (Nat.eqb_spec (1 - k0) k) as [->|]; [apply Hpb; exact Hr | reflexivity]).
        exists mb; split; [exact Emb0 | cbv zeta; rewrite He0, Hra0, Hob0, Hpb0; split_and; try assumption].
        intros q Hq; rewrite Hvc_all; exact (R3 q Hq).
      + intros k0 r x Hk0 Hr Hx; cbv zeta; rewrite Esl, Emb.
        assert (Hsf : slot_store_fenced st1 (tr_slot tp k0 x) = slot_store_fenced st (tr_slot tp k0 x))
          by (unfold slot_store_fenced, role_env; rewrite Esl, En; reflexivity).
        assert (Hlc : raw_leg_of (upd ppc k pc') k0 r x = raw_leg_of ppc k0 r x).
        { unfold raw_leg_of, upd; destruct (x =? tr_rawA_loc tp r); [destruct (Nat.eqb_spec k0 k) as [->|]; [apply Hra; exact Hr | reflexivity] | case (tr_clustered tp); [destruct (x =? tr_rawB_of_loc tp k0 r); [destruct (Nat.eqb_spec k0 k) as [->|]; [apply Hob; exact Hr | reflexivity] | destruct (Nat.eqb_spec (1 - k0) k) as [->|]; [apply Hpb; exact Hr | reflexivity]] | destruct (Nat.eqb_spec k0 k) as [->|]; [apply Hob; exact Hr | reflexivity]]]. }
        destruct (Q8 k0 r x Hk0 Hr Hx) as [Hs0 Hmb0]; rewrite Hsf, Hlc; split; [exact Hs0|].
        intros mb Em; cbv zeta; destruct (Hmb0 mb Em) as [A1 A2]; split; [intros Hlc0; destruct (A1 Hlc0) as (B1 & B2 & B3); split_and; [exact B1 | exact B2 | intros e He; rewrite Hvc_all; exact (B3 e He)] | intro Hlc0; destruct (A2 Hlc0) as [A2a A2b]; split; [exact A2a|]].
        intros p' Ep'; destruct (A2b p' Ep') as (B1 & B2 & (e & B3a & B3b & B3c) & B4); split_and; [exact B1 | exact B2 | exists e; rewrite Hvc_all; split_and; assumption | intros rr re Hin; rewrite Hvc_all; exact (B4 rr re Hin)].
      + intros k0 c0 s isB Hk0 Hc0 Hs; cbv zeta; rewrite Esl.
        destruct (Q9 k0 c0 s isB Hk0 Hc0 Hs) as (A1 & A2 & A3 & A4 & A5 & A6); split_and; try exact A3.
        * eapply owner_eq_wgmma_ext; [intros q _; rewrite Hwg_all; reflexivity | exact A1].
        * intros wr we Hw; rewrite Hvc_all; exact (A2 wr we Hw).
        * intros Hjw; destruct (A4 Hjw) as [(we & Ew & Hle) Hp]; split; [exists we; rewrite Hvc_all; split; assumption | exact Hp].
        * intros Hjw; destruct (A5 Hjw) as [Hp Hw]; split; [exact Hp | intros we Ew; destruct (Hw we Ew) as [Hp2 Hle]; split; [exact Hp2 | intros c' Hc'; rewrite Hvc_all; exact (Hle c' Hc')]].
        * intros rr re Hin; destruct (A6 rr re Hin) as (c' & Hc' & Err & Hle & Hdisj); exists c'; rewrite Hvc_all; split_and; [exact Hc' | exact Err | exact Hle |].
          destruct Hdisj as [H1 | [H2 | H3]]; [left; exact H1 | right; left; exact H2 | right; right; intros c2 Hc2; rewrite Hvc_all; exact (H3 c2 Hc2)].
      + intros k0 c0 p_par isB Hk0 Hc0 Hpp; cbv zeta; rewrite Esl, Esyn; exact (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp).
      + intros k0 Hk0; cbv zeta; destruct (Nat.eq_dec k0 k) as [->|Hne0];
          [rewrite Hq1, Hq2, Hq3, Hq4, Hq5; exact (Q11 k Hk0) | rewrite Hro by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact (Q11 k0 Hk0)].
      + intros k0 c0 Hk0 Hc0; cbv zeta; rewrite Esl, Emb, Hro by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact (Q12 k0 c0 Hk0 Hc0).
  Qed.

  (** Helper: Phase 1 scalar action step on Consumer [(k, c)].
      Handles BOTH [is_sc_r] (when WGMMA queue+pending empty) AND [is_scx_r (tr_AR tp)] (always). *)
  Lemma tr_inv_p1_scalar_cons : forall st p ppc cpc k c a rest pc',
    tr_inv_body st p ppc cpc 1 -> k < NC -> c < 2 ->
    p (tr_role k c) = a :: rest ->
    ((is_sc_r (tr_role k c) a = true /\ cons_wgmma_queued (cpc k c) = [] /\ cons_wgmma_pending (cpc k c) = None) \/
     is_scx_r (tr_AR tp) (tr_role k c) a = true) ->
    cons_pc_acts k c pc' = rest ->
    cpc_wf k c pc' ->
    tcp_in_init pc' = false ->
    (tr_clustered tp = true -> pc' <> TCPDone) ->
    bar1_epoch pc' = bar1_epoch (cpc k c) ->
    (forall r, r < SR -> c_entered pc' r = c_entered (cpc k c) r) ->
    (forall r, r < SR -> c_fenced pc' r = c_fenced (cpc k c) r) ->
    (forall r, r < SR -> c_arrL pc' r = c_arrL (cpc k c) r) ->
    (forall r, r < SR -> c_arrR pc' r = c_arrR (cpc k c) r) ->
    (forall r, r < SR -> cons_reading_raw (cpc k c) r = true -> cons_reading_raw pc' r = true) ->
    cons_wgmma_queued pc' = cons_wgmma_queued (cpc k c) ->
    cons_wgmma_pending pc' = cons_wgmma_pending (cpc k c) ->
    (forall s, s < OP -> op_just_retired (cpc k c) s = true -> op_just_retired pc' s = true) ->
    (forall isB s, s < OP -> op_just_written pc' isB s = op_just_written (cpc k c) isB s) ->
    (forall s, s < OP -> op_fenced_since_write pc' s = op_fenced_since_write (cpc k c) s) ->
    (forall isB, c_g_written pc' isB = c_g_written (cpc k c) isB) ->
    (forall p_par isB, p_par < 2 -> vote_gen pc' p_par isB = vote_gen (cpc k c) p_par isB) ->
    (forall t' isB, vote_pre_bar1 pc' t' isB = vote_pre_bar1 (cpc k c) t' isB) ->
    cons_bulk_stage pc' = cons_bulk_stage (cpc k c) ->
    (forall t ck sub, pc' = TCPChunk t ck sub ->
      match sub with
      | TCCPre _ | TCCWait1 | TCCBar1Pre | TCCAfterW1 _ | TCCMbarWait => True
      | _ => exists sub0, cpc k c = TCPChunk t ck sub0 /\
               match sub0 with
               | TCCPre _ | TCCWait1 | TCCBar1Pre | TCCAfterW1 _ | TCCMbarWait => False
               | _ => True
               end
      end) ->
    (forall t ck rem, pc' = TCPChunk t ck (TCCWgIss rem) ->
      is_scx_r (tr_AR tp) (tr_role k c) a = true /\ exists rem0, cpc k c = TCPChunk t ck (TCCWgIss rem0)) ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> tr_inv st' (set_prog p (tr_role k c) rest)).
  Proof.
    intros st p ppc cpc k c a rest pc' Hinv Hk Hc Epr Hsc Hacts Hwf' Hini Hnd Hb1
      Hent Hfen HarL HarR Hrd Hwq Hwp Hjr Hjw Hfw Hgw Hvgen Hvpb Hbstk Hclk Hiss.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    destruct (Q12 k c Hk Hc) as (Cwq & Cwp & Cclk & Ciss & Cfen & Cbw & Cbr & Cbstk).
    assert (Hr_lt : tr_role k c < NC * tr_n_roles_cta) by (unfold tr_role, tr_n_roles_cta; lia).
    assert (Hwf_a : act_wf st a = true).
    { destruct Hsc as [(Hsc & _ & _) | Hsc];
        [unfold is_sc_r in Hsc; destruct a; try discriminate; apply Nat.eqb_eq in Hsc; subst
        |unfold is_scx_r in Hsc; destruct a; try discriminate; apply andb_prop in Hsc as [Hr _]; apply Nat.eqb_eq in Hr; subst];
        apply (tr_act_wf_simple tp st _ (ti_n_roles _ _ _ _ _ Hinv) (ti_n_slots _ _ _ _ _ Hinv) (ti_threads _ _ _ _ _ Hinv)); exact Hr_lt. }
    assert (Hrif : forall reg, a = ActScalarRegRead (tr_role k c) reg \/ a = ActScalarRegWrite (tr_role k c) reg ->
      reg_in_flight (es_roles st (tr_role k c)) reg = false).
    { intros reg Ha. destruct Hsc as [(_ & Hqn & Hpn) | Hscx].
      - rewrite Hqn in Cwq; inversion Cwq; rewrite Hpn in Cwp; destruct Cwp as [_ Hpr].
        apply reg_in_flight_nil; [exact Hpr | congruence].
      - destruct (reg_in_flight (es_roles st (tr_role k c)) reg) eqn:Erf; [exfalso | reflexivity].
        assert (Hpin : Forall (fun r0 => In r0 (pcr_AR wrp)) (rs_wgmma_pending_regs (es_roles st (tr_role k c)))).
        { destruct (cons_wgmma_pending (cpc k c)); [exact (proj2 Cwp) | rewrite (proj2 Cwp); constructor]. }
        assert (Hqin : Forall (fun grp => Forall (fun r0 => In r0 (pcr_AR wrp)) (wg_regs grp)) (rs_wgmma_queue (es_roles st (tr_role k c)))).
        { clear -Cwq; induction Cwq; [constructor | constructor; [exact (proj2 H) | exact IHCwq]]. }
        pose proof (reg_in_flight_AR wrp _ _ Hpin Hqin Erf) as Hin.
        cbn [pcr_AR wrp tr_wgmma_rp] in Hin.
        destruct Ha as [-> | ->]; unfold is_scx_r in Hscx; apply andb_prop in Hscx as [_ Hni];
          apply negb_true_iff in Hni; rewrite (proj2 (nat_in_list_true_iff _ _) Hin) in Hni; discriminate. }
    assert (Hstep : exists st1, epoch_step st a = Some st1 /\
      es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\ es_role_threads st1 = es_role_threads st /\
      es_slots st1 = es_slots st /\ es_mbars st1 = es_mbars st /\ es_bars st1 = es_bars st /\
      es_syncs st1 = es_syncs st /\ es_unfenced st1 = es_unfenced st /\
      (forall q, q <> tr_role k c -> es_roles st1 q = es_roles st q) /\
      (rs_vc (es_roles st1 (tr_role k c)) = rs_vc (es_roles st (tr_role k c)) /\
       rs_wgmma_queue (es_roles st1 (tr_role k c)) = rs_wgmma_queue (es_roles st (tr_role k c)) /\
       rs_wgmma_pending_smem (es_roles st1 (tr_role k c)) = rs_wgmma_pending_smem (es_roles st (tr_role k c)) /\
       rs_wgmma_pending_regs (es_roles st1 (tr_role k c)) = rs_wgmma_pending_regs (es_roles st (tr_role k c)) /\
       rs_bulk_queue (es_roles st1 (tr_role k c)) = rs_bulk_queue (es_roles st (tr_role k c)) /\
       rs_bulk_pending (es_roles st1 (tr_role k c)) = rs_bulk_pending (es_roles st (tr_role k c)) /\
       (is_scx_r (tr_AR tp) (tr_role k c) a = true ->
        Forall (fun rg => ~ In rg (tr_AR tp)) (rs_wgmma_touched_regs (es_roles st (tr_role k c))) ->
        Forall (fun rg => ~ In rg (tr_AR tp)) (rs_wgmma_touched_regs (es_roles st1 (tr_role k c)))))).
    { assert (Ha_form : exists reg, a = ActScalarRegRead (tr_role k c) reg \/ a = ActScalarRegWrite (tr_role k c) reg).
      { destruct Hsc as [(H1 & _) | H1]; [unfold is_sc_r in H1 | unfold is_scx_r in H1]; destruct a; try discriminate;
          try (apply andb_prop in H1 as [H1 _]); apply Nat.eqb_eq in H1; subst; eexists; ((left; reflexivity) || (right; reflexivity)). }
      destruct Ha_form as [reg [-> | ->]]; rewrite epoch_step_unfold_wf by exact Hwf_a; cbn;
        rewrite (Hrif reg ltac:(auto)).
      - exists st; split_and; try reflexivity; auto.
      - eexists; split; [reflexivity | split_and; try reflexivity;
          [intros q Hq; cbn; rewrite (proj2 (Nat.eqb_neq q (tr_role k c)) Hq); reflexivity
          |cbn; rewrite Nat.eqb_refl; reflexivity
          |cbn; rewrite Nat.eqb_refl; reflexivity
          |cbn; rewrite Nat.eqb_refl; reflexivity
          |cbn; rewrite Nat.eqb_refl; reflexivity
          |cbn; rewrite Nat.eqb_refl; reflexivity
          |cbn; rewrite Nat.eqb_refl; reflexivity
          |intros Hscx Htr; cbn; rewrite Nat.eqb_refl; cbn; unfold nat_list_add;
           destruct (nat_in_list reg (rs_wgmma_touched_regs (es_roles st (tr_role k c)))); [exact Htr|]; constructor; [|exact Htr];
           unfold is_scx_r in Hscx; apply andb_prop in Hscx as [_ Hni]; apply negb_true_iff in Hni;
           intro Hin; rewrite (proj2 (nat_in_list_true_iff _ _) Hin) in Hni; discriminate]]. }
    destruct Hstep as (st1 & Hs1 & En & Es & Eth & Esl & Emb & Eba & Esyn & Eunf & Hro & (Hv & Hq1 & Hq2 & Hq3 & Hq4 & Hq5 & Htr)).
    destruct (epoch_step_outcome_of_some _ _ _ Hs1) as [Hne Huniq].
    split; [exact Hne | intros st' Hs'; rewrite (Huniq st' Hs')].
    assert (Hvc_all : forall q, rs_vc (es_roles st1 q) = rs_vc (es_roles st q))
      by (intros q; destruct (Nat.eq_dec q (tr_role k c)) as [->|Hnq]; [exact Hv | rewrite Hro by exact Hnq; reflexivity]).
    assert (Hwg_all : forall q, wgq_of (es_roles st1 q) = wgq_of (es_roles st q))
      by (intros q; destruct (Nat.eq_dec q (tr_role k c)) as [->|Hnq]; [unfold wgq_of; rewrite Hq1, Hq2; reflexivity | rewrite Hro by exact Hnq; reflexivity]).
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    assert (Hinv_st1 : tr_inv_body st1 (set_prog p (tr_role k c) rest) ppc cpc' 1).
    { assert (Hb1_eq : forall k0 c0, bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0))
        by (intros k0 c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [exact Hb1 | reflexivity | reflexivity | reflexivity]).
      assert (Hent_eq : forall k0 c0 r, r < SR -> c_entered (cpc' k0 c0) r = c_entered (cpc k0 c0) r)
        by (intros k0 c0 r Hr; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [apply Hent; exact Hr | reflexivity | reflexivity | reflexivity]).
      assert (Hfen_eq : forall k0 c0 r, r < SR -> c_fenced (cpc' k0 c0) r = c_fenced (cpc k0 c0) r)
        by (intros k0 c0 r Hr; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [apply Hfen; exact Hr | reflexivity | reflexivity | reflexivity]).
      assert (HarL_eq : forall k0 c0 r, r < SR -> c_arrL (cpc' k0 c0) r = c_arrL (cpc k0 c0) r)
        by (intros k0 c0 r Hr; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [apply HarL; exact Hr | reflexivity | reflexivity | reflexivity]).
      assert (HarR_eq : forall k0 c0 r, r < SR -> c_arrR (cpc' k0 c0) r = c_arrR (cpc k0 c0) r)
        by (intros k0 c0 r Hr; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [apply HarR; exact Hr | reflexivity | reflexivity | reflexivity]).
      constructor; try (rewrite En; exact (ti_n_roles _ _ _ _ _ Hinv)); try (rewrite Es; exact (ti_n_slots _ _ _ _ _ Hinv));
        try (rewrite Eth; exact (ti_threads _ _ _ _ _ Hinv)); try exact (ti_ppc_wf _ _ _ _ _ Hinv); try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
      - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq (tr_prod k0) (tr_role k c)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)); apply (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
      - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [->|Hnek]; destruct (Nat.eqb_spec c0 c) as [->|Hnec]; cbn;
          [rewrite Nat.eqb_refl; symmetry; exact Hacts
          |rewrite (proj2 (Nat.eqb_neq (tr_role k c0) (tr_role k c)) ltac:(unfold tr_role, tr_n_roles_cta; lia)); apply (ti_progs_cons _ _ _ _ _ Hinv k c0 Hk0 Hc0)
          |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c) (tr_role k c)) ltac:(unfold tr_role, tr_n_roles_cta; lia)); apply (ti_progs_cons _ _ _ _ _ Hinv k0 c Hk0 Hc0)
          |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) (tr_role k c)) ltac:(unfold tr_role, tr_n_roles_cta; lia)); apply (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
      - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 (tr_role k c)) ltac:(unfold tr_role, tr_n_roles_cta in *; lia)); apply (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
      - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [exact Hwf' | | |]; apply (ti_cpc_wf _ _ _ _ _ Hinv); assumption.
      - intros _. split_and; try exact Q1; try (rewrite Emb; exact Q4); try (rewrite Eba; exact Q13).
        + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [split; [exact Hini | exact Hnd] | | |]; apply Q2; assumption.
        + intros k0 Hk0; rewrite !Hb1_eq; apply Q3; exact Hk0.
        + intros k0 r Hk0 Hr; rewrite Emb, Esl.
          destruct (Q5 k0 r Hk0 Hr) as (mb & Emb0 & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15).
          exists mb; split; [exact Emb0 | cbv zeta; rewrite !HarL_eq, !HarR_eq by exact Hr; split_and; try assumption].
          * intros q Hq; rewrite Hvc_all; exact (R6 q Hq).
          * intros c0 Hc0; rewrite !HarL_eq, !HarR_eq by exact Hr; exact (R7 c0 Hc0).
          * intros c0 Hc0; rewrite HarL_eq by exact Hr; exact (R13 c0 Hc0).
          * intros Hcl c0 Hc0; rewrite HarR_eq by exact Hr; exact (R14 Hcl c0 Hc0).
          * intros p' cvc Hp' Hcvc; destruct (R15 p' cvc Hp' Hcvc) as (A1 & A2 & A3); split_and;
              [intros H1 H2 q; rewrite Hvc_all; exact (A1 H1 H2 q) | intros c0 Hc0; rewrite Hfen_eq by exact Hr; exact (A2 c0 Hc0) | intros Hcl c0 Hc0; rewrite Hfen_eq by exact Hr; exact (A3 Hcl c0 Hc0)].
        + intros k0 r Hk0 Hr; rewrite Emb.
          destruct (Q6 k0 r Hk0 Hr) as (mb & Emb0 & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18).
          exists mb; split; [exact Emb0 | cbv zeta; split_and; try assumption].
          * intros q Hq; rewrite Hvc_all; exact (R3 q Hq).
          * intros c0 Hc0; rewrite Hent_eq by exact Hr; exact (R17 c0 Hc0).
        + intros q s0 Hin; rewrite Eunf in Hin; destruct (Q7 q s0 Hin) as (k0 & c0 & r & x & Hk0 & Hc0 & Hr & Hq & Hs0 & Hx & Hrr).
          exists k0, c0, r, x; split_and; try assumption.
          unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [apply Hrd; assumption | exact Hrr | exact Hrr | exact Hrr].
        + intros k0 r x Hk0 Hr Hx; cbv zeta; rewrite Esl, Emb.
          assert (Hsf : slot_store_fenced st1 (tr_slot tp k0 x) = slot_store_fenced st (tr_slot tp k0 x))
            by (unfold slot_store_fenced, role_env; rewrite Esl, En; reflexivity).
          destruct (Q8 k0 r x Hk0 Hr Hx) as [Hs0 Hmb0]; rewrite Hsf; split; [exact Hs0|].
          intros mb Em; cbv zeta; destruct (Hmb0 mb Em) as [A1 A2]; split; [intros Hlc0; destruct (A1 Hlc0) as (B1 & B2 & B3); split_and; [exact B1 | exact B2 | intros e He; rewrite Hvc_all; exact (B3 e He)] | intro Hlc0; destruct (A2 Hlc0) as [A2a A2b]; split; [exact A2a|]].
          intros p' Ep'; destruct (A2b p' Ep') as (B1 & B2 & (e & B3a & B3b & B3c) & B4); split_and; [exact B1 | exact B2 | exists e; rewrite Hvc_all; split_and; assumption | intros rr re Hin; rewrite Hvc_all; exact (B4 rr re Hin)].
        + intros k0 c0 s isB Hk0 Hc0 Hs; cbv zeta; rewrite Esl.
          destruct (Q9 k0 c0 s isB Hk0 Hc0 Hs) as (A1 & A2 & A3 & A4 & A5 & A6).
          assert (Hgw0 : c_g_written (cpc' k0 c0) isB = c_g_written (cpc k0 c0) isB) by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [apply Hgw | reflexivity | reflexivity | reflexivity]).
          assert (Hjw0 : op_just_written (cpc' k0 c0) isB s = op_just_written (cpc k0 c0) isB s) by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [apply Hjw; exact Hs | reflexivity | reflexivity | reflexivity]).
          assert (Hfw0 : op_fenced_since_write (cpc' k0 c0) s = op_fenced_since_write (cpc k0 c0) s) by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [apply Hfw; exact Hs | reflexivity | reflexivity | reflexivity]).
          rewrite Hgw0, Hjw0, Hfw0; split_and; try exact A3.
          * eapply owner_eq_wgmma_ext; [intros q _; rewrite Hwg_all; reflexivity | exact A1].
          * intros wr we Hw; rewrite Hvc_all; exact (A2 wr we Hw).
          * intros Hj; destruct (A4 Hj) as [(we & Ew & Hle) Hp]; split; [exists we; rewrite Hvc_all; split; assumption | exact Hp].
          * intros Hj; destruct (A5 Hj) as [Hp Hw]; split; [exact Hp | intros we Ew; destruct (Hw we Ew) as [Hp2 Hle]; split; [exact Hp2 | intros c' Hc'; rewrite Hvc_all; exact (Hle c' Hc')]].
          * intros rr re Hin; destruct (A6 rr re Hin) as (c' & Hc' & Err & Hle & Hdisj); exists c'; rewrite Hvc_all; split_and; [exact Hc' | exact Err | exact Hle |].
            destruct Hdisj as [H1 | [H2 | H3]].
            -- left; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn; [rewrite Hwq | | |]; exact H1.
            -- right; left; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn; [apply Hjr; assumption | | |]; exact H2.
            -- right; right; intros c2 Hc2; rewrite Hvc_all; exact (H3 c2 Hc2).
        + intros k0 c0 p_par isB Hk0 Hc0 Hpp; cbv zeta; rewrite Esl, Esyn.
          assert (Hvg0 : vote_gen (cpc' k0 c0) p_par isB = vote_gen (cpc k0 c0) p_par isB) by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [apply Hvgen; exact Hpp | reflexivity | reflexivity | reflexivity]).
          rewrite Hvg0; pose proof (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp) as Hv0.
          destruct (vote_gen (cpc k0 c0) p_par isB) as [|t']; [exact Hv0|].
          destruct Hv0 as (stmp & rds & Hfl & Hstmp & Hpb0 & Hrds); exists stmp, rds; split_and; [exact Hfl | exact Hstmp | |].
          * intros Hvp; apply Hpb0; unfold cpc' in Hvp; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn in Hvp; [rewrite Hvpb in Hvp | | |]; exact Hvp.
          * intros rr rsmp Hin; destruct (Hrds rr rsmp Hin) as (X1 & X2 & X3); split_and; [exact X1 | exact X2 | rewrite Hb1_eq; exact X3].
        + intros k0 Hk0; cbv zeta; rewrite Hro by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact (Q11 k0 Hk0).
        + intros k0 c0 Hk0 Hc0; cbv zeta; rewrite Esl, Emb.
          destruct (Nat.eqb_spec k0 k) as [Ek0 | Hnek]; destruct (Nat.eqb_spec c0 c) as [Ec0 | Hnec]; subst; cbn.
          * unfold cpc'; rewrite !Nat.eqb_refl; cbn [andb]; rewrite Hv, Hq1, Hq2, Hq3, Hq4, Hq5, Hwq, Hwp, Hbstk.
            split_and; try assumption.
            -- intros t ck sub Hpc; specialize (Hclk t ck sub Hpc); destruct sub; try exact I;
                 destruct Hclk as (sub0 & E0 & Hsub0); pose proof (Cclk t ck sub0 E0) as Cc; destruct sub0; try contradiction; exact Cc.
            -- intros t ck rem Hpc; destruct (Hiss t ck rem Hpc) as [Hscx (rem0 & E0)]; apply (Htr Hscx (Ciss t ck rem0 E0)).
            -- intros r p' Hr; rewrite Hfen by exact Hr; exact (Cfen r p' Hr).
          * rewrite Hro by (unfold tr_role, tr_n_roles_cta; lia); unfold cpc'; rewrite Nat.eqb_refl, (proj2 (Nat.eqb_neq _ _) Hnec); exact (Q12 k c0 Hk0 Hc0).
          * rewrite Hro by (unfold tr_role, tr_n_roles_cta; lia); unfold cpc'; rewrite (proj2 (Nat.eqb_neq _ _) Hnek); exact (Q12 k0 c Hk0 Hc0).
          * rewrite Hro by (unfold tr_role, tr_n_roles_cta; lia); unfold cpc'; rewrite (proj2 (Nat.eqb_neq _ _) Hnek); exact (Q12 k0 c0 Hk0 Hc0). }
    exists ppc, cpc', 1; exact Hinv_st1.
  Qed.

  (** Helper: [ActMbarTmaComplete m] in Phase 1 (handles BOTH 1-CTA [ReadyTma] and 2-CTA [CReadyTma]). *)
  Lemma tr_inv_p1_tma_complete : forall st p ppc cpc m mb,
    tr_inv_body st p ppc cpc 1 ->
    es_mbars st m = Some mb ->
    mb_completed_tmas mb < mb_issued_tmas mb ->
    (tr_clustered tp = true -> 0 < mb_pending_tx mb) ->
    epoch_step_outcome st (ActMbarTmaComplete m) <> StepErr /\
    (forall st', epoch_step st (ActMbarTmaComplete m) = Some st' -> tr_inv st' p).
  Proof.
    intros st p ppc cpc m mb Hinv Em Hlt Htx_cl.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    (* Identify m = tr_mfull tp k r *)
    assert (Hm_full : exists k r, k < NC /\ r < SR /\ m = tr_mfull tp k r).
    { destruct (tr_mbar_dec m) as [(k & r & Hk & Hr & ->) | [(k & r & Hk & Hr & ->) | Hoth]].
      - exists k, r; repeat split; assumption.
      - destruct (Q5 k r Hk Hr) as (mb0 & Em0 & _ & _ & _ & Hiss0 & _); rewrite Em0 in Em; injection Em as <-; lia.
      - rewrite (Q4 m Hoth) in Em; discriminate. }
    destruct Hm_full as (k & r & Hk & Hr & ->).
    destruct (Q6 k r Hk Hr) as (mb0 & Em0 & Fia & Ffi & Fvis & Fpf_le & Fexp_le & Farr & Fra_le & Fra_hi & Fob_le & Fob_hi & Fpb_b & Fiss_eq & Fslots & Fcmp_le & Ftx0 & Ftx1 & Fent & Fcvcs).
    rewrite Em0 in Em; injection Em as <-.
    set (pf := mb_phase mb0) in *.
    (* Prove 0 < mb_pending_tx mb0 uniformly for 1-CTA and 2-CTA *)
    assert (Htx_pos : 0 < mb_pending_tx mb0).
    { case_eq (tr_clustered tp); intros Hcl; [apply Htx_cl; exact Hcl|].
      assert (Hexp_eq : tpp_exp (ppc k) r = S pf).
      { destruct (tpp_counters_order (ppc k) r) as (_ & H2 & H3 & _).
        rewrite Hcl in Fiss_eq; lia. }
      pose proof (Ftx1 Hexp_eq) as Hsum.
      unfold tr_full_tx in Hsum; rewrite Hcl in Hsum, Fiss_eq; lia. }
    assert (Hwf_a : act_wf st (ActMbarTmaComplete (tr_mfull tp k r)) = true).
    { unfold act_wf; rewrite (tr_layout_okb _ _ (ti_n_roles _ _ _ _ _ Hinv) (ti_threads _ _ _ _ _ Hinv)); reflexivity. }
    destruct (mb_pending_tx mb0) as [|tx'] eqn:Etx; [lia|].
    set (mb1 := mk_mbar_record (mb_init_arrivals mb0) (mb_init_role mb0) (mb_init_vc mb0) (mb_fenced_init mb0)
                  pf (mb_arrived mb0) tx' (mb_issued_tmas mb0) (S (mb_completed_tmas mb0))
                  (mb_phase_vc mb0) (mb_phase_slots mb0) (mb_completed_vcs mb0)).
    assert (Hs1 : epoch_step st (ActMbarTmaComplete (tr_mfull tp k r)) = Some (mbar_maybe_complete st (tr_mfull tp k r) mb1)).
    { rewrite epoch_step_unfold_wf by exact Hwf_a; cbn [epoch_step_core]; rewrite Em0, Etx.
      rewrite (proj2 (Nat.ltb_lt _ _) Hlt); reflexivity. }
    destruct (epoch_step_outcome_of_some _ _ _ Hs1) as [Hne Huniq].
    split; [exact Hne | intros st' Hs'; rewrite (Huniq st' Hs')].
    unfold mbar_maybe_complete; unfold mb1; cbv zeta; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas mb_phase mb_phase_vc mb_phase_slots mb_completed_vcs mb_init_role mb_init_vc mb_fenced_init].
    destruct ((mb_arrived mb0 =? mb_init_arrivals mb0) && (tx' =? 0) && (S (mb_completed_tmas mb0) =? mb_issued_tmas mb0)) eqn:Ecomp.
    - (* Phase completes: pf -> S pf *)
      apply andb_prop in Ecomp as [Ecomp1 Ecmp_eq]; apply andb_prop in Ecomp1 as [Earr_eq Etx0].
      apply Nat.eqb_eq in Earr_eq; apply Nat.eqb_eq in Etx0; apply Nat.eqb_eq in Ecmp_eq; subst tx'.
      assert (Hexp_s : tpp_exp (ppc k) r = S pf) by lia.
      pose proof (Ftx1 Hexp_s) as Hsum.
      assert (Hiss_full : mb_issued_tmas mb0 = tr_full_tx tp) by lia.
      assert (Hra_s : tpp_leg_rawA (ppc k) r = S pf)
        by (unfold tr_full_tx in Hiss_full; case_eq (tr_clustered tp); intros Hcl; rewrite Hcl in Hiss_full, Fiss_eq; [pose proof (Fpb_b Hcl); lia | lia]).
      assert (Hob_s : tpp_leg_ownB (ppc k) r = S pf)
        by (unfold tr_full_tx in Hiss_full; case_eq (tr_clustered tp); intros Hcl; rewrite Hcl in Hiss_full, Fiss_eq; [pose proof (Fpb_b Hcl); lia | lia]).
      assert (Hpb_s : tr_clustered tp = true -> tpp_leg_peerB (ppc (1 - k)) r = S pf)
        by (intros Hcl; unfold tr_full_tx in Hiss_full; rewrite Hcl in Hiss_full, Fiss_eq; pose proof (Fpb_b Hcl); lia).
      set (er := role_env st).
      assert (Her : er = env_r) by (unfold er, role_env, env_r; exact (ti_n_roles _ _ _ _ _ Hinv)).
      set (env_epoch := S (rs_vc (es_roles st er) er)).
      set (env_rs' := set_role_vc (es_roles st er) (vc_set er env_epoch (rs_vc (es_roles st er)))).
      set (completed_vc := vc_set er env_epoch (mb_phase_vc mb0)).
      set (completed_vcs' := fun p' => if p' =? pf then Some completed_vc else mb_completed_vcs mb0 p').
      set (mb' := mk_mbar_record (mb_init_arrivals mb0) (mb_init_role mb0) (mb_init_vc mb0) (mb_fenced_init mb0)
                    (S pf) 0 0 0 0 vc_empty [] completed_vcs').
      set (st1 := upd_mbar (upd_role st er env_rs') (tr_mfull tp k r) mb').
      set (st2 := fold_left (fun acc s => let sl := es_slots acc s in
                    match sl_owner sl with
                    | OwnerTma m' p' => if (m' =? tr_mfull tp k r) && (p' =? pf)
                        then upd_slot acc s (mk_slot_record (Some (er, env_epoch)) [] VisBoth OwnerNone) else acc
                    | _ => acc end) (mb_phase_slots mb0) st1).
      destruct (fold_left_tma_complete_meta er env_epoch (tr_mfull tp k r) pf (mb_phase_slots mb0) st1)
        as (Mn & Ms & Mth & Mro & Mmb & Mmbi & Mba & Msyn & Munf).
      fold st2 in Mn, Ms, Mth, Mro, Mmb, Mmbi, Mba, Msyn, Munf.
      assert (Hro_user : forall q, q < NC * tr_n_roles_cta -> es_roles st2 q = es_roles st q).
      { intros q Hq; rewrite Mro; unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq q er) ltac:(rewrite Her; unfold env_r; lia)); reflexivity. }
      assert (Hsl_other : forall s, (forall x, In x (tr_raw_stage_slots tp r) -> s <> tr_slot tp k x) -> es_slots st2 s = es_slots st s).
      { intros s Hns. unfold st2; rewrite fold_left_tma_complete_slots.
        unfold st1; cbn [es_slots upd_mbar upd_role].
        destruct (nat_in_list s (mb_phase_slots mb0)) eqn:Ein; [|reflexivity].
        apply nat_in_list_true_iff in Ein; rewrite Forall_forall in Fslots; destruct (Fslots s Ein) as (x & Ex & Hx); exfalso; exact (Hns x Hx Ex). }
      change (tr_inv st2 p).
      exists ppc, cpc, 1; constructor;
        try (rewrite Mn; exact (ti_n_roles _ _ _ _ _ Hinv)); try (rewrite Ms; exact (ti_n_slots _ _ _ _ _ Hinv));
        try (rewrite Mth; exact (ti_threads _ _ _ _ _ Hinv)); try exact (ti_progs_prod _ _ _ _ _ Hinv);
        try exact (ti_progs_cons _ _ _ _ _ Hinv); try exact (ti_progs_oob _ _ _ _ _ Hinv);
        try exact (ti_ppc_wf _ _ _ _ _ Hinv); try exact (ti_cpc_wf _ _ _ _ _ Hinv);
        try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
      intros _. split_and; try exact Q1; try exact Q2; try exact Q3; try (rewrite Mba; exact Q13).
      + (* Unknown mbars *)
        intros m0 Hm0; rewrite Mmb; unfold st1; cbn [es_mbars upd_mbar upd_role];
          rewrite (proj2 (Nat.eqb_neq m0 (tr_mfull tp k r)) (proj1 (Hm0 k r Hk Hr))); exact (Q4 m0 Hm0).
      + (* Empty mbarriers *)
        intros k0 r0 Hk0 Hr0; rewrite Mmb; unfold st1; cbn [es_mbars upd_mbar upd_role];
          rewrite (proj2 (Nat.eqb_neq (tr_mempty tp k0 r0) (tr_mfull tp k r)) ltac:(intro H; symmetry in H; exact (tr_mfull_neq_mempty k r k0 r0 Hr Hr0 H))).
        destruct (Q5 k0 r0 Hk0 Hr0) as (mbe & Embe & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
        exists mbe; split; [exact Embe | cbv zeta; split_and; try assumption].
        * intros q Hq; rewrite Hro_user by exact Hq; exact (E6 q Hq).
        * intros c Hc HarrL mb_f Embf Hphf x Hx.
          destruct (Nat.eqb_spec (tr_mfull tp k0 r0) (tr_mfull tp k r)) as [Em_eq | Em_ne].
          -- apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [-> ->].
             injection Embf as <-; unfold mb' in Hphf; cbn [mb_phase] in Hphf.
             (* Impossible: c_arrL <= c_entered <= pf < S pf = S pe, Wait: Hphf says S pf = S pe, so pf = pe, so c_arrL = S pf -> contradiction with c_arrL <= c_entered <= pf! *)
             pose proof (cpc_counters_order (cpc k c) r Hr) as (_ & Hc2 & Hc3); pose proof (Fent c Hc); lia.
          -- rewrite Hsl_other; [exact (E13 c Hc HarrL mb_f Embf Hphf x Hx)|].
             intros x1 Hx1 Heq; apply tr_slot_inj in Heq; [|apply tr_raw_slot_lt_S with r0; assumption | apply tr_raw_slot_lt_S with r; assumption].
             destruct Heq as [-> Ex]; pose proof (tr_raw_stage_slots_disj r0 r x Hr0 Hr Hx ltac:(rewrite Ex; exact Hx1)); subst; contradiction.
        * intros Hcl c Hc HarrR mb_f Embf Hphf x Hx.
          destruct (Nat.eqb_spec (tr_mfull tp (1 - k0) r0) (tr_mfull tp k r)) as [Em_eq | Em_ne].
          -- apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [Ek_eq ->].
             injection Embf as <-; unfold mb' in Hphf; cbn [mb_phase] in Hphf.
             pose proof (cpc_counters_order (cpc (1 - k0) c) r Hr) as (Hc1 & Hc2 & Hc3); rewrite Ek_eq in Hc1, Hc2, Hc3, HarrR; pose proof (Fent c Hc); lia.
          -- rewrite Hsl_other; [exact (E14 Hcl c Hc HarrR mb_f Embf Hphf x Hx)|].
             intros x1 Hx1 Heq; apply tr_slot_inj in Heq; [|apply tr_raw_slot_lt_S with r0; assumption | apply tr_raw_slot_lt_S with r; assumption].
             destruct Heq as [Ek_eq Ex]; pose proof (tr_raw_stage_slots_disj r0 r x Hr0 Hr Hx ltac:(rewrite Ex; exact Hx1)); subst; contradiction.
        * intros p' cvc Hp' Hcvc; destruct (E15 p' cvc Hp' Hcvc) as (A1 & A2 & A3); split_and.
          -- intros Hst0 Hsp q; rewrite Hro_user by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact (A1 Hst0 Hsp q).
          -- intros c Hc Hfen mb_f Embf Hphf x Hx.
             destruct (Nat.eqb_spec (tr_mfull tp k0 r0) (tr_mfull tp k r)) as [Em_eq | Em_ne].
             ++ apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [-> ->].
                injection Embf as <-; unfold mb' in Hphf; cbn [mb_phase] in Hphf.
                pose proof (cpc_counters_order (cpc k c) r Hr) as (_ & _ & Hc3); pose proof (Fent c Hc); lia.
             ++ rewrite Hsl_other; [exact (A2 c Hc Hfen mb_f Embf Hphf x Hx)|].
                intros x1 Hx1 Heq; apply tr_slot_inj in Heq; [|apply tr_raw_slot_lt_S with r0; assumption | apply tr_raw_slot_lt_S with r; assumption].
                destruct Heq as [-> Ex]; pose proof (tr_raw_stage_slots_disj r0 r x Hr0 Hr Hx ltac:(rewrite Ex; exact Hx1)); subst; contradiction.
          -- intros Hcl c Hc Hfen mb_f Embf Hphf x Hx.
             destruct (Nat.eqb_spec (tr_mfull tp (1 - k0) r0) (tr_mfull tp k r)) as [Em_eq | Em_ne].
             ++ apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [Ek_eq ->].
                injection Embf as <-; unfold mb' in Hphf; cbn [mb_phase] in Hphf.
                pose proof (cpc_counters_order (cpc (1 - k0) c) r Hr) as (_ & _ & Hc3); rewrite Ek_eq in Hc3, Hfen; pose proof (Fent c Hc); lia.
             ++ rewrite Hsl_other; [exact (A3 Hcl c Hc Hfen mb_f Embf Hphf x Hx)|].
                intros x1 Hx1 Heq; apply tr_slot_inj in Heq; [|apply tr_raw_slot_lt_S with r0; assumption | apply tr_raw_slot_lt_S with r; assumption].
                destruct Heq as [Ek_eq Ex]; pose proof (tr_raw_stage_slots_disj r0 r x Hr0 Hr Hx ltac:(rewrite Ex; exact Hx1)); subst; contradiction.
      + (* Full mbarriers *)
        intros k0 r0 Hk0 Hr0; rewrite Mmb; unfold st1; cbn [es_mbars upd_mbar upd_role].
        destruct (Nat.eqb_spec (tr_mfull tp k0 r0) (tr_mfull tp k r)) as [Em_eq | Em_ne].
        * apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [-> ->].
          exists mb'; split; [reflexivity | cbv zeta; unfold mb'; cbn [mb_init_arrivals mb_fenced_init mb_phase mb_arrived mb_issued_tmas mb_phase_slots mb_completed_tmas mb_pending_tx mb_completed_vcs]].
          split_and;
            [exact Fia | exact Ffi
            |intros q Hq; rewrite Hro_user by exact Hq; exact (Fvis q Hq)
            |lia | lia | lia | lia | lia | lia | lia
            |intros Hcl; pose proof (Hpb_s Hcl); lia
            |rewrite Hra_s, Hob_s; case_eq (tr_clustered tp); intros Hcl; [rewrite (Hpb_s Hcl) |]; lia
            |constructor | lia
            |intros _; split; reflexivity
            |lia
            |intros c Hc; pose proof (Fent c Hc); lia
            |intros p' Hp'; unfold completed_vcs'; destruct (Nat.eqb_spec p' pf) as [->|Hnep]; [exists completed_vc; reflexivity | apply Fcvcs; lia]].
        * destruct (Q6 k0 r0 Hk0 Hr0) as (mb1' & Emb1 & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18).
          exists mb1'; split; [exact Emb1 | cbv zeta; split_and; try assumption].
          intros q Hq; rewrite Hro_user by exact Hq; exact (R3 q Hq).
      + (* Unfenced *)
        rewrite Munf; exact Q7.
      + (* Raw slots *)
        intros k0 r0 x Hk0 Hr0 Hx; cbv zeta; rewrite Mmb; unfold st1; cbn [es_mbars upd_mbar upd_role].
        destruct (Nat.eqb_spec (tr_mfull tp k0 r0) (tr_mfull tp k r)) as [Em_eq | Em_ne].
        * apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [-> ->].
          assert (Hlc_s : raw_leg_of ppc k r x = S pf).
          { unfold raw_leg_of. destruct (Nat.eqb_spec x (tr_rawA_loc tp r)); [exact Hra_s|].
            case_eq (tr_clustered tp); intros Hcl; [|exact Hob_s].
            destruct (Nat.eqb_spec x (tr_rawB_of_loc tp k r)); [exact Hob_s | apply Hpb_s; exact Hcl]. }
          destruct (Q8 k r x Hk Hr Hx) as [_ Hq8].
          destruct (Hq8 mb0 Em0) as [Hown _]; rewrite Hlc_s in Hown; destruct (Hown eq_refl) as (Ho & Hin & _).
          assert (Esl_x : es_slots st2 (tr_slot tp k x) = mk_slot_record (Some (er, env_epoch)) [] VisBoth OwnerNone).
          { unfold st2; rewrite fold_left_tma_complete_slots.
            unfold st1; cbn [es_slots upd_mbar upd_role].
            rewrite (proj2 (nat_in_list_true_iff _ _) Hin), Ho, !Nat.eqb_refl; reflexivity. }
          rewrite Esl_x; split.
          -- unfold slot_store_fenced; rewrite Esl_x; reflexivity.
          -- intros mb_f Embf; injection Embf as <-; cbv zeta; unfold mb'; cbn [mb_phase mb_completed_vcs]; rewrite Hlc_s.
             split; [lia | intros _; split; [discriminate|]].
             intros p' Ep'; injection Ep' as <-; cbn; split_and; try reflexivity.
             ++ exists env_epoch; rewrite Her; split_and; [reflexivity | rewrite Mro; unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite Her, Nat.eqb_refl; unfold env_rs', set_role_vc, vc_set; cbn [rs_vc]; rewrite Her, Nat.eqb_refl; lia|].
                intros cvc Hcvc; unfold completed_vcs' in Hcvc; rewrite Nat.eqb_refl in Hcvc; injection Hcvc as <-.
                unfold completed_vc, vc_set; rewrite Her, Nat.eqb_refl; lia.
             ++ intros rr re [].
        * assert (Esl_x : es_slots st2 (tr_slot tp k0 x) = es_slots st (tr_slot tp k0 x)).
          { apply Hsl_other; intros x1 Hx1 Heq; apply tr_slot_inj in Heq; [|apply tr_raw_slot_lt_S with r0; assumption | apply tr_raw_slot_lt_S with r; assumption].
            destruct Heq as [-> Ex]; pose proof (tr_raw_stage_slots_disj r0 r x Hr0 Hr Hx ltac:(rewrite Ex; exact Hx1)); subst; contradiction. }
          rewrite Esl_x; destruct (Q8 k0 r0 x Hk0 Hr0 Hx) as [Hsf Hq8]; split.
          -- unfold slot_store_fenced, role_env; rewrite Esl_x, Mn; exact Hsf.
          -- intros mb_f Embf; cbv zeta; destruct (Hq8 mb_f Embf) as [A1 A2]; split;
               [intros Hlc0; destruct (A1 Hlc0) as (B1 & B2 & B3); split_and; [exact B1 | exact B2 | intros e He; pose proof (B3 e He); rewrite Mro; unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite Her, Nat.eqb_refl; unfold env_rs', set_role_vc, vc_set; cbn [rs_vc]; rewrite Her, Nat.eqb_refl; unfold env_epoch; rewrite Her; lia]
               |intro Hlc0; destruct (A2 Hlc0) as [A2a A2b]; split; [exact A2a|]].
             intros p' Ep'; destruct (A2b p' Ep') as (B1 & B2 & (e & B3a & B3b & B3c) & B4); split_and; try assumption.
             ++ exists e; split_and; [exact B3a | rewrite Mro; unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite Her, Nat.eqb_refl; unfold env_rs', set_role_vc, vc_set; cbn [rs_vc]; rewrite Her, Nat.eqb_refl; unfold env_epoch; rewrite Her; lia | exact B3c].
             ++ intros rr re Hin; destruct (B4 rr re Hin) as (c' & Hc' & Err & Hle); exists c'; rewrite Hro_user by (subst; unfold tr_role, tr_n_roles_cta; lia); split_and; assumption.
      + (* Operand slots *)
        clearbody st2.
        intros k0 c0 s isB Hk0 Hc0 Hs ls s0 sl; unfold sl, s0; clear sl s0.
        assert (Esl_o : es_slots st2 (tr_slot tp k0 ls) = es_slots st (tr_slot tp k0 ls)).
        { apply Hsl_other; intros x1 Hx1 Heq; apply tr_slot_inj in Heq; [|unfold ls; apply tr_op_slot_lt_S; assumption | apply tr_raw_slot_lt_S with r; assumption].
          destruct Heq as [_ Ex]; pose proof (tr_op_slot_bounds c0 s isB Hc0 Hs) as Hb1; cbv zeta in Hb1; pose proof (tr_raw_slot_bounds r x1 Hr Hx1); unfold ls in Ex; destruct isB; lia. }
        rewrite Esl_o; destruct (Q9 k0 c0 s isB Hk0 Hc0 Hs) as (A1 & A2 & A3 & A4 & A5 & A6); fold ls in A1, A2, A3, A4, A5, A6; split_and; try exact A3.
        * eapply owner_eq_wgmma_ext; [intros q Hq; rewrite Hro_user by exact Hq; reflexivity | exact A1].
        * intros wr we Hw; destruct (A2 wr we Hw) as [Ewr Hle]; rewrite Hro_user by (subst; unfold tr_role, tr_n_roles_cta; lia); split; assumption.
        * intros Hj; destruct (A4 Hj) as [(we & Ew & Hle) Hp]; split; [exists we; rewrite Hro_user by (unfold tr_role, tr_n_roles_cta; lia); split; assumption | exact Hp].
        * intros Hj; destruct (A5 Hj) as [Hp Hw]; split; [exact Hp | intros we Ew; destruct (Hw we Ew) as [Hp2 Hle]; split; [exact Hp2 | intros c' Hc'; rewrite Hro_user by (unfold tr_role, tr_n_roles_cta; lia); exact (Hle c' Hc')]].
        * intros rr re Hin; destruct (A6 rr re Hin) as (c' & Hc' & Err & Hle & Hdisj); exists c'; rewrite Hro_user by (subst; unfold tr_role, tr_n_roles_cta; lia); split_and; [exact Hc' | exact Err | exact Hle |].
          destruct Hdisj as [H1 | [H2 | H3]]; [left; exact H1 | right; left; exact H2 | right; right; intros c2 Hc2; rewrite Hro_user by (unfold tr_role, tr_n_roles_cta; lia); exact (H3 c2 Hc2)].
      + (* Vote slots *)
        clearbody st2; intros k0 c0 p_par isB Hk0 Hc0 Hpp ls sl; unfold sl; clear sl; rewrite Msyn.
        assert (Esl_v : es_slots st2 (tr_slot tp k0 ls) = es_slots st (tr_slot tp k0 ls)).
        { apply Hsl_other; intros x1 Hx1 Heq; apply tr_slot_inj in Heq; [|unfold ls; apply tr_vote_slot_lt_S; assumption | apply tr_raw_slot_lt_S with r; assumption].
          destruct Heq as [_ Ex]; pose proof (tr_vote_slot_bounds c0 p_par isB Hc0 Hpp) as Hb1; cbv zeta in Hb1; pose proof (tr_raw_slot_bounds r x1 Hr Hx1); unfold ls in Ex; destruct isB; lia. }
        rewrite Esl_v; exact (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp).
      + (* Producer queues *)
        clearbody st2; intros k0 Hk0; cbv zeta; rewrite Hro_user by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact (Q11 k0 Hk0).
      + (* Consumer queues & bulk *)
        clearbody st2; intros k0 c0 Hk0 Hc0; cbv zeta; rewrite Hro_user by (unfold tr_role, tr_n_roles_cta; lia).
        assert (Esl_b : es_slots st2 (tr_bulk_slot tp k0 c0) = es_slots st (tr_bulk_slot tp k0 c0)).
        { apply Hsl_other; intros x1 Hx1 Heq; unfold tr_bulk_slot in Heq; apply tr_slot_inj in Heq; [|pose proof (tr_bulk_slot_bounds c0 Hc0); lia | apply tr_raw_slot_lt_S with r; assumption].
          destruct Heq as [_ Ex]; pose proof (tr_bulk_slot_bounds c0 Hc0); pose proof (tr_raw_slot_bounds r x1 Hr Hx1); lia. }
        rewrite Esl_b; destruct (Q12 k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8); split_and; try assumption.
        * intros t ck sub Hpc; pose proof (C3 t ck sub Hpc) as C3'; destruct sub; try exact I;
            (intros mb_f cvc Embf Hcvc q; rewrite Mmb in Embf; unfold st1 in Embf; cbn [es_mbars upd_mbar upd_role] in Embf;
            destruct (Nat.eqb_spec (tr_mfull tp k0 ((t * C + ck) mod SR)) (tr_mfull tp k r)) as [Em_eq | Em_ne];
            [apply tr_mfull_inj in Em_eq; [|apply Nat.mod_upper_bound; pose proof (tr_HSR tp Hwf); unfold SR; lia | exact Hr];
             destruct Em_eq as [-> Er_eq]; injection Embf as <-; unfold mb', completed_vcs' in Hcvc; cbn [mb_completed_vcs] in Hcvc;
             assert (Hlt_q : (t * C + ck) / SR < pf) by (pose proof (Fent c0 Hc0) as He0; rewrite Hpc in He0; cbn [c_entered] in He0; rewrite rev_of_succ in He0; [rewrite Er_eq, Nat.eqb_refl in He0; unfold rev_of in He0; rewrite Er_eq, Nat.ltb_irrefl in He0; lia | unfold SR; exact (tr_HSR tp Hwf) | exact Hr]);
             rewrite (proj2 (Nat.eqb_neq ((t * C + ck) / SR) pf) ltac:(lia)) in Hcvc; cbv zeta in C3'; rewrite Er_eq in C3'; exact (C3' mb0 cvc Em0 Hcvc q)
            |exact (C3' mb_f cvc Embf Hcvc q)]).
        * intros r0 p' Hr0 Hfen mb_f Embf Hphf x Hx; rewrite Mmb in Embf; unfold st1 in Embf; cbn [es_mbars upd_mbar upd_role] in Embf.
          destruct (Nat.eqb_spec (tr_mfull tp k0 r0) (tr_mfull tp k r)) as [Em_eq | Em_ne].
          -- apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [-> ->].
             injection Embf as <-; unfold mb' in Hphf; cbn [mb_phase] in Hphf.
             pose proof (cpc_counters_order (cpc k c0) r Hr) as (_ & _ & Hc3); pose proof (Fent c0 Hc0); lia.
          -- rewrite Hsl_other; [exact (C5 r0 p' Hr0 Hfen mb_f Embf Hphf x Hx)|].
             intros x1 Hx1 Heq; apply tr_slot_inj in Heq; [|apply tr_raw_slot_lt_S with r0; assumption | apply tr_raw_slot_lt_S with r; assumption].
             destruct Heq as [-> Ex]; pose proof (tr_raw_stage_slots_disj r0 r x Hr0 Hr Hx ltac:(rewrite Ex; exact Hx1)); subst; contradiction.
    - (* Phase does NOT complete: only upd_mbar st (tr_mfull tp k r) mb1 *)
      fold mb1.
      exists ppc, cpc, 1; constructor; cbn [es_n_roles es_n_slots es_role_threads es_roles es_slots es_bars es_syncs es_unfenced upd_mbar];
        try exact (ti_n_roles _ _ _ _ _ Hinv); try exact (ti_n_slots _ _ _ _ _ Hinv);
        try exact (ti_threads _ _ _ _ _ Hinv); try exact (ti_progs_prod _ _ _ _ _ Hinv);
        try exact (ti_progs_cons _ _ _ _ _ Hinv); try exact (ti_progs_oob _ _ _ _ _ Hinv);
        try exact (ti_ppc_wf _ _ _ _ _ Hinv); try exact (ti_cpc_wf _ _ _ _ _ Hinv);
        try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
      intros _. split_and; try exact Q1; try exact Q2; try exact Q3; try exact Q7; try exact Q9; try exact Q10; try exact Q11; try exact Q13.
      + intros m0 Hm0; cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq m0 (tr_mfull tp k r)) (proj1 (Hm0 k r Hk Hr))); exact (Q4 m0 Hm0).
      + intros k0 r0 Hk0 Hr0; cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq (tr_mempty tp k0 r0) (tr_mfull tp k r)) ltac:(intro H; symmetry in H; exact (tr_mfull_neq_mempty k r k0 r0 Hr Hr0 H))).
        destruct (Q5 k0 r0 Hk0 Hr0) as (mbe & Embe & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
        exists mbe; split; [exact Embe | cbv zeta; split_and; try assumption].
        * intros c Hc HarrL mb_f Embf Hphf x Hx; cbn [es_mbars upd_mbar] in Embf;
            destruct (Nat.eqb_spec (tr_mfull tp k0 r0) (tr_mfull tp k r)) as [Em_eq | Em_ne];
            [apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [-> ->]; injection Embf as <-; exact (E13 c Hc HarrL mb0 Em0 Hphf x Hx)
            |exact (E13 c Hc HarrL mb_f Embf Hphf x Hx)].
        * intros Hcl c Hc HarrR mb_f Embf Hphf x Hx; cbn [es_mbars upd_mbar] in Embf;
            destruct (Nat.eqb_spec (tr_mfull tp (1 - k0) r0) (tr_mfull tp k r)) as [Em_eq | Em_ne];
            [apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [Ek_eq ->]; injection Embf as <-; rewrite <- Ek_eq in Em0; exact (E14 Hcl c Hc HarrR mb0 Em0 Hphf x Hx)
            |exact (E14 Hcl c Hc HarrR mb_f Embf Hphf x Hx)].
        * intros p' cvc Hp' Hcvc; destruct (E15 p' cvc Hp' Hcvc) as (A1 & A2 & A3); split_and; [exact A1 | |].
          -- intros c Hc Hfen mb_f Embf Hphf x Hx; cbn [es_mbars upd_mbar] in Embf;
               destruct (Nat.eqb_spec (tr_mfull tp k0 r0) (tr_mfull tp k r)) as [Em_eq | Em_ne];
               [apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [-> ->]; injection Embf as <-; exact (A2 c Hc Hfen mb0 Em0 Hphf x Hx)
               |exact (A2 c Hc Hfen mb_f Embf Hphf x Hx)].
          -- intros Hcl c Hc Hfen mb_f Embf Hphf x Hx; cbn [es_mbars upd_mbar] in Embf;
               destruct (Nat.eqb_spec (tr_mfull tp (1 - k0) r0) (tr_mfull tp k r)) as [Em_eq | Em_ne];
               [apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [Ek_eq ->]; injection Embf as <-; rewrite <- Ek_eq in Em0; exact (A3 Hcl c Hc Hfen mb0 Em0 Hphf x Hx)
               |exact (A3 Hcl c Hc Hfen mb_f Embf Hphf x Hx)].
      + intros k0 r0 Hk0 Hr0; cbn [es_mbars upd_mbar].
        destruct (Nat.eqb_spec (tr_mfull tp k0 r0) (tr_mfull tp k r)) as [Em_eq | Em_ne].
        * apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [-> ->].
          exists mb1; split; [reflexivity | cbv zeta; unfold mb1; cbn [mb_init_arrivals mb_fenced_init mb_phase mb_arrived mb_issued_tmas mb_phase_slots mb_completed_tmas mb_pending_tx mb_completed_vcs mb_init_role mb_init_vc]].
          split_and;
            [exact Fia | exact Ffi | exact Fvis | exact Fpf_le | exact Fexp_le | exact Farr
            |exact Fra_le | exact Fra_hi | exact Fob_le | exact Fob_hi | exact Fpb_b | exact Fiss_eq | exact Fslots
            |lia | intros H0; pose proof (Ftx0 H0); lia | intros H1; pose proof (Ftx1 H1); lia | exact Fent | exact Fcvcs].
        * exact (Q6 k0 r0 Hk0 Hr0).
      + intros k0 r0 x Hk0 Hr0 Hx; cbv zeta; destruct (Q8 k0 r0 x Hk0 Hr0 Hx) as [Hsf Hq8]; split; [exact Hsf|].
        intros mb_f Embf; cbn [es_mbars upd_mbar] in Embf;
          destruct (Nat.eqb_spec (tr_mfull tp k0 r0) (tr_mfull tp k r)) as [Em_eq | Em_ne];
          [apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [-> ->]; injection Embf as <-; exact (Hq8 mb0 Em0)
          |exact (Hq8 mb_f Embf)].
      + intros k0 c0 Hk0 Hc0; cbv zeta; destruct (Q12 k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8); split_and; try assumption.
        * intros t ck sub Hpc; pose proof (C3 t ck sub Hpc) as C3'; destruct sub; try exact I;
            (intros mb_f cvc Embf Hcvc q; cbn [es_mbars upd_mbar] in Embf;
            destruct (Nat.eqb_spec (tr_mfull tp k0 ((t * C + ck) mod SR)) (tr_mfull tp k r)) as [Em_eq | Em_ne];
            [apply tr_mfull_inj in Em_eq; [|apply Nat.mod_upper_bound; pose proof (tr_HSR tp Hwf); unfold SR; lia | exact Hr];
             destruct Em_eq as [-> Er_eq]; injection Embf as <-; cbv zeta in C3'; rewrite Er_eq in C3'; exact (C3' mb0 cvc Em0 Hcvc q)
            |exact (C3' mb_f cvc Embf Hcvc q)]).
        * intros r0 p' Hr0 Hfen mb_f Embf Hphf x Hx; cbn [es_mbars upd_mbar] in Embf;
            destruct (Nat.eqb_spec (tr_mfull tp k0 r0) (tr_mfull tp k r)) as [Em_eq | Em_ne];
            [apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [-> ->]; injection Embf as <-; exact (C5 r p' Hr0 Hfen mb0 Em0 Hphf x Hx)
            |exact (C5 r0 p' Hr0 Hfen mb_f Embf Hphf x Hx)].
  Qed.

  (* =================================================================== *)
  (* Section 9b: Phase 1 Producer Steps                                  *)
  (* =================================================================== *)

  Lemma tr_inv_p1_vc_bump_prod : forall st st1 p ppc cpc k pc' vc' rest,
    tr_inv_body st p ppc cpc 1 ->
    k < NC ->
    es_n_roles st1 = es_n_roles st ->
    es_n_slots st1 = es_n_slots st ->
    es_role_threads st1 = es_role_threads st ->
    es_slots st1 = es_slots st ->
    es_mbars st1 = es_mbars st ->
    es_bars st1 = es_bars st ->
    es_syncs st1 = es_syncs st ->
    es_unfenced st1 = es_unfenced st ->
    (forall q, q <> tr_prod k -> es_roles st1 q = es_roles st q) ->
    es_roles st1 (tr_prod k) = set_role_vc (es_roles st (tr_prod k)) vc' ->
    ppc_wf k pc' ->
    tpp_in_init pc' = false ->
    (tr_clustered tp = true -> pc' <> TPPDone) ->
    prod_pc_acts k pc' = rest ->
    (forall q, rs_vc (es_roles st (tr_prod k)) q <= vc' q) ->
    (forall r, r < SR ->
      tpp_exp pc' r = tpp_exp (ppc k) r /\
      tpp_leg_rawA pc' r = tpp_leg_rawA (ppc k) r /\
      tpp_leg_ownB pc' r = tpp_leg_ownB (ppc k) r /\
      tpp_leg_peerB pc' r = tpp_leg_peerB (ppc k) r) ->
    (forall r, r < SR ->
      forall mbe, es_mbars st (tr_mempty tp k r) = Some mbe ->
        tpp_started pc' r <= S (mb_phase mbe) /\
        (forall p' cvc, p' < mb_phase mbe -> mb_completed_vcs mbe p' = Some cvc ->
          tpp_started pc' r = S (mb_phase mbe) -> S p' = mb_phase mbe ->
          forall q, cvc q <= vc' q)) ->
    tr_inv st1 (set_prog p (tr_prod k) rest).
  Proof.
    intros st st1 p ppc cpc k pc' vc' rest Hinv Hk En Es Eth Esl Emb Eba Esyn Eunf Hro_oth Hro_k Hwf' Hni' Hnd' Hacts' Hvc_le Hcnts Hst_ok.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    set (ppc' := fun k0 => if k0 =? k then pc' else ppc k0).
    assert (Hvc_mono : forall q x, rs_vc (es_roles st q) x <= rs_vc (es_roles st1 q) x).
    { intros q x; destruct (Nat.eq_dec q (tr_prod k)) as [->|Hne]; [rewrite Hro_k; cbn; apply Hvc_le | rewrite Hro_oth by exact Hne; lia]. }
    assert (Hro_cons : forall k0 c0, c0 < 2 -> es_roles st1 (tr_role k0 c0) = es_roles st (tr_role k0 c0)).
    { intros k0 c0 Hc0; apply Hro_oth; unfold tr_prod, tr_role, tr_n_roles_cta; lia. }
    assert (Hwg_eq : forall q, wgq_of (es_roles st1 q) = wgq_of (es_roles st q)).
    { intros q; destruct (Nat.eq_dec q (tr_prod k)) as [->|Hne]; [rewrite Hro_k; reflexivity | rewrite Hro_oth by exact Hne; reflexivity]. }
    assert (Hleg_eq : forall k0 r x, r < SR -> raw_leg_of ppc' k0 r x = raw_leg_of ppc k0 r x).
    { intros k0 r x Hr; unfold raw_leg_of, ppc'.
      destruct (Nat.eqb_spec x (tr_rawA_loc tp r)).
      - destruct (Nat.eqb_spec k0 k) as [->|]; [apply (proj1 (proj2 (Hcnts r Hr))) | reflexivity].
      - case_eq (tr_clustered tp); intros Hcl.
        + destruct (Nat.eqb_spec x (tr_rawB_of_loc tp k0 r));
            [destruct (Nat.eqb_spec k0 k) as [->|]; [apply (proj1 (proj2 (proj2 (Hcnts r Hr)))) | reflexivity]
            |destruct (Nat.eqb_spec (1 - k0) k) as [->|]; [apply (proj2 (proj2 (proj2 (Hcnts r Hr)))) | reflexivity]].
        + destruct (Nat.eqb_spec k0 k) as [->|]; [apply (proj1 (proj2 (proj2 (Hcnts r Hr)))) | reflexivity]. }
    exists ppc', cpc, 1; constructor;
      try (rewrite En; exact (ti_n_roles _ _ _ _ _ Hinv)); try (rewrite Es; exact (ti_n_slots _ _ _ _ _ Hinv));
      try (rewrite Eth; exact (ti_threads _ _ _ _ _ Hinv)); try exact (ti_cpc_wf _ _ _ _ _ Hinv);
      try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
    - intros k0 Hk0; unfold set_prog, ppc'; destruct (Nat.eqb_spec k0 k) as [->|Hne];
        [rewrite Nat.eqb_refl; symmetry; exact Hacts'
        |rewrite (proj2 (Nat.eqb_neq (tr_prod k0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0)].
    - intros k0 c0 Hk0 Hc0; unfold set_prog;
        rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia));
        exact (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0).
    - intros r0 Hr0; unfold set_prog;
        rewrite (proj2 (Nat.eqb_neq r0 (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta in *; lia));
        exact (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
    - intros k0 Hk0; unfold ppc'; destruct (Nat.eqb_spec k0 k) as [->|]; [exact Hwf' | exact (ti_ppc_wf _ _ _ _ _ Hinv k0 Hk0)].
    - intros _; rewrite Esl, Emb, Eba, Esyn, Eunf; split_and; try exact Q2; try exact Q3; try exact Q4; try exact Q7; try exact Q10; try exact Q13.
      + intros k0 Hk0; unfold ppc'; destruct (Nat.eqb_spec k0 k) as [->|]; [split; assumption | exact (Q1 k0 Hk0)].
      + intros k0 r0 Hk0 Hr0; destruct (Q5 k0 r0 Hk0 Hr0) as (mbe & Embe & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
        exists mbe; split; [exact Embe | cbv zeta; split_and; try assumption].
        * intros q Hq; eapply mbar_visible_to_mono; [intros x; apply Hvc_mono | exact (E6 q Hq)].
        * unfold ppc'; destruct (Nat.eqb_spec k0 k) as [->|]; [exact (proj1 (Hst_ok r0 Hr0 mbe Embe)) | exact E10].
        * intros p' cvc Hp' Hcvc; destruct (E15 p' cvc Hp' Hcvc) as (A1 & A2 & A3); split_and; try assumption.
          unfold ppc'; destruct (Nat.eqb_spec k0 k) as [->|Hne].
          -- rewrite Hro_k; cbn [rs_vc set_role_vc]; exact (proj2 (Hst_ok r0 Hr0 mbe Embe) p' cvc Hp' Hcvc).
          -- rewrite Hro_oth by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact A1.
      + intros k0 r0 Hk0 Hr0; destruct (Q6 k0 r0 Hk0 Hr0) as (mbf & Embf & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18).
        assert (Hexp0 : tpp_exp (ppc' k0) r0 = tpp_exp (ppc k0) r0)
          by (unfold ppc'; destruct (Nat.eqb_spec k0 k) as [->|]; [apply (proj1 (Hcnts r0 Hr0)) | reflexivity]).
        assert (Hra0 : tpp_leg_rawA (ppc' k0) r0 = tpp_leg_rawA (ppc k0) r0)
          by (unfold ppc'; destruct (Nat.eqb_spec k0 k) as [->|]; [apply (proj1 (proj2 (Hcnts r0 Hr0))) | reflexivity]).
        assert (Hob0 : tpp_leg_ownB (ppc' k0) r0 = tpp_leg_ownB (ppc k0) r0)
          by (unfold ppc'; destruct (Nat.eqb_spec k0 k) as [->|]; [apply (proj1 (proj2 (proj2 (Hcnts r0 Hr0)))) | reflexivity]).
        assert (Hpb0 : tpp_leg_peerB (ppc' (1 - k0)) r0 = tpp_leg_peerB (ppc (1 - k0)) r0)
          by (unfold ppc'; destruct (Nat.eqb_spec (1 - k0) k) as [->|]; [apply (proj2 (proj2 (proj2 (Hcnts r0 Hr0)))) | reflexivity]).
        exists mbf; split; [exact Embf | cbv zeta; rewrite Hexp0, Hra0, Hob0, Hpb0; split_and; try assumption].
        intros q Hq; eapply mbar_visible_to_mono; [intros x; apply Hvc_mono | exact (F3 q Hq)].
      + intros k0 r0 x Hk0 Hr0 Hx; cbv zeta; destruct (Q8 k0 r0 x Hk0 Hr0 Hx) as [Hsf Hq8]; split.
        * unfold slot_store_fenced, role_env; rewrite Esl, En; exact Hsf.
        * intros mbf Embf; cbv zeta; rewrite (Hleg_eq k0 r0 x Hr0); destruct (Hq8 mbf Embf) as [A1 A2]; split;
            [intros Hlc0; destruct (A1 Hlc0) as (B1 & B2 & B3); split_and; [exact B1 | exact B2 | intros e He; rewrite Hro_oth by (unfold env_r, tr_prod, tr_role, tr_n_roles_cta; lia); exact (B3 e He)]|].
          intros Hlc; destruct (A2 Hlc) as [A2a A2b]; split; [exact A2a|].
          intros p' Ep'; destruct (A2b p' Ep') as (B1 & B2 & (e & B3a & B3b & B3c) & B4); split_and; try assumption;
          [ exists e; rewrite Hro_oth by (unfold env_r, tr_prod, tr_role, tr_n_roles_cta; lia); split_and; assumption
          | intros rr re Hin; destruct (B4 rr re Hin) as (c' & Hc' & -> & Hle); exists c'; rewrite Hro_cons by exact Hc'; split_and; try reflexivity; assumption].
      + intros k0 c0 s isB Hk0 Hc0 Hs; cbv zeta.
        destruct (Q9 k0 c0 s isB Hk0 Hc0 Hs) as (A1 & A2 & A3 & A4 & A5 & A6); split_and; try exact A3.
        * eapply owner_eq_wgmma_ext; [intros q Hq; rewrite Hwg_eq; reflexivity | exact A1].
        * intros wr we Hw; destruct (A2 wr we Hw) as [-> Hle]; rewrite Hro_cons by exact Hc0; split; [reflexivity | exact Hle].
        * intros Hj; destruct (A4 Hj) as [(we & Ew & Hle) Hp]; split; [exists we; rewrite Hro_cons by exact Hc0; split; assumption | exact Hp].
        * intros Hj; destruct (A5 Hj) as [Hp Hw]; split; [exact Hp | intros we Ew; destruct (Hw we Ew) as [Hp2 Hle]; split; [exact Hp2 | intros c' Hc'; rewrite Hro_cons by exact Hc'; exact (Hle c' Hc')]].
        * intros rr re Hin; destruct (A6 rr re Hin) as (c' & Hc' & -> & Hle & Hdisj); exists c'; rewrite Hro_cons by exact Hc'; split_and; [exact Hc' | reflexivity | exact Hle|].
          destruct Hdisj as [H1 | [H2 | H3]]; [left; exact H1 | right; left; exact H2 | right; right; intros c2 Hc2; rewrite Hro_cons by exact Hc2; exact (H3 c2 Hc2)].
      + intros k0 Hk0; cbv zeta; destruct (Nat.eq_dec k0 k) as [->|Hne];
          [rewrite Hro_k; exact (Q11 k Hk) | rewrite Hro_oth by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact (Q11 k0 Hk0)].
      + intros k0 c0 Hk0 Hc0; cbv zeta; rewrite Hro_cons by exact Hc0; exact (Q12 k0 c0 Hk0 Hc0).
  Qed.

  Lemma tr_inv_p1_tma_issue : forall st p ppc cpc k k_dst r x q pc' rest,
    tr_inv_body st p ppc cpc 1 ->
    k < NC -> k_dst < NC -> r < SR -> In x (tr_raw_stage_slots tp r) ->
    (k_dst = k \/ (tr_clustered tp = true /\ k_dst = 1 - k)) ->
    ppc_wf k pc' ->
    tpp_in_init pc' = false ->
    (tr_clustered tp = true -> pc' <> TPPDone) ->
    prod_pc_acts k pc' = rest ->
    tpp_started (ppc k) r = S q ->
    raw_leg_of ppc k_dst r x = q ->
    (forall r0, r0 < SR -> tpp_started pc' r0 = tpp_started (ppc k) r0 /\ tpp_exp pc' r0 = tpp_exp (ppc k) r0) ->
    (forall k0 r0 x0, k0 < NC -> r0 < SR -> In x0 (tr_raw_stage_slots tp r0) ->
      raw_leg_of (fun j => if j =? k then pc' else ppc j) k0 r0 x0 =
      if (k0 =? k_dst) && (r0 =? r) && (x0 =? x) then S q else raw_leg_of ppc k0 r0 x0) ->
    (forall r0, r0 < SR ->
      (tpp_leg_rawA pc' r0 + tpp_leg_ownB pc' r0 =
        tpp_leg_rawA (ppc k) r0 + tpp_leg_ownB (ppc k) r0 + (if (k_dst =? k) && (r0 =? r) then 1 else 0)) /\
      tpp_leg_rawA (ppc k) r0 <= tpp_leg_rawA pc' r0 /\ tpp_leg_rawA pc' r0 <= S (tpp_leg_rawA (ppc k) r0) /\
      tpp_leg_ownB (ppc k) r0 <= tpp_leg_ownB pc' r0 /\ tpp_leg_ownB pc' r0 <= S (tpp_leg_ownB (ppc k) r0) /\
      (tpp_leg_rawA pc' r0 = S (tpp_leg_rawA (ppc k) r0) -> k_dst = k /\ r0 = r /\ x = tr_rawA_loc tp r) /\
      (tpp_leg_ownB pc' r0 = S (tpp_leg_ownB (ppc k) r0) -> k_dst = k /\ r0 = r /\ x = (if tr_clustered tp then tr_rawB_of_loc tp k r else tr_rawB0_loc tp r)) /\
      (tr_clustered tp = true -> tpp_leg_peerB pc' r0 = tpp_leg_peerB (ppc k) r0 + (if negb (k_dst =? k) && (r0 =? r) then 1 else 0))) ->
    let act := ActMbarTmaIssue (tr_prod k) (tr_mfull tp k_dst r) [tr_slot tp k_dst x] in
    epoch_step_outcome st act <> StepErr /\
    (forall st', epoch_step st act = Some st' -> tr_inv st' (set_prog p (tr_prod k) rest)).
  Proof.
    intros st p ppc cpc k k_dst r x q pc' rest Hinv Hk Hkd Hr Hx Hkd_case Hwf' Hni' Hnd' Hacts' Hst_q Hleg_q Hse_eq Hraw_upd Hleg_sum act.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    destruct (Q5 k r Hk Hr) as (mbe & Embe & Eia & Efi & Etx & Eiss & Ecmp & Evis & Earrb & Earr_eq & Earr_lt & Est_le & Ecvcs & Epe0 & EdomL & EdomR & EdomC).
    destruct (Q6 k_dst r Hkd Hr) as (mbf & Embf & Fia & Ffi & Fvis & Fpf_le & Fexp_le & Farr & Fra_le & Fra_hi & Fob_le & Fob_hi & Fpb_b & Fiss_eq & Fslots & Fcmp_le & Ftx0 & Ftx1 & Fent & Fcvcs).
    set (pe := mb_phase mbe) in *.
    set (pf := mb_phase mbf) in *.
    (* Prove pf = q, pe = q, and all consumers on k_dst have c_fenced = c_entered = q *)
    assert (Hpf_le_q : pf <= q).
    { rewrite <- Hleg_q; unfold raw_leg_of.
      destruct (Nat.eqb_spec x (tr_rawA_loc tp r)); [exact Fra_le|].
      case_eq (tr_clustered tp); intros Hcl; [|exact Fob_le].
      destruct (Nat.eqb_spec x (tr_rawB_of_loc tp k_dst r)); [exact Fob_le | exact (proj1 (Fpb_b Hcl))]. }
    assert (Hpe_pf : pe = q /\ pf = q /\ (forall c, c < 2 -> c_fenced (cpc k_dst c) r = q /\ c_entered (cpc k_dst c) r = q)).
    { destruct Hkd_case as [-> | [Hcl ->]].
      - assert (Hc_eq : forall c, c < 2 -> pe <= c_arrL (cpc k c) r /\ c_arrL (cpc k c) r <= c_fenced (cpc k c) r /\ c_fenced (cpc k c) r <= c_entered (cpc k c) r /\ c_entered (cpc k c) r <= pf).
        { intros c Hc; destruct (Earrb c Hc) as [H1 _]; destruct (cpc_counters_order (cpc k c) r Hr) as (_ & H2 & H3); pose proof (Fent c Hc); lia. }
        destruct (Hc_eq 0 ltac:(lia)); split_and; try lia.
        intros c Hc; destruct (Hc_eq c Hc); lia.
      - assert (Hc_eq : forall c, c < 2 -> pe <= c_arrR (cpc (1 - k) c) r /\ c_arrR (cpc (1 - k) c) r <= c_fenced (cpc (1 - k) c) r /\ c_fenced (cpc (1 - k) c) r <= c_entered (cpc (1 - k) c) r /\ c_entered (cpc (1 - k) c) r <= pf).
        { intros c Hc; destruct (Earrb c Hc) as (_ & _ & Hr0); destruct (Hr0 Hcl) as [H1 _]; destruct (cpc_counters_order (cpc (1 - k) c) r Hr) as (H2 & H2b & H3); pose proof (Fent c Hc); lia. }
        destruct (Hc_eq 0 ltac:(lia)); split_and; try lia.
        intros c Hc; destruct (Hc_eq c Hc); lia. }
    destruct Hpe_pf as (Epe & Epf & Hc_fe).
    set (s0 := tr_slot tp k_dst x).
    (* Discharge act_wf *)
    assert (Hs0_lt : s0 < NC * S_).
    { unfold s0, tr_slot; pose proof (tr_raw_slot_lt_S r x Hr Hx); unfold S_, NC, tr_n_ctas in *; case_eq (tr_clustered tp); intros Hcl; rewrite Hcl in Hkd; destruct k_dst as [|[|?]]; lia. }
    assert (Hwf_a : act_wf st act = true).
    { apply tr_act_wf_simple with tp; [exact (ti_n_roles _ _ _ _ _ Hinv) | exact (ti_n_slots _ _ _ _ _ Hinv) | exact (ti_threads _ _ _ _ _ Hinv)|].
      split; [unfold tr_prod, tr_role, tr_n_roles_cta; lia | constructor; [exact Hs0_lt | constructor]]. }
    (* Discharge slot_store_fenced, slot_reads_fenced, slot_writable_by *)
    destruct (Q8 k_dst r x Hkd Hr Hx) as [Hsf Hq8].
    assert (Hrf : slot_reads_fenced st s0 = true).
    { unfold slot_reads_fenced; apply forallb_forall; intros [rr s'] Hin.
      destruct (Q7 rr s' Hin) as (k1 & c1 & r1 & x1 & Hk1 & Hc1 & Hr1 & -> & -> & Hx1 & Hrr).
      destruct (Nat.eqb_spec (tr_slot tp k1 x1) s0) as [Heq | Hne]; [|reflexivity].
      unfold s0 in Heq; apply tr_slot_inj in Heq; [|apply tr_raw_slot_lt_S with r1; assumption | apply tr_raw_slot_lt_S with r; assumption].
      destruct Heq as [-> Ex1]; pose proof (tr_raw_stage_slots_disj r1 r x1 Hr1 Hr Hx1 ltac:(rewrite Ex1; exact Hx)) as ->.
      pose proof (cons_reading_raw_lt (cpc k_dst c1) r Hr Hrr); destruct (Hc_fe c1 Hc1); lia. }
    assert (Hwr : slot_writable_by (rs_vc (es_roles st (tr_prod k))) (es_slots st s0) = true).
    { destruct (Hq8 mbf Embf) as [_ Hq8'].
      assert (Hlc_eq : raw_leg_of ppc k_dst r x = pf) by lia.
      destruct (Hq8' Hlc_eq) as [Hq0 Hqs].
      destruct pf as [|prev] eqn:Epf'.
      - unfold s0; rewrite (Hq0 Epf'); reflexivity.
      - destruct (Hqs prev Epf') as (_ & Hown & (e & Ewr & _ & _) & Hrds).
        assert (Hprev_lt : prev < pe) by lia.
        destruct (Ecvcs prev Hprev_lt) as [cvc Hcvc].
        destruct (EdomC prev cvc Hprev_lt Hcvc) as (Hcvc_prod & Hcvc_L & Hcvc_R).
        assert (Hvc_prod : forall q0, cvc q0 <= rs_vc (es_roles st (tr_prod k)) q0)
          by (apply Hcvc_prod; lia).
        assert (Hdom_c : forall c, c < 2 -> raw_slot_vc_dom cvc (es_slots st (tr_slot tp k_dst x)) (tr_role k_dst c) env_r).
        { intros c Hc; destruct (Hc_fe c Hc) as [Hfen _]; destruct Hkd_case as [Ek | [Hcl Ek]]; subst k_dst.
          - exact (Hcvc_L c Hc ltac:(lia) mbf Embf ltac:(lia) x Hx).
          - exact (Hcvc_R Hcl c Hc ltac:(lia) mbf Embf ltac:(lia) x Hx). }
        unfold s0, slot_writable_by; rewrite Hown; cbn [slot_owner_is_none andb].
        apply andb_true_iff; split.
        + unfold slot_writer_happens_before; rewrite Ewr; unfold vc_happens_after; apply Nat.leb_le.
          destruct (Hdom_c 0 ltac:(lia)) as [Hdw _]; pose proof (Hdw e Ewr); pose proof (Hvc_prod env_r); lia.
        + unfold slot_readers_happen_before; apply forallb_forall; intros [rr re] Hin.
          destruct (Hrds rr re Hin) as (c' & Hc' & -> & _).
          destruct (Hdom_c c' Hc') as [_ Hdr]; pose proof (Hdr re Hin); pose proof (Hvc_prod (tr_role k_dst c')).
          unfold vc_happens_after; apply Nat.leb_le; lia. }
    (* Compute epoch_step *)
    set (mb1 := mk_mbar_record (mb_init_arrivals mbf) (mb_init_role mbf) (mb_init_vc mbf) (mb_fenced_init mbf)
                  pf (mb_arrived mbf) (mb_pending_tx mbf) (S (mb_issued_tmas mbf)) (mb_completed_tmas mbf)
                  (mb_phase_vc mbf) (nat_list_union (mb_phase_slots mbf) [s0]) (mb_completed_vcs mbf)).
    set (sl0 := es_slots st s0).
    set (sl1 := mk_slot_record (sl_writer sl0) (sl_readers sl0) VisNone (OwnerTma (tr_mfull tp k_dst r) pf)).
    set (st1 := upd_slot (upd_mbar st (tr_mfull tp k_dst r) mb1) s0 sl1).
    assert (Hs1 : epoch_step st act = Some st1).
    { unfold act; rewrite epoch_step_unfold_wf by exact Hwf_a; cbn [epoch_step_core].
      rewrite Embf, (Fvis (tr_prod k) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)).
      cbn [forallb]; fold s0 in Hsf |- *; rewrite Hwr, Hrf, Hsf; cbn [andb fold_left].
      reflexivity. }
    destruct (epoch_step_outcome_of_some _ _ _ Hs1) as [Hne Huniq].
    split; [exact Hne | intros st' Hs'; rewrite (Huniq st' Hs')].
    clear mbe Embe Eia Efi Etx Eiss Ecmp Evis Earrb Earr_eq Earr_lt Est_le Ecvcs Epe0 EdomL EdomR EdomC pe Epe Hwf_a Hsf Hrf Hwr Hc_fe Hpf_le_q Hs0_lt Hne Huniq Hs1 Hs'.
    set (ppc' := fun k0 => if k0 =? k then pc' else ppc k0).
    (* Preserve invariant on st1 *)
    exists ppc', cpc, 1; constructor; cbn [es_n_roles es_n_slots es_role_threads es_roles es_bars es_syncs es_unfenced upd_slot upd_mbar];
      try exact (ti_n_roles _ _ _ _ _ Hinv); try exact (ti_n_slots _ _ _ _ _ Hinv);
      try exact (ti_threads _ _ _ _ _ Hinv); try exact (ti_cpc_wf _ _ _ _ _ Hinv);
      try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
    - intros k0 Hk0; unfold set_prog, ppc'; destruct (Nat.eqb_spec k0 k) as [->|Hne0];
        [rewrite Nat.eqb_refl; symmetry; exact Hacts'
        |rewrite (proj2 (Nat.eqb_neq (tr_prod k0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0)].
    - intros k0 c0 Hk0 Hc0; unfold set_prog;
        rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia));
        exact (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0).
    - intros r0 Hr0; unfold set_prog;
        rewrite (proj2 (Nat.eqb_neq r0 (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta in *; lia));
        exact (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
    - intros k0 Hk0; unfold ppc'; destruct (Nat.eqb_spec k0 k) as [->|]; [exact Hwf' | exact (ti_ppc_wf _ _ _ _ _ Hinv k0 Hk0)].
    - intros _; split_and; try exact Q2; try exact Q3; try exact Q7; try exact Q11; try exact Q13.
      + intros k0 Hk0; unfold ppc'; destruct (Nat.eqb_spec k0 k) as [->|]; [split; assumption | exact (Q1 k0 Hk0)].
      + intros m0 Hm0; unfold st1; cbn [es_mbars upd_slot upd_mbar];
          rewrite (proj2 (Nat.eqb_neq m0 (tr_mfull tp k_dst r)) (proj1 (Hm0 k_dst r Hkd Hr))); exact (Q4 m0 Hm0).
      + (* Empty mbars: raw_slot_vc_dom only depends on sl_writer and sl_readers, unchanged in sl1! *)
        assert (Hdom_st1 : forall vc s' rr er0, raw_slot_vc_dom vc (es_slots st s') rr er0 -> raw_slot_vc_dom vc (es_slots st1 s') rr er0).
        { intros vc s' rr er0 Hd; unfold st1; cbn [es_slots upd_slot upd_mbar]; destruct (Nat.eqb_spec s' s0) as [->|]; [exact Hd | exact Hd]. }
        intros k0 r0 Hk0 Hr0; unfold st1; cbn [es_mbars upd_slot upd_mbar].
        rewrite (proj2 (Nat.eqb_neq (tr_mempty tp k0 r0) (tr_mfull tp k_dst r)) ltac:(intro H; symmetry in H; exact (tr_mfull_neq_mempty k_dst r k0 r0 Hr Hr0 H))).
        destruct (Q5 k0 r0 Hk0 Hr0) as (mbe0 & Embe0 & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
        assert (Hst_eq : tpp_started (ppc' k0) r0 = tpp_started (ppc k0) r0)
          by (unfold ppc'; destruct (Nat.eqb_spec k0 k) as [->|]; [exact (proj1 (Hse_eq r0 Hr0)) | reflexivity]).
        exists mbe0; split; [exact Embe0 | cbv zeta; rewrite Hst_eq; split_and; try assumption].
        * intros c Hc HarrL mbf0 Embf0 Hphf x0 Hx0; apply Hdom_st1.
          destruct (Nat.eqb_spec (tr_mfull tp k0 r0) (tr_mfull tp k_dst r)) as [Em_eq | Em_ne];
            [apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [-> ->]; injection Embf0 as <-; exact (E13 c Hc HarrL mbf Embf Hphf x0 Hx0)
            |exact (E13 c Hc HarrL mbf0 Embf0 Hphf x0 Hx0)].
        * intros Hcl c Hc HarrR mbf0 Embf0 Hphf x0 Hx0; apply Hdom_st1.
          destruct (Nat.eqb_spec (tr_mfull tp (1 - k0) r0) (tr_mfull tp k_dst r)) as [Em_eq | Em_ne];
            [apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [Ek_eq ->]; injection Embf0 as <-; rewrite <- Ek_eq in Embf; exact (E14 Hcl c Hc HarrR mbf Embf Hphf x0 Hx0)
            |exact (E14 Hcl c Hc HarrR mbf0 Embf0 Hphf x0 Hx0)].
        * intros p' cvc Hp' Hcvc; destruct (E15 p' cvc Hp' Hcvc) as (A1 & A2 & A3); split_and; [exact A1 | |].
          -- intros c Hc Hfen mbf0 Embf0 Hphf x0 Hx0; apply Hdom_st1.
             destruct (Nat.eqb_spec (tr_mfull tp k0 r0) (tr_mfull tp k_dst r)) as [Em_eq | Em_ne];
               [apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [-> ->]; injection Embf0 as <-; exact (A2 c Hc Hfen mbf Embf Hphf x0 Hx0)
               |exact (A2 c Hc Hfen mbf0 Embf0 Hphf x0 Hx0)].
          -- intros Hcl c Hc Hfen mbf0 Embf0 Hphf x0 Hx0; apply Hdom_st1.
             destruct (Nat.eqb_spec (tr_mfull tp (1 - k0) r0) (tr_mfull tp k_dst r)) as [Em_eq | Em_ne];
               [apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [Ek_eq ->]; injection Embf0 as <-; rewrite <- Ek_eq in Embf; exact (A3 Hcl c Hc Hfen mbf Embf Hphf x0 Hx0)
               |exact (A3 Hcl c Hc Hfen mbf0 Embf0 Hphf x0 Hx0)].
      + (* Full mbars *)
        intros k0 r0 Hk0 Hr0; unfold st1; cbn [es_mbars upd_slot upd_mbar].
        destruct (Hleg_sum r0 Hr0) as (Hsum0 & Hra1 & Hra2 & Hob1 & Hob2 & Hra_inc & Hob_inc & Hpb_inc).
        assert (Hexp0 : tpp_exp (ppc' k0) r0 = tpp_exp (ppc k0) r0)
          by (unfold ppc'; destruct (Nat.eqb_spec k0 k) as [->|]; [exact (proj2 (Hse_eq r0 Hr0)) | reflexivity]).
        destruct (Nat.eqb_spec (tr_mfull tp k0 r0) (tr_mfull tp k_dst r)) as [Em_eq | Em_ne].
        * apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [-> ->].
          exists mb1; split; [reflexivity | cbv zeta; unfold mb1; cbn [mb_init_arrivals mb_fenced_init mb_phase mb_arrived mb_issued_tmas mb_phase_slots mb_completed_tmas mb_pending_tx mb_completed_vcs mb_init_role mb_init_vc]].
          rewrite Hexp0; split_and;
            [exact Fia | exact Ffi | exact Fvis | exact Fpf_le | exact Fexp_le | exact Farr | | | | | | | | lia | exact Ftx0 | exact Ftx1 | exact Fent | exact Fcvcs].
          -- unfold ppc'; destruct (Nat.eqb_spec k_dst k) as [->|]; [clear - Fra_le Hra1; lia | exact Fra_le].
          -- unfold ppc'; destruct (Nat.eqb_spec k_dst k) as [->|]; [|exact Fra_hi].
             destruct (Nat.eq_dec (tpp_leg_rawA pc' r) (S (tpp_leg_rawA (ppc k) r))) as [Einc | Hne0]; [|clear - Fra_hi Hra2 Hne0; lia].
             destruct (Hra_inc Einc) as (_ & _ & Ex); rewrite Ex, tr_raw_leg_eq_rawA in Hleg_q; clear - Einc Hleg_q Epf; lia.
          -- unfold ppc'; destruct (Nat.eqb_spec k_dst k) as [->|]; [clear - Fob_le Hob1; lia | exact Fob_le].
          -- unfold ppc'; destruct (Nat.eqb_spec k_dst k) as [->|]; [|exact Fob_hi].
             destruct (Nat.eq_dec (tpp_leg_ownB pc' r) (S (tpp_leg_ownB (ppc k) r))) as [Einc | Hne0]; [|clear - Fob_hi Hob2 Hne0; lia].
             destruct (Hob_inc Einc) as (_ & _ & Ex); rewrite Ex, (tr_raw_leg_eq_ownB _ _ _ Hr) in Hleg_q; clear - Einc Hleg_q Epf; lia.
          -- intros Hcl; unfold ppc'; destruct (Nat.eqb_spec (1 - k_dst) k) as [Ek1 | Hne1]; [|exact (Fpb_b Hcl)].
             specialize (Hpb_inc Hcl).
             assert (Hkd_ne : k_dst <> k) by (clear - Hk Hkd Ek1 Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia).
             rewrite (proj2 (Nat.eqb_neq k_dst k) Hkd_ne), Nat.eqb_refl in Hpb_inc; cbn [negb andb] in Hpb_inc.
             assert (Ex_peer : raw_leg_of ppc k_dst r x = tpp_leg_peerB (ppc k) r).
             { destruct Hkd_case as [?|[_ Ek_eq]]; [contradiction|].
               subst k_dst; replace (1 - (1 - k)) with k in * by (clear - Hk Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia).
               unfold raw_leg_of; rewrite Hcl.
               pose proof (Hraw_upd (1 - k) r x Hkd Hr Hx) as Hu; rewrite !Nat.eqb_refl in Hu; cbn [andb] in Hu.
               unfold raw_leg_of in Hu; rewrite Hcl in Hu.
               destruct (Nat.eqb_spec x (tr_rawA_loc tp r)) as [ExA | HneA]; [rewrite ExA in Hleg_q; rewrite (proj2 (Nat.eqb_neq (1 - k) k) Hkd_ne) in Hu; unfold raw_leg_of in Hleg_q; rewrite Nat.eqb_refl in Hleg_q; clear - Hu Hleg_q; lia|].
               destruct (Nat.eqb_spec x (tr_rawB_of_loc tp (1 - k) r)) as [ExB | HneB]; [rewrite ExB in Hleg_q; rewrite (proj2 (Nat.eqb_neq (1 - k) k) Hkd_ne) in Hu; unfold raw_leg_of in Hleg_q; rewrite (proj2 (Nat.eqb_neq (tr_rawB_of_loc tp (1 - k) r) (tr_rawA_loc tp r)) ltac:(rewrite <- ExB; exact HneA)), Hcl, Nat.eqb_refl in Hleg_q; clear - Hu Hleg_q; lia|].
               replace (1 - (1 - k)) with k by (clear - Hk Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia); reflexivity. }
             clear - Hpb_inc Ex_peer Hleg_q Epf; lia.
          -- unfold ppc'; destruct Hkd_case as [-> | [Hcl ->]].
             ++ rewrite (Nat.eqb_refl k), (Nat.eqb_refl r) in Hsum0; rewrite (Nat.eqb_refl k); cbn [negb andb] in Hsum0 |- *.
                case_eq (tr_clustered tp); intros Hcl; rewrite Hcl in Fiss_eq; cbn iota in Fiss_eq.
                ** rewrite (proj2 (Nat.eqb_neq (1 - k) k) ltac:(clear - Hk Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia)); cbn iota; clear - Fiss_eq Hsum0 Fra_le Fob_le Hra1 Hob1; lia.
                ** clear - Fiss_eq Hsum0 Fra_le Fob_le Hra1 Hob1; lia.
             ++ specialize (Hpb_inc Hcl).
                assert (Hne_k : 1 - k <> k) by (clear - Hk Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia).
                rewrite (proj2 (Nat.eqb_neq (1 - k) k) Hne_k), (Nat.eqb_refl r) in Hpb_inc; rewrite (proj2 (Nat.eqb_neq (1 - k) k) Hne_k); cbn [negb andb] in Hpb_inc |- *.
                replace (1 - (1 - k)) with k in Fiss_eq, Fpb_b |- * by (clear - Hk Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia).
                rewrite (Nat.eqb_refl k); rewrite Hcl in Fiss_eq |- *; cbn iota in Fiss_eq |- *; destruct (Fpb_b Hcl) as [Hpb_lo _]; clear - Fiss_eq Hpb_inc Hpb_lo; lia.
          -- rewrite Forall_forall in Fslots |- *; intros s1 Hin; apply nat_list_union_in in Hin as [Hin | [<- | []]];
               [exact (Fslots s1 Hin) | exists x; split; [reflexivity | exact Hx]].
        * (* Other full mbarrier (k0, r0) <> (k_dst, r) *)
          destruct (Q6 k0 r0 Hk0 Hr0) as (mbf0 & Embf0 & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18).
          assert (Hno_inc_own : tpp_leg_rawA (ppc' k0) r0 = tpp_leg_rawA (ppc k0) r0 /\ tpp_leg_ownB (ppc' k0) r0 = tpp_leg_ownB (ppc k0) r0).
          { unfold ppc'; destruct (Nat.eqb_spec k0 k) as [->|]; [|split; reflexivity].
            assert (Hfls : ((k_dst =? k) && (r0 =? r)) = false).
            { destruct (Nat.eqb_spec k_dst k) as [->|]; [|reflexivity]; destruct (Nat.eqb_spec r0 r) as [->|]; [contradiction | reflexivity]. }
            rewrite Hfls in Hsum0; cbn iota in Hsum0; clear - Hsum0 Hra1 Hob1; lia. }
          assert (Hno_inc_peer : tr_clustered tp = true -> tpp_leg_peerB (ppc' (1 - k0)) r0 = tpp_leg_peerB (ppc (1 - k0)) r0).
          { intros Hcl; specialize (Hpb_inc Hcl); unfold ppc'; destruct (Nat.eqb_spec (1 - k0) k) as [Ek1|]; [|reflexivity].
            assert (Hfls : (negb (k_dst =? k) && (r0 =? r)) = false).
            { destruct (Nat.eqb_spec k_dst k) as [->|Hnek]; [reflexivity|].
              destruct (Nat.eqb_spec r0 r) as [->|]; [|cbn; destruct (k_dst =? k); reflexivity].
              exfalso; apply Em_ne; f_equal; clear - Hk Hkd Hk0 Ek1 Hnek Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia. }
            rewrite Ek1; rewrite Hfls in Hpb_inc; cbn iota in Hpb_inc; clear - Hpb_inc; lia. }
          exists mbf0; split; [exact Embf0 | cbv zeta; rewrite Hexp0, (proj1 Hno_inc_own), (proj2 Hno_inc_own); split_and; try assumption].
          -- intros Hcl; rewrite (Hno_inc_peer Hcl); exact (R11 Hcl).
          -- case_eq (tr_clustered tp); intros Hcl; [rewrite (Hno_inc_peer Hcl) |]; rewrite Hcl in R12; exact R12.
      + (* Raw slots *)
        clear Fiss_eq Farr.
        intros k0 r0 x0 Hk0 Hr0 Hx0; unfold st1; cbn [es_slots es_mbars upd_slot upd_mbar].
        destruct (Nat.eqb_spec (tr_slot tp k0 x0) s0) as [Esl_eq | Esl_ne].
        * unfold s0 in Esl_eq; apply tr_slot_inj in Esl_eq; [|apply tr_raw_slot_lt_S with r0; assumption | apply tr_raw_slot_lt_S with r; assumption].
          destruct Esl_eq as [-> ->]; pose proof (tr_raw_stage_slots_disj r0 r x Hr0 Hr Hx0 Hx) as ->.
          split; [unfold slot_store_fenced; unfold st1; cbn [es_slots upd_slot upd_mbar]; rewrite Nat.eqb_refl; destruct (sl_writer sl1) as [[? ?]|]; reflexivity|].
          intros mbf0 Embf0; rewrite Nat.eqb_refl in Embf0; injection Embf0 as <-; cbv zeta.
          pose proof (Hraw_upd k_dst r x Hkd Hr Hx) as Hu; rewrite (Nat.eqb_refl k_dst), (Nat.eqb_refl r), (Nat.eqb_refl x) in Hu; cbn [andb] in Hu; fold ppc' in Hu; rewrite Hu.
          unfold mb1, sl1; cbn [mb_phase mb_phase_slots sl_owner sl_writer]; split;
            [intros _; split_and; [reflexivity | apply nat_list_union_in; right; left; reflexivity |
              intros e He; destruct (Hq8 mbf Embf) as [_ Hq8']; destruct (Hq8' ltac:(lia)) as [H0 Hs];
              destruct (mb_phase mbf) as [|p'] eqn:Embp; [unfold sl0, s0 in He; rewrite (H0 eq_refl) in He; discriminate | destruct (Hs p' eq_refl) as (_ & _ & (e1 & Ew1 & He1 & _) & _); unfold sl0, s0 in He; rewrite Ew1 in He; injection He as <-; exact He1]]
            | clear - Epf; lia].
        * destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [Hsf0 Hq80]; split.
          -- unfold slot_store_fenced; unfold st1; cbn [es_slots upd_slot upd_mbar]; rewrite (proj2 (Nat.eqb_neq _ _) Esl_ne); exact Hsf0.
          -- intros mbf0 Embf0; cbv zeta.
             assert (Hleg_same : raw_leg_of ppc' k0 r0 x0 = raw_leg_of ppc k0 r0 x0).
             { pose proof (Hraw_upd k0 r0 x0 Hk0 Hr0 Hx0) as Hu.
               destruct (Nat.eqb_spec k0 k_dst) as [->|]; [|cbn in Hu; exact Hu].
               destruct (Nat.eqb_spec r0 r) as [->|]; [|cbn in Hu; exact Hu].
               destruct (Nat.eqb_spec x0 x) as [->|]; [contradiction | cbn in Hu; exact Hu]. }
             rewrite Hleg_same.
             destruct (Nat.eqb_spec (tr_mfull tp k0 r0) (tr_mfull tp k_dst r)) as [Em_eq | Em_ne].
             ++ apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [-> ->]; injection Embf0 as <-.
                unfold mb1; cbn [mb_phase mb_phase_slots mb_completed_vcs].
                destruct (Hq80 mbf Embf) as [A1 A2]; split; [intros H1; destruct (A1 H1) as (Ho & Hin & Henv); split_and; [exact Ho | apply nat_list_union_in; left; exact Hin | exact Henv] | exact A2].
             ++ exact (Hq80 mbf0 Embf0).
      + (* Operand slots *)
        clear Fiss_eq Farr.
        intros k0 c0 s isB Hk0 Hc0 Hs; set (ls := if isB then tr_opB_loc tp c0 s else tr_opA_loc tp c0 s); unfold st1; cbn [es_slots upd_slot upd_mbar].
        assert (Hne_s : tr_slot tp k0 ls <> s0).
        { intro Heq; unfold s0 in Heq; apply tr_slot_inj in Heq; [|unfold ls; apply tr_op_slot_lt_S; assumption | apply tr_raw_slot_lt_S with r; assumption].
          destruct Heq as [_ Ex]; pose proof (tr_op_slot_bounds c0 s isB Hc0 Hs) as Hb; cbv zeta in Hb; pose proof (tr_raw_slot_bounds r x Hr Hx) as Hb2; clear - Ex Hb Hb2; unfold ls in Ex; destruct isB; lia. }
        rewrite (proj2 (Nat.eqb_neq (tr_slot tp k0 ls) s0) Hne_s); exact (Q9 k0 c0 s isB Hk0 Hc0 Hs).
      + (* Vote slots *)
        clear Fiss_eq Farr.
        intros k0 c0 p_par isB Hk0 Hc0 Hpp; set (ls := if isB then tr_voteB_loc tp c0 p_par else tr_voteA_loc tp c0 p_par); unfold st1; cbn [es_slots upd_slot upd_mbar].
        assert (Hne_s : tr_slot tp k0 ls <> s0).
        { intro Heq; unfold s0 in Heq; apply tr_slot_inj in Heq; [|unfold ls; apply tr_vote_slot_lt_S; assumption | apply tr_raw_slot_lt_S with r; assumption].
          destruct Heq as [_ Ex]; pose proof (tr_vote_slot_bounds c0 p_par isB Hc0 Hpp) as Hb; cbv zeta in Hb; pose proof (tr_raw_slot_bounds r x Hr Hx) as Hb2; clear - Ex Hb Hb2; unfold ls in Ex; destruct isB; lia. }
        rewrite (proj2 (Nat.eqb_neq (tr_slot tp k0 ls) s0) Hne_s); exact (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp).
      + (* Consumer queues & bulk *)
        clear Fiss_eq Farr.
        intros k0 c0 Hk0 Hc0; cbv zeta; unfold st1; cbn [es_slots es_mbars es_roles upd_slot upd_mbar].
        assert (Hne_b : tr_bulk_slot tp k0 c0 <> s0).
        { intro Heq; unfold tr_bulk_slot, s0 in Heq; apply tr_slot_inj in Heq; [|pose proof (tr_bulk_slot_bounds c0 Hc0) as Hb; clear - Hb; lia | apply tr_raw_slot_lt_S with r; assumption].
          destruct Heq as [_ Ex]; pose proof (tr_bulk_slot_bounds c0 Hc0) as Hb; pose proof (tr_raw_slot_bounds r x Hr Hx) as Hb2; clear - Ex Hb Hb2; lia. }
        rewrite (proj2 (Nat.eqb_neq _ _) Hne_b).
        destruct (Q12 k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8); split_and; try assumption.
        * intros t ck sub Hpc; pose proof (C3 t ck sub Hpc) as C3'; destruct sub; try exact I;
            (intros mbf0 cvc Embf0 Hcvc q0; destruct (Nat.eqb_spec (tr_mfull tp k0 ((t * C + ck) mod SR)) (tr_mfull tp k_dst r)) as [Em_eq | Em_ne];
            [apply tr_mfull_inj in Em_eq; [|apply Nat.mod_upper_bound; pose proof (tr_HSR tp Hwf); unfold SR; lia | exact Hr];
             destruct Em_eq as [-> Er_eq]; injection Embf0 as <-; cbv zeta in C3'; rewrite Er_eq in C3'; exact (C3' mbf cvc Embf Hcvc q0)
            |exact (C3' mbf0 cvc Embf0 Hcvc q0)]).
        * intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0.
          assert (Hdom_st1 : raw_slot_vc_dom (rs_vc (es_roles st (tr_role k0 c0))) (es_slots st (tr_slot tp k0 x0)) (tr_role k0 c0) env_r ->
                             raw_slot_vc_dom (rs_vc (es_roles st (tr_role k0 c0))) (if tr_slot tp k0 x0 =? s0 then sl1 else es_slots st (tr_slot tp k0 x0)) (tr_role k0 c0) env_r)
            by (intro Hd; destruct (Nat.eqb_spec (tr_slot tp k0 x0) s0) as [Heq|]; [unfold sl1, sl0; rewrite <- Heq; exact Hd | exact Hd]).
          unfold st1; cbn [es_slots upd_slot upd_mbar]; apply Hdom_st1; destruct (Nat.eqb_spec (tr_mfull tp k0 r0) (tr_mfull tp k_dst r)) as [Em_eq | Em_ne];
            [apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [-> ->]; injection Embf0 as <-; exact (C5 r p' Hr0 Hfen mbf Embf Hphf x0 Hx0)
            |exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0)].
  Qed.

  Lemma tr_inv_p1_prod_step : forall st p ppc cpc k a rest,
    tr_inv_body st p ppc cpc 1 ->
    k < NC ->
    prod_pc_head (ppc k) ->
    p (tr_prod k) = a :: rest ->
    (forall b ps th, a <> ActBarSync b ps th) ->
    (forall ps th, a <> ActClusterSync ps th) ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> tr_inv st' (set_prog p (tr_prod k) rest)).
  Proof.
    intros st p ppc cpc k a rest Hinv Hk Hhd Hp Hnb Hncs.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    pose proof (ti_progs_prod _ _ _ _ _ Hinv k Hk) as Hacts.
    pose proof (ti_ppc_wf _ _ _ _ _ Hinv k Hk) as Hpwf.
    destruct (Q1 k Hk) as [Hni Hnd].
    rewrite Hp in Hacts.
    destruct (ppc k) as [rem | idx ie | | | | rem | g sub | d sub | rem | | ] eqn:Epc;
      try (cbn [tpp_in_init] in Hni; discriminate);
      try (cbn [prod_pc_acts] in Hacts; discriminate).
    - (* TPPPre rem *)
      destruct rem as [|a0 rem']; [cbn in Hhd; contradiction|].
      cbn [prod_pc_acts app] in Hacts; injection Hacts as -> ->.
      cbn [ppc_wf forallb] in Hpwf; apply andb_prop in Hpwf as [Ha0 Hrem].
      eapply tr_inv_p1_scalar_prod with (pc' := TPPPre rem'); try exact Hinv; try exact Hk; try exact Hp; try exact Ha0;
        intros; rewrite ?Epc; cbn; try reflexivity; try exact Hrem; try discriminate.
    - (* TPPChunk g sub *)
      destruct Hpwf as [Hg Hsub_wf].
      set (r := g mod SR). set (q := g / SR).
      assert (Hr : r < SR) by (unfold r; apply Nat.mod_upper_bound; pose proof (tr_HSR tp Hwf); unfold SR; lia).
      destruct sub as [rem | | rem | | | | | rem].
      + (* TPPre rem *)
        destruct rem as [|a0 rem']; [cbn in Hhd; contradiction|].
        cbn [prod_pc_acts app] in Hacts; injection Hacts as -> ->.
        cbn [forallb] in Hsub_wf; apply andb_prop in Hsub_wf as [Ha0 Hrem].
        eapply tr_inv_p1_scalar_prod with (pc' := TPPChunk g (TPPre rem')); try exact Hinv; try exact Hk; try exact Hp; try exact Ha0;
          intros; rewrite ?Epc; cbn; try reflexivity; try (split; assumption); try discriminate.
      + (* TPWait *)
        cbn [prod_pc_acts] in Hacts; fold r q in Hacts; injection Hacts as -> ->.
        destruct (Q5 k r Hk Hr) as (mbe & Embe & Eia & Efi & Etx & Eiss & Ecmp & Evis & Earrb & Earr_eq & Earr_lt & Est_le & Ecvcs & Epe0 & _).
        destruct (Q6 k r Hk Hr) as (mbf & Embf & _ & _ & _ & Fpf_le & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fent & _).
        rewrite Epc in Est_le, Fpf_le; unfold tpp_started, tpp_exp in Est_le, Fpf_le; cbn [tpp_g tpp_past_wait tpp_past_exp andb] in Est_le, Fpf_le; rewrite ?andb_false_r in Est_le, Fpf_le.
        assert (Hrev_g : rev_of SR g r = q) by (clear; unfold rev_of, r, q; rewrite Nat.ltb_irrefl; lia).
        rewrite Hrev_g in Est_le, Fpf_le; cbn [Nat.add] in Est_le, Fpf_le.
        assert (Hpe_le_q : mb_phase mbe <= q).
        { destruct (Earrb 0 ltac:(lia)) as [H1 _]; destruct (cpc_counters_order (cpc k 0) r Hr) as (_ & H2 & H3); pose proof (Fent 0 ltac:(lia)) as H4; clear - Fpf_le H1 H2 H3 H4; lia. }
        assert (Hwf_a : act_wf st (ActMbarTryWait (tr_prod k) (tr_mempty tp k r) (negb (Nat.odd q)) true) = true).
        { apply tr_act_wf_simple with tp; [exact (ti_n_roles _ _ _ _ _ Hinv) | exact (ti_n_slots _ _ _ _ _ Hinv) | exact (ti_threads _ _ _ _ _ Hinv) | clear - Hk; unfold tr_prod, tr_role, tr_n_roles_cta; lia]. }
        unfold epoch_step_outcome, epoch_step; rewrite Hwf_a; cbn [negb epoch_step_core]; rewrite Embe, (Evis (tr_prod k) ltac:(clear - Hk; unfold tr_prod, tr_role, tr_n_roles_cta; lia)).
        destruct (Bool.eqb (Nat.odd (mb_phase mbe)) (negb (Nat.odd q))) eqn:Epar; [split; [discriminate | intros ? H; discriminate]|].
        assert (Hpe_eq : mb_phase mbe = q).
        { assert (Hodd : Nat.odd (mb_phase mbe) = Nat.odd q) by (destruct (Nat.odd (mb_phase mbe)), (Nat.odd q); cbn in Epar; congruence).
          destruct (Nat.eq_dec (mb_phase mbe) q); [assumption|].
          assert (Eq_s : q = S (mb_phase mbe)) by (clear - Est_le Hpe_le_q n; lia); rewrite Eq_s, Nat.odd_succ, <- Nat.negb_odd in Hodd.
          destruct (Nat.odd (mb_phase mbe)); cbn in Hodd; discriminate. }
        set (pc' := TPPChunk g (TPMid (trp_prod_chunk_mid P k g))).
        assert (Hwf' : ppc_wf k pc') by (split; [exact Hg | apply (trp_Hprod_chunk_mid tp P Hpok k g Hk Hg)]).
        assert (Hst_pc' : forall r0, r0 < SR -> tpp_started pc' r0 = if r0 =? r then S q else tpp_started (ppc k) r0).
        { intros r0 Hr0; rewrite Epc; unfold pc', tpp_started; cbn [tpp_g tpp_past_wait andb]; rewrite ?andb_true_r, ?andb_false_r; fold r.
          destruct (Nat.eqb_spec r0 r) as [->|Hner]; [rewrite Nat.eqb_refl, Hrev_g; lia | rewrite (proj2 (Nat.eqb_neq r r0) ltac:(lia)); lia]. }
        clear Earr_eq Earr_lt Earrb.
        destruct (mb_phase mbe) as [|prev] eqn:Epe.
        * split; [discriminate | intros st' Hs'; injection Hs' as <-].
          eapply tr_inv_p1_vc_bump_prod with (st := st) (pc' := pc') (vc' := rs_vc (es_roles st (tr_prod k))); try exact Hinv; try exact Hk; try exact Hwf';
            try reflexivity; try discriminate; try (intros; lia).
          -- destruct (es_roles st (tr_prod k)); reflexivity.
          -- intros r0 Hr0; rewrite Epc; cbn; repeat split; reflexivity.
          -- intros r0 Hr0 mbe0 Embe0; rewrite (Hst_pc' r0 Hr0); destruct (Nat.eqb_spec r0 r) as [->|Hner].
             ++ rewrite Embe in Embe0; injection Embe0 as <-; rewrite Epe; split; [lia | intros p' cvc Hp'; lia].
             ++ destruct (Q5 k r0 Hk Hr0) as (mbe1 & Embe1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hle1 & _ & _ & _ & _ & Hc1).
                rewrite Embe1 in Embe0; injection Embe0 as <-; split; [exact Hle1 | intros p' cvc Hp' Hcvc Hst1 Hsp1; exact (proj1 (Hc1 p' cvc Hp' Hcvc) Hst1 Hsp1)].
        * destruct (Ecvcs prev ltac:(lia)) as [cvc Hcvc]; rewrite Hcvc.
          split; [discriminate | intros st' Hs'; injection Hs' as <-].
          eapply tr_inv_p1_vc_bump_prod with (st := st) (pc' := pc') (vc' := vc_join (rs_vc (es_roles st (tr_prod k))) cvc); try exact Hinv; try exact Hk; try exact Hwf';
            try reflexivity; try discriminate; try (intros; apply vc_join_ge_l).
          -- intros q0 Hne0; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq q0 (tr_prod k)) Hne0); reflexivity.
          -- cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity.
          -- intros r0 Hr0; rewrite Epc; cbn; repeat split; reflexivity.
          -- intros r0 Hr0 mbe0 Embe0; rewrite (Hst_pc' r0 Hr0); destruct (Nat.eqb_spec r0 r) as [->|Hner].
             ++ rewrite Embe in Embe0; injection Embe0 as <-; rewrite Epe; split; [lia|].
                intros p' cvc0 Hp' Hcvc0 _ Hsp q0; assert (Ep' : p' = prev) by lia; subst p'; rewrite Hcvc in Hcvc0; injection Hcvc0 as <-; apply vc_join_ge_r.
             ++ destruct (Q5 k r0 Hk Hr0) as (mbe1 & Embe1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hle1 & _ & _ & _ & _ & Hc1).
                rewrite Embe1 in Embe0; injection Embe0 as <-; split; [exact Hle1|].
                intros p' cvc0 Hp' Hcvc0 Hst1 Hsp1 q0; pose proof (proj1 (Hc1 p' cvc0 Hp' Hcvc0) Hst1 Hsp1 q0); pose proof (vc_join_ge_l (rs_vc (es_roles st (tr_prod k))) cvc q0); lia.
      + (* TPMid rem *)
        destruct rem as [|a0 rem']; [cbn in Hhd; contradiction|].
        cbn [prod_pc_acts app] in Hacts; injection Hacts as -> ->.
        cbn [forallb] in Hsub_wf; apply andb_prop in Hsub_wf as [Ha0 Hrem].
        eapply tr_inv_p1_scalar_prod with (pc' := TPPChunk g (TPMid rem')); try exact Hinv; try exact Hk; try exact Hp; try exact Ha0;
          intros; rewrite ?Epc; cbn; try reflexivity; try (split; assumption); try discriminate.
      + (* TPExp *)
        cbn [prod_pc_acts] in Hacts; fold r q in Hacts; injection Hacts as -> ->.
        destruct (Q5 k r Hk Hr) as (mbe & Embe & _ & _ & _ & _ & _ & _ & Earrb & _ & _ & Est_le & _).
        destruct (Q6 k r Hk Hr) as (mbf & Embf & Fia & Ffi & Fvis & Fpf_le & Fexp_le & Farr & Fra_le & Fra_hi & Fob_le & Fob_hi & Fpb_b & Fiss_eq & Fslots & Fcmp_le & Ftx0 & Ftx1 & Fent & Fcvcs).
        rewrite Epc in Est_le, Fpf_le, Fexp_le, Farr, Ftx0, Ftx1; unfold tpp_started, tpp_exp in Est_le, Fpf_le, Fexp_le, Farr, Ftx0, Ftx1; cbn [tpp_g tpp_past_wait tpp_past_exp andb] in Est_le, Fpf_le, Fexp_le, Farr, Ftx0, Ftx1;
          rewrite ?andb_true_r in Est_le; rewrite ?andb_false_r in Fpf_le, Fexp_le, Farr, Ftx0, Ftx1; fold r in Est_le; rewrite Nat.eqb_refl in Est_le.
        assert (Hrev_g : rev_of SR g r = q) by (clear; unfold rev_of, r, q; rewrite Nat.ltb_irrefl; lia).
        rewrite Hrev_g in Est_le, Fpf_le, Fexp_le, Farr, Ftx0, Ftx1.
        assert (Hpf_eq : mb_phase mbf = q).
        { destruct (Earrb 0 ltac:(lia)) as [H1 _]; destruct (cpc_counters_order (cpc k 0) r Hr) as (_ & H2 & H3); pose proof (Fent 0 ltac:(lia)) as H4; clear - Est_le Fpf_le H1 H2 H3 H4; lia. }
        destruct (Ftx0 ltac:(clear - Hpf_eq; lia)) as [Hptx0 Hcmp0].
        assert (Harr0 : mb_arrived mbf = 0) by (clear - Farr Hpf_eq; lia).
        assert (Hwf_a : act_wf st (ActMbarExpectTx (tr_prod k) (tr_mfull tp k r) (tr_full_tx tp) true) = true).
        { apply tr_act_wf_simple with tp; [exact (ti_n_roles _ _ _ _ _ Hinv) | exact (ti_n_slots _ _ _ _ _ Hinv) | exact (ti_threads _ _ _ _ _ Hinv) | clear - Hk; unfold tr_prod, tr_role, tr_n_roles_cta; lia]. }
        set (mb1 := mk_mbar_record (mb_init_arrivals mbf) (mb_init_role mbf) (mb_init_vc mbf) (mb_fenced_init mbf)
                      (mb_phase mbf) (mb_arrived mbf + 1) (mb_pending_tx mbf + tr_full_tx tp)
                      (mb_issued_tmas mbf) (mb_completed_tmas mbf)
                      (vc_join (mb_phase_vc mbf) (rs_vc (es_roles st (tr_prod k))))
                      (mb_phase_slots mbf) (mb_completed_vcs mbf)).
        assert (Htx_nz : tr_full_tx tp <> 0) by (clear; unfold tr_full_tx; case (tr_clustered tp); lia).
        assert (Hs1 : epoch_step st (ActMbarExpectTx (tr_prod k) (tr_mfull tp k r) (tr_full_tx tp) true) = Some (upd_mbar st (tr_mfull tp k r) mb1)).
        { rewrite epoch_step_unfold_wf by exact Hwf_a; cbn [epoch_step_core]; unfold mb1; rewrite Embf, (Fvis (tr_prod k) ltac:(clear - Hk; unfold tr_prod, tr_role, tr_n_roles_cta; lia)), Harr0, Fia, Hptx0; cbn [negb andb Nat.add Nat.eqb Nat.leb].
          unfold mbar_maybe_complete; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas].
          rewrite (proj2 (Nat.eqb_neq (tr_full_tx tp) 0) Htx_nz); cbn [andb Nat.eqb]; reflexivity. }
        destruct (epoch_step_outcome_of_some _ _ _ Hs1) as [Hne Huniq].
        split; [exact Hne | intros st' Hs'; rewrite (Huniq st' Hs')].
        clear mbe Embe Earrb Est_le Hwf_a Htx_nz Hs1 Hne Huniq Hs' Farr.
        set (ppc' := fun k0 => if k0 =? k then TPPChunk g TPTma0 else ppc k0).
        exists ppc', cpc, 1; constructor; cbn [es_n_roles es_n_slots es_role_threads es_roles es_slots es_bars es_syncs es_unfenced upd_mbar];
          try exact (ti_n_roles _ _ _ _ _ Hinv); try exact (ti_n_slots _ _ _ _ _ Hinv);
          try exact (ti_threads _ _ _ _ _ Hinv); try exact (ti_cpc_wf _ _ _ _ _ Hinv);
          try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
        * intros k0 Hk0; unfold set_prog, ppc'; destruct (Nat.eqb_spec k0 k) as [->|Hne0];
            [rewrite Nat.eqb_refl; reflexivity
            |rewrite (proj2 (Nat.eqb_neq (tr_prod k0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0)].
        * intros k0 c0 Hk0 Hc0; unfold set_prog;
            rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia));
            exact (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0).
        * intros r0 Hr0; unfold set_prog;
            rewrite (proj2 (Nat.eqb_neq r0 (tr_prod k)) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta in *; lia));
            exact (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
        * intros k0 Hk0; unfold ppc'; destruct (Nat.eqb_spec k0 k) as [->|]; [split; [exact Hg | exact I] | exact (ti_ppc_wf _ _ _ _ _ Hinv k0 Hk0)].
        * intros _; split_and; try exact Q2; try exact Q3; try exact Q7; try exact Q9; try exact Q10; try exact Q11; try exact Q13.
          -- intros k0 Hk0; unfold ppc'; destruct (Nat.eqb_spec k0 k) as [->|]; [split; [reflexivity | discriminate] | exact (Q1 k0 Hk0)].
          -- intros m0 Hm0; cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq m0 (tr_mfull tp k r)) (proj1 (Hm0 k r Hk Hr))); exact (Q4 m0 Hm0).
          -- intros k0 r0 Hk0 Hr0; cbn [es_mbars upd_mbar].
             rewrite (proj2 (Nat.eqb_neq (tr_mempty tp k0 r0) (tr_mfull tp k r)) ltac:(intro H; symmetry in H; exact (tr_mfull_neq_mempty k r k0 r0 Hr Hr0 H))).
             destruct (Q5 k0 r0 Hk0 Hr0) as (mbe0 & Embe0 & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
             assert (Hst_eq : tpp_started (ppc' k0) r0 = tpp_started (ppc k0) r0)
               by (unfold ppc'; destruct (Nat.eqb_spec k0 k) as [->|]; [rewrite Epc; reflexivity | reflexivity]).
             exists mbe0; split; [exact Embe0 | cbv zeta; rewrite Hst_eq; split_and; try assumption].
             ++ intros c Hc HarrL mbf0 Embf0 Hphf x0 Hx0; destruct (Nat.eqb_spec (tr_mfull tp k0 r0) (tr_mfull tp k r)) as [Em_eq | Em_ne];
                  [apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [-> ->]; injection Embf0 as <-; exact (E13 c Hc HarrL mbf Embf Hphf x0 Hx0)
                  |exact (E13 c Hc HarrL mbf0 Embf0 Hphf x0 Hx0)].
             ++ intros Hcl c Hc HarrR mbf0 Embf0 Hphf x0 Hx0; destruct (Nat.eqb_spec (tr_mfull tp (1 - k0) r0) (tr_mfull tp k r)) as [Em_eq | Em_ne];
                  [apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [Ek_eq ->]; injection Embf0 as <-; rewrite <- Ek_eq in Embf; exact (E14 Hcl c Hc HarrR mbf Embf Hphf x0 Hx0)
                  |exact (E14 Hcl c Hc HarrR mbf0 Embf0 Hphf x0 Hx0)].
             ++ intros p' cvc Hp' Hcvc; destruct (E15 p' cvc Hp' Hcvc) as (A1 & A2 & A3); split_and; [exact A1 | |].
                ** intros c Hc Hfen mbf0 Embf0 Hphf x0 Hx0; destruct (Nat.eqb_spec (tr_mfull tp k0 r0) (tr_mfull tp k r)) as [Em_eq | Em_ne];
                     [apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [-> ->]; injection Embf0 as <-; exact (A2 c Hc Hfen mbf Embf Hphf x0 Hx0)
                     |exact (A2 c Hc Hfen mbf0 Embf0 Hphf x0 Hx0)].
                ** intros Hcl c Hc Hfen mbf0 Embf0 Hphf x0 Hx0; destruct (Nat.eqb_spec (tr_mfull tp (1 - k0) r0) (tr_mfull tp k r)) as [Em_eq | Em_ne];
                     [apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [Ek_eq ->]; injection Embf0 as <-; rewrite <- Ek_eq in Embf; exact (A3 Hcl c Hc Hfen mbf Embf Hphf x0 Hx0)
                     |exact (A3 Hcl c Hc Hfen mbf0 Embf0 Hphf x0 Hx0)].
          -- intros k0 r0 Hk0 Hr0; cbn [es_mbars upd_mbar].
             assert (Hlegs_eq : tpp_leg_rawA (ppc' k0) r0 = tpp_leg_rawA (ppc k0) r0 /\ tpp_leg_ownB (ppc' k0) r0 = tpp_leg_ownB (ppc k0) r0 /\ tpp_leg_peerB (ppc' (1 - k0)) r0 = tpp_leg_peerB (ppc (1 - k0)) r0)
               by (unfold ppc'; split_and; [destruct (Nat.eqb_spec k0 k) as [->|]; [rewrite Epc; reflexivity | reflexivity] | destruct (Nat.eqb_spec k0 k) as [->|]; [rewrite Epc; reflexivity | reflexivity] | destruct (Nat.eqb_spec (1 - k0) k) as [->|]; [rewrite Epc; reflexivity | reflexivity]]).
             destruct Hlegs_eq as (L1 & L2 & L3).
             destruct (Nat.eqb_spec (tr_mfull tp k0 r0) (tr_mfull tp k r)) as [Em_eq | Em_ne].
             ++ apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [-> ->].
                exists mb1; split; [reflexivity | cbv zeta; unfold mb1; cbn [mb_init_arrivals mb_fenced_init mb_phase mb_arrived mb_issued_tmas mb_phase_slots mb_completed_tmas mb_pending_tx mb_completed_vcs mb_init_role mb_init_vc]].
                rewrite L1, L2, L3; unfold ppc'; rewrite Nat.eqb_refl; unfold tpp_exp; cbn [tpp_g tpp_past_exp andb]; rewrite ?andb_true_r; fold r; rewrite Nat.eqb_refl, Hrev_g.
                split_and;
                  [exact Fia | exact Ffi | exact Fvis | clear - Hpf_eq; lia | clear - Hpf_eq; lia | clear - Hpf_eq Harr0; lia
                  |exact Fra_le | exact Fra_hi | exact Fob_le | exact Fob_hi | exact Fpb_b | exact Fiss_eq | exact Fslots
                  |exact Fcmp_le | clear - Hpf_eq; lia | clear - Hptx0 Hcmp0; lia | exact Fent | exact Fcvcs].
             ++ destruct (Q6 k0 r0 Hk0 Hr0) as (mbf0 & Embf0 & R).
                assert (Hexp_same : tpp_exp (ppc' k0) r0 = tpp_exp (ppc k0) r0).
                { unfold ppc'; destruct (Nat.eqb_spec k0 k) as [->|]; [|reflexivity].
                  rewrite Epc; unfold tpp_exp; cbn [tpp_g tpp_past_exp andb]; rewrite ?andb_true_r, ?andb_false_r; fold r.
                  rewrite (proj2 (Nat.eqb_neq r r0) ltac:(intro H; subst; exact (Em_ne eq_refl))); lia. }
                exists mbf0; split; [exact Embf0 | cbv zeta; rewrite Hexp_same, L1, L2, L3; exact R].
          -- intros k0 r0 x0 Hk0 Hr0 Hx0; cbv zeta; destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [Hsf0 Hq80]; split; [exact Hsf0|].
             intros mbf0 Embf0; cbv zeta; cbn [es_mbars upd_mbar] in Embf0.
             assert (Hleg_same : raw_leg_of ppc' k0 r0 x0 = raw_leg_of ppc k0 r0 x0).
             { unfold raw_leg_of, ppc'; destruct (Nat.eqb_spec x0 (tr_rawA_loc tp r0)).
               - destruct (Nat.eqb_spec k0 k) as [->|]; [rewrite Epc; reflexivity | reflexivity].
               - case (tr_clustered tp).
                 + destruct (Nat.eqb_spec x0 (tr_rawB_of_loc tp k0 r0));
                     [destruct (Nat.eqb_spec k0 k) as [->|]; [rewrite Epc; reflexivity | reflexivity]
                     |destruct (Nat.eqb_spec (1 - k0) k) as [->|]; [rewrite Epc; reflexivity | reflexivity]].
                 + destruct (Nat.eqb_spec k0 k) as [->|]; [rewrite Epc; reflexivity | reflexivity]. }
             rewrite Hleg_same; destruct (Nat.eqb_spec (tr_mfull tp k0 r0) (tr_mfull tp k r)) as [Em_eq | Em_ne];
               [apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [-> ->]; injection Embf0 as <-; exact (Hq80 mbf Embf)
               |exact (Hq80 mbf0 Embf0)].
          -- intros k0 c0 Hk0 Hc0; cbv zeta; destruct (Q12 k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8); split_and; try assumption.
             ++ intros t ck sub0 Hpc0; pose proof (C3 t ck sub0 Hpc0) as C3'; destruct sub0; try exact I;
                  (intros mbf0 cvc Embf0 Hcvc q0; cbn [es_mbars upd_mbar] in Embf0;
                  destruct (Nat.eqb_spec (tr_mfull tp k0 ((t * C + ck) mod SR)) (tr_mfull tp k r)) as [Em_eq | Em_ne];
                  [apply tr_mfull_inj in Em_eq; [|apply Nat.mod_upper_bound; pose proof (tr_HSR tp Hwf); unfold SR; lia | exact Hr];
                   destruct Em_eq as [-> Er_eq]; injection Embf0 as <-; cbv zeta in C3'; rewrite Er_eq in C3'; exact (C3' mbf cvc Embf Hcvc q0)
                  |exact (C3' mbf0 cvc Embf0 Hcvc q0)]).
             ++ intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; cbn [es_mbars upd_mbar] in Embf0;
                  destruct (Nat.eqb_spec (tr_mfull tp k0 r0) (tr_mfull tp k r)) as [Em_eq | Em_ne];
                  [apply tr_mfull_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [-> ->]; injection Embf0 as <-; exact (C5 r p' Hr0 Hfen mbf Embf Hphf x0 Hx0)
                  |exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0)].
      + (* TPTma0 *)
        cbn [prod_pc_acts] in Hacts; unfold tr_prod_tma_acts in Hacts; fold r in Hacts.
        assert (Hacts0 : a = ActMbarTmaIssue (tr_prod k) (tr_mfull tp k r) [tr_slot tp k (tr_rawA_loc tp r)] /\
                         rest = prod_pc_acts k (TPPChunk g TPTma1))
          by (case_eq (tr_clustered tp); intros Hcl; rewrite Hcl in Hacts; cbn [prod_pc_acts app] in Hacts |- *; rewrite ?Hcl; fold r; injection Hacts as -> ->; split; reflexivity).
        destruct Hacts0 as [-> Hrest0].
        assert (Hrev_g : rev_of SR g r = q) by (unfold rev_of, r, q; rewrite Nat.ltb_irrefl; lia).
        eapply tr_inv_p1_tma_issue with (k := k) (k_dst := k) (r := r) (x := tr_rawA_loc tp r) (q := q) (pc' := TPPChunk g TPTma1);
          try exact Hinv; try exact Hk; try exact Hr; try (left; reflexivity); try reflexivity; try discriminate; try (split; [exact Hg | exact I]); try (symmetry; exact Hrest0).
        * unfold tr_raw_stage_slots; case (tr_clustered tp); cbn; left; reflexivity.
        * rewrite Epc; unfold tpp_started; cbn [tpp_g tpp_past_wait andb]; rewrite ?andb_true_r; fold r; rewrite Nat.eqb_refl, Hrev_g; lia.
        * rewrite tr_raw_leg_eq_rawA, Epc; unfold tpp_leg_rawA; cbn [tpp_g tpp_issued_rawA andb]; rewrite ?andb_false_r, Hrev_g; lia.
        * intros r0 Hr0; rewrite Epc; split; reflexivity.
        * intros k0 r0 x0 Hk0 Hr0 Hx0; unfold raw_leg_of.
          destruct (Nat.eqb_spec k0 k) as [->|Hnek]; [|cbn [andb]; destruct (Nat.eqb_spec x0 (tr_rawA_loc tp r0)); [reflexivity | case_eq (tr_clustered tp); intros Hcl; [destruct (Nat.eqb_spec x0 (tr_rawB_of_loc tp k0 r0)); [reflexivity | destruct (Nat.eqb_spec (1 - k0) k) as [->|]; [rewrite Epc; reflexivity | reflexivity]] | reflexivity]]].
          cbn [andb]; destruct (Nat.eqb_spec x0 (tr_rawA_loc tp r0)) as [->|Hnex].
          -- rewrite Epc; unfold tpp_leg_rawA; cbn [tpp_g tpp_issued_rawA andb]; rewrite ?andb_true_r, ?andb_false_r; fold r.
             destruct (Nat.eqb_spec r0 r) as [->|Hner]; [rewrite (Nat.eqb_refl r), (Nat.eqb_refl (tr_rawA_loc tp r)), Hrev_g; cbn [andb]; lia | rewrite (proj2 (Nat.eqb_neq r r0) ltac:(lia)); cbn [andb]; lia].
          -- assert (Hfls : ((r0 =? r) && (x0 =? tr_rawA_loc tp r)) = false)
               by (destruct (Nat.eqb_spec r0 r) as [->|]; [rewrite (proj2 (Nat.eqb_neq x0 (tr_rawA_loc tp r)) Hnex); reflexivity | reflexivity]).
             rewrite Hfls; case_eq (tr_clustered tp); intros Hcl;
               [destruct (Nat.eqb_spec x0 (tr_rawB_of_loc tp k r0)); [rewrite Epc; reflexivity | destruct (Nat.eqb_spec (1 - k) k) as [->|]; [rewrite Epc; reflexivity | reflexivity]]
               |rewrite Epc; reflexivity].
        * intros r0 Hr0; rewrite Epc; unfold tpp_leg_rawA, tpp_leg_ownB, tpp_leg_peerB; cbn [tpp_g tpp_issued_rawA tpp_issued_ownB tpp_issued_peerB andb]; rewrite ?andb_true_r, ?andb_false_r, Nat.eqb_refl; cbn [negb andb]; fold r; clear - r.
          destruct (Nat.eqb_spec r0 r) as [->|Hner];
            [rewrite (Nat.eqb_refl r); split_and; [lia | lia | lia | lia | lia | intros _; split_and; reflexivity | lia | intros _; lia]
            |rewrite (proj2 (Nat.eqb_neq r r0) ltac:(lia)); split_and; [lia | lia | lia | lia | lia | lia | lia | intros _; lia]].
      + (* TPTma1 *)
        cbn [prod_pc_acts] in Hacts; fold r in Hacts.
        set (x1 := if tr_clustered tp then tr_rawB_of_loc tp k r else tr_rawB0_loc tp r).
        set (pc1 := if tr_clustered tp then TPPChunk g TPTma2 else TPPChunk g (TPPost (trp_prod_chunk_post P k g))).
        assert (Hacts1 : a = ActMbarTmaIssue (tr_prod k) (tr_mfull tp k r) [tr_slot tp k x1] /\ rest = prod_pc_acts k pc1)
          by (unfold x1, pc1; case_eq (tr_clustered tp); intros Hcl; rewrite Hcl in Hacts; cbn [prod_pc_acts app] in Hacts |- *; fold r; injection Hacts as -> ->; split; reflexivity).
        destruct Hacts1 as [-> Hrest1].
        assert (Hrev_g : rev_of SR g r = q) by (unfold rev_of, r, q; rewrite Nat.ltb_irrefl; lia).
        assert (Hwf1 : ppc_wf k pc1).
        { unfold pc1; case_eq (tr_clustered tp); intros Hcl; [split; [exact Hg | exact Hcl] | split; [exact Hg | apply (trp_Hprod_chunk_post tp P Hpok k g Hk Hg)]]. }
        assert (Hx1_in : In x1 (tr_raw_stage_slots tp r)).
        { unfold x1, tr_raw_stage_slots, tr_rawB_of_loc; case_eq (tr_clustered tp); intros Hcl; [destruct (k =? 0); cbn; auto | cbn; auto]. }
        assert (Hx1_neA : x1 <> tr_rawA_loc tp r).
        { unfold x1, tr_rawA_loc, tr_rawB_of_loc, tr_rawB0_loc, tr_rawB1_loc; case_eq (tr_clustered tp); intros Hcl; [destruct (k =? 0); unfold SR in *; lia | unfold SR in *; lia]. }
        eapply tr_inv_p1_tma_issue with (k := k) (k_dst := k) (r := r) (x := x1) (q := q) (pc' := pc1);
          try exact Hinv; try exact Hk; try exact Hr; try exact Hx1_in; try (left; reflexivity); try exact Hwf1; try (symmetry; exact Hrest1).
        * unfold pc1; case (tr_clustered tp); reflexivity.
        * unfold pc1; case (tr_clustered tp); discriminate.
        * rewrite Epc; unfold tpp_started; cbn [tpp_g tpp_past_wait andb]; rewrite ?andb_true_r; fold r; rewrite Nat.eqb_refl, Hrev_g; lia.
        * unfold x1; rewrite (tr_raw_leg_eq_ownB _ _ _ Hr), Epc; unfold tpp_leg_ownB; cbn [tpp_g tpp_issued_ownB andb]; rewrite ?andb_false_r, Hrev_g; lia.
        * intros r0 Hr0; unfold pc1; rewrite Epc; case (tr_clustered tp); split; reflexivity.
        * intros k0 r0 x0 Hk0 Hr0 Hx0; unfold raw_leg_of, pc1.
          destruct (Nat.eqb_spec k0 k) as [->|Hnek].
          -- cbn [andb].
             destruct (Nat.eqb_spec x0 (tr_rawA_loc tp r0)) as [->|HneA].
             ++ assert (Hfls : ((r0 =? r) && (tr_rawA_loc tp r0 =? x1)) = false)
                  by (destruct (Nat.eqb_spec r0 r) as [->|]; [rewrite (proj2 (Nat.eqb_neq _ _) ltac:(intro H; exact (Hx1_neA (eq_sym H)))); reflexivity | reflexivity]).
                rewrite Hfls, Epc; case (tr_clustered tp); reflexivity.
             ++ case_eq (tr_clustered tp); intros Hcl.
                ** destruct (Nat.eqb_spec x0 (tr_rawB_of_loc tp k r0)) as [->|HneB].
                   --- rewrite Epc; unfold tpp_leg_ownB; cbn [tpp_g tpp_issued_ownB andb]; rewrite ?andb_true_r, ?andb_false_r; fold r.
                       destruct (Nat.eqb_spec r0 r) as [->|Hner]; [unfold x1; rewrite Hcl, (Nat.eqb_refl r), (Nat.eqb_refl (tr_rawB_of_loc tp k r)), Hrev_g; cbn [andb]; lia | rewrite (proj2 (Nat.eqb_neq r r0) ltac:(lia)); cbn [andb]; lia].
                   --- assert (Hfls : ((r0 =? r) && (x0 =? x1)) = false)
                         by (destruct (Nat.eqb_spec r0 r) as [->|]; [unfold x1; rewrite Hcl, (proj2 (Nat.eqb_neq _ _) HneB); reflexivity | reflexivity]).
                       rewrite Hfls; destruct (Nat.eqb_spec (1 - k) k) as [->|]; [rewrite Epc; reflexivity | reflexivity].
                ** rewrite Epc; unfold tpp_leg_ownB; cbn [tpp_g tpp_issued_ownB andb]; rewrite ?andb_true_r, ?andb_false_r; fold r.
                   assert (Ex0 : x0 = tr_rawB0_loc tp r0) by (unfold tr_raw_stage_slots in Hx0; rewrite Hcl in Hx0; destruct Hx0 as [Heq|[Heq|[]]]; [exfalso; exact (HneA (eq_sym Heq)) | symmetry; exact Heq]).
                   subst x0; destruct (Nat.eqb_spec r0 r) as [->|Hner]; [unfold x1; rewrite Hcl, (Nat.eqb_refl r), (Nat.eqb_refl (tr_rawB0_loc tp r)), Hrev_g; cbn [andb]; lia | rewrite (proj2 (Nat.eqb_neq r r0) ltac:(lia)); cbn [andb]; lia].
          -- cbn [andb].
             destruct (Nat.eqb_spec x0 (tr_rawA_loc tp r0)); [reflexivity|].
             case_eq (tr_clustered tp); intros Hcl; [|reflexivity].
             destruct (Nat.eqb_spec x0 (tr_rawB_of_loc tp k0 r0)); [reflexivity|].
             destruct (Nat.eqb_spec (1 - k0) k) as [->|]; [rewrite Epc; reflexivity | reflexivity].
        * intros r0 Hr0; unfold pc1, x1; rewrite Epc, Nat.eqb_refl; cbn [negb andb].
          case_eq (tr_clustered tp); intros Hcl; unfold tpp_leg_rawA, tpp_leg_ownB, tpp_leg_peerB; cbn [tpp_g tpp_issued_rawA tpp_issued_ownB tpp_issued_peerB andb];
            rewrite ?andb_true_r, ?andb_false_r; fold r; clear - r Hcl;
            (destruct (Nat.eqb_spec r0 r) as [->|Hner];
              [rewrite (Nat.eqb_refl r); split_and; [lia | lia | lia | lia | lia | lia | intros _; split_and; reflexivity | intros Hcl'; try congruence; lia]
              |rewrite (proj2 (Nat.eqb_neq r r0) ltac:(lia)); split_and; [lia | lia | lia | lia | lia | lia | lia | intros Hcl'; try congruence; lia]]).
      + (* TPTma2 *)
        cbn [ppc_wf] in Hsub_wf.
        cbn [prod_pc_acts] in Hacts; fold r in Hacts; injection Hacts as -> ->.
        assert (Hk_peer : 1 - k < NC) by (unfold NC, tr_n_ctas in *; rewrite Hsub_wf in *; lia).
        assert (Hrev_g : rev_of SR g r = q) by (unfold rev_of, r, q; rewrite Nat.ltb_irrefl; lia).
        set (x2 := tr_rawB_of_loc tp k r).
        set (pc2 := TPPChunk g (TPPost (trp_prod_chunk_post P k g))).
        assert (Hx2_in : In x2 (tr_raw_stage_slots tp r))
          by (unfold x2, tr_raw_stage_slots, tr_rawB_of_loc; rewrite Hsub_wf; destruct (k =? 0); cbn; auto).
        assert (Hx2_neA : x2 <> tr_rawA_loc tp r)
          by (unfold x2, tr_rawA_loc, tr_rawB_of_loc, tr_rawB0_loc, tr_rawB1_loc; destruct (k =? 0); unfold SR in *; lia).
        assert (Hx2_neB : x2 <> tr_rawB_of_loc tp (1 - k) r)
          by (unfold x2, tr_rawB_of_loc, tr_rawB0_loc, tr_rawB1_loc; unfold NC, tr_n_ctas in Hk; rewrite Hsub_wf in Hk; destruct k as [|[|?]]; cbn; unfold SR in *; lia).
        eapply tr_inv_p1_tma_issue with (k := k) (k_dst := 1 - k) (r := r) (x := x2) (q := q) (pc' := pc2);
          try exact Hinv; try exact Hk; try exact Hk_peer; try exact Hr; try exact Hx2_in;
          try (right; split; [exact Hsub_wf | reflexivity]);
          try (split; [exact Hg | apply (trp_Hprod_chunk_post tp P Hpok k g Hk Hg)]); try reflexivity; try discriminate.
        * rewrite Epc; unfold tpp_started; cbn [tpp_g tpp_past_wait andb]; rewrite ?andb_true_r; fold r; rewrite Nat.eqb_refl, Hrev_g; lia.
        * unfold raw_leg_of; rewrite (proj2 (Nat.eqb_neq x2 (tr_rawA_loc tp r)) Hx2_neA), Hsub_wf, (proj2 (Nat.eqb_neq x2 (tr_rawB_of_loc tp (1 - k) r)) Hx2_neB).
          replace (1 - (1 - k)) with k by (unfold NC, tr_n_ctas in Hk; rewrite Hsub_wf in Hk; lia).
          rewrite Epc; unfold tpp_leg_peerB; cbn [tpp_g tpp_issued_peerB andb]; rewrite ?andb_false_r, Hrev_g; lia.
        * intros r0 Hr0; rewrite Epc; split; reflexivity.
        * intros k0 r0 x0 Hk0 Hr0 Hx0; unfold raw_leg_of; rewrite Hsub_wf.
          destruct (Nat.eqb_spec x0 (tr_rawA_loc tp r0)) as [->|HneA].
          -- assert (Hfls : ((k0 =? 1 - k) && (r0 =? r) && (tr_rawA_loc tp r0 =? x2)) = false)
               by (destruct (Nat.eqb_spec k0 (1 - k)); [destruct (Nat.eqb_spec r0 r) as [->|]; [rewrite (proj2 (Nat.eqb_neq _ _) ltac:(intro H; exact (Hx2_neA (eq_sym H)))); reflexivity | reflexivity] | reflexivity]).
             rewrite Hfls; destruct (Nat.eqb_spec k0 k) as [->|]; [rewrite Epc; reflexivity | reflexivity].
          -- destruct (Nat.eqb_spec x0 (tr_rawB_of_loc tp k0 r0)) as [->|HneB].
             ++ assert (Hfls : ((k0 =? 1 - k) && (r0 =? r) && (tr_rawB_of_loc tp k0 r0 =? x2)) = false)
                  by (destruct (Nat.eqb_spec k0 (1 - k)) as [->|]; [destruct (Nat.eqb_spec r0 r) as [->|]; [rewrite (proj2 (Nat.eqb_neq _ _) ltac:(intro H; exact (Hx2_neB (eq_sym H)))); reflexivity | reflexivity] | reflexivity]).
                rewrite Hfls; destruct (Nat.eqb_spec k0 k) as [->|]; [rewrite Epc; reflexivity | reflexivity].
             ++ assert (H1k : (1 - k0 =? k) = (k0 =? 1 - k))
                  by (unfold NC, tr_n_ctas in *; rewrite Hsub_wf in *; destruct k as [|[|?]], k0 as [|[|?]]; cbn; try reflexivity; lia).
                rewrite H1k; destruct (Nat.eqb_spec k0 (1 - k)) as [->|Hnek]; [|reflexivity].
                replace (1 - (1 - k)) with k by (clear - Hk Hsub_wf; unfold NC, tr_n_ctas in Hk; rewrite Hsub_wf in Hk; lia).
                rewrite Epc; unfold pc2, tpp_leg_peerB; cbn [tpp_g tpp_issued_peerB andb]; rewrite ?andb_true_r, ?andb_false_r; fold r.
                assert (Ex0 : x0 = tr_rawB_of_loc tp k r0).
                { unfold tr_raw_stage_slots in Hx0; rewrite Hsub_wf in Hx0; unfold tr_rawB_of_loc in HneB |- *.
                  unfold NC, tr_n_ctas in Hk; rewrite Hsub_wf in Hk; destruct k as [|[|?]]; cbn in *; try lia;
                    destruct Hx0 as [Heq|[Heq|[Heq|[]]]]; try (exfalso; exact (HneA (eq_sym Heq))); try (exfalso; exact (HneB (eq_sym Heq))); symmetry; exact Heq. }
                subst x0; destruct (Nat.eqb_spec r0 r) as [->|Hner]; [unfold x2; rewrite (Nat.eqb_refl r), (Nat.eqb_refl (tr_rawB_of_loc tp k r)), Hrev_g; cbn [andb]; lia | rewrite (proj2 (Nat.eqb_neq r r0) ltac:(lia)); cbn [andb]; lia].
        * intros r0 Hr0; rewrite Epc; unfold pc2, tpp_leg_rawA, tpp_leg_ownB, tpp_leg_peerB; cbn [tpp_g tpp_issued_rawA tpp_issued_ownB tpp_issued_peerB andb]; rewrite ?andb_true_r, ?andb_false_r; fold r.
          rewrite (proj2 (Nat.eqb_neq (1 - k) k) ltac:(clear - Hk Hsub_wf; unfold NC, tr_n_ctas in Hk; rewrite Hsub_wf in Hk; lia)); cbn [negb andb].
          clear - r; destruct (Nat.eqb_spec r0 r) as [->|Hner];
            [rewrite (Nat.eqb_refl r); split_and; [lia | lia | lia | lia | lia | lia | lia | intros _; lia]
            |rewrite (proj2 (Nat.eqb_neq r r0) ltac:(lia)); split_and; [lia | lia | lia | lia | lia | lia | lia | intros _; lia]].
      + (* TPPost rem *)
        destruct rem as [|a0 rem']; [cbn in Hhd; contradiction|].
        cbn [prod_pc_acts app] in Hacts; injection Hacts as -> ->.
        cbn [forallb] in Hsub_wf; apply andb_prop in Hsub_wf as [Ha0 Hrem].
        eapply tr_inv_p1_scalar_prod with (pc' := TPPChunk g (TPPost rem')); try exact Hinv; try exact Hk; try exact Hp; try exact Ha0;
          intros; rewrite ?Epc; cbn; try reflexivity; try (split; assumption); try discriminate.
    - (* TPPTail d sub *)
      destruct Hpwf as [Hd Hsub_wf].
      set (qg := N + d). set (r := qg mod SR). set (q := qg / SR).
      assert (Hr : r < SR) by (unfold r; apply Nat.mod_upper_bound; pose proof (tr_HSR tp Hwf); unfold SR; lia).
      destruct sub as [rem | | rem].
      + (* TPTailPre rem *)
        destruct rem as [|a0 rem']; [cbn in Hhd; contradiction|].
        cbn [prod_pc_acts app] in Hacts; injection Hacts as -> ->.
        cbn [forallb] in Hsub_wf; apply andb_prop in Hsub_wf as [Ha0 Hrem].
        eapply tr_inv_p1_scalar_prod with (pc' := TPPTail d (TPTailPre rem')); try exact Hinv; try exact Hk; try exact Hp; try exact Ha0;
          intros; rewrite ?Epc; cbn; try reflexivity; try (split; assumption); try discriminate.
      + (* TPTailWait *)
        cbn [prod_pc_acts] in Hacts; fold qg r q in Hacts; injection Hacts as -> ->.
        destruct (Q5 k r Hk Hr) as (mbe & Embe & Eia & Efi & Etx & Eiss & Ecmp & Evis & Earrb & Earr_eq & Earr_lt & Est_le & Ecvcs & Epe0 & _).
        destruct (Q6 k r Hk Hr) as (mbf & Embf & _ & _ & _ & Fpf_le & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fent & _).
        rewrite Epc in Est_le, Fpf_le; unfold tpp_started, tpp_exp in Est_le, Fpf_le; cbn [tpp_g tpp_past_wait tpp_past_exp andb] in Est_le, Fpf_le; rewrite ?andb_false_r in Est_le, Fpf_le.
        assert (Hrev_n : rev_of SR N r = q) by (unfold r, q, qg; symmetry; apply rev_of_tail_eq; [unfold SR; exact (tr_HSR tp Hwf) | exact Hd]).
        rewrite Hrev_n in Est_le, Fpf_le; cbn [Nat.add] in Est_le, Fpf_le.
        assert (Hpe_le_q : mb_phase mbe <= q).
        { destruct (Earrb 0 ltac:(lia)) as [H1 _]; destruct (cpc_counters_order (cpc k 0) r Hr) as (_ & H2 & H3); pose proof (Fent 0 ltac:(lia)) as H4; clear - Fpf_le H1 H2 H3 H4; lia. }
        clear Earr_eq Earr_lt Earrb.
        assert (Hwf_a : act_wf st (ActMbarTryWait (tr_prod k) (tr_mempty tp k r) (negb (Nat.odd q)) true) = true).
        { apply tr_act_wf_simple with tp; [exact (ti_n_roles _ _ _ _ _ Hinv) | exact (ti_n_slots _ _ _ _ _ Hinv) | exact (ti_threads _ _ _ _ _ Hinv) | unfold tr_prod, tr_role, tr_n_roles_cta; lia]. }
        unfold epoch_step_outcome, epoch_step; rewrite Hwf_a; cbn [negb epoch_step_core]; rewrite Embe, (Evis (tr_prod k) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia)).
        destruct (Bool.eqb (Nat.odd (mb_phase mbe)) (negb (Nat.odd q))) eqn:Epar; [split; [discriminate | intros ? H; discriminate]|].
        assert (Hpe_eq : mb_phase mbe = q).
        { assert (Hodd : Nat.odd (mb_phase mbe) = Nat.odd q) by (destruct (Nat.odd (mb_phase mbe)), (Nat.odd q); cbn in Epar; congruence).
          destruct (Nat.eq_dec (mb_phase mbe) q); [assumption|].
          assert (Eq_s : q = S (mb_phase mbe)) by (clear - Est_le Hpe_le_q n; lia); rewrite Eq_s, Nat.odd_succ, <- Nat.negb_odd in Hodd.
          destruct (Nat.odd (mb_phase mbe)); cbn in Hodd; discriminate. }
        set (pc' := TPPTail d (TPTailPost (trp_prod_tail_post P k d))).
        assert (Hwf' : ppc_wf k pc') by (split; [exact Hd | apply (trp_Hprod_tail_post tp P Hpok k d Hk Hd)]).
        destruct (mb_phase mbe) as [|prev] eqn:Epe.
        * split; [discriminate | intros st' Hs'; injection Hs' as <-].
          eapply tr_inv_p1_vc_bump_prod with (st := st) (pc' := pc') (vc' := rs_vc (es_roles st (tr_prod k))); try exact Hinv; try exact Hk; try exact Hwf';
            try reflexivity; try discriminate; try (intros; lia).
          -- destruct (es_roles st (tr_prod k)); reflexivity.
          -- intros r0 Hr0; rewrite Epc; cbn; repeat split; reflexivity.
          -- intros r0 Hr0 mbe0 Embe0; destruct (Q5 k r0 Hk Hr0) as (mbe1 & Embe1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hle1 & _ & _ & _ & _ & Hc1).
             rewrite Embe1 in Embe0; injection Embe0 as <-; rewrite Epc in Hle1, Hc1; split; [exact Hle1 | intros p' cvc Hp' Hcvc Hst1 Hsp1; exact (proj1 (Hc1 p' cvc Hp' Hcvc) Hst1 Hsp1)].
        * destruct (Ecvcs prev ltac:(lia)) as [cvc Hcvc]; rewrite Hcvc.
          split; [discriminate | intros st' Hs'; injection Hs' as <-].
          eapply tr_inv_p1_vc_bump_prod with (st := st) (pc' := pc') (vc' := vc_join (rs_vc (es_roles st (tr_prod k))) cvc); try exact Hinv; try exact Hk; try exact Hwf';
            try reflexivity; try discriminate; try (intros; apply vc_join_ge_l).
          -- intros q0 Hne0; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq q0 (tr_prod k)) Hne0); reflexivity.
          -- cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity.
          -- intros r0 Hr0; rewrite Epc; cbn; repeat split; reflexivity.
          -- intros r0 Hr0 mbe0 Embe0; destruct (Q5 k r0 Hk Hr0) as (mbe1 & Embe1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hle1 & _ & _ & _ & _ & Hc1).
             rewrite Embe1 in Embe0; injection Embe0 as <-; rewrite Epc in Hle1, Hc1; split; [exact Hle1|].
             intros p' cvc0 Hp' Hcvc0 Hst1 Hsp1 q0; pose proof (proj1 (Hc1 p' cvc0 Hp' Hcvc0) Hst1 Hsp1 q0); pose proof (vc_join_ge_l (rs_vc (es_roles st (tr_prod k))) cvc q0); lia.
      + (* TPTailPost rem *)
        destruct rem as [|a0 rem']; [cbn in Hhd; contradiction|].
        cbn [prod_pc_acts app] in Hacts; injection Hacts as -> ->.
        cbn [forallb] in Hsub_wf; apply andb_prop in Hsub_wf as [Ha0 Hrem].
        eapply tr_inv_p1_scalar_prod with (pc' := TPPTail d (TPTailPost rem')); try exact Hinv; try exact Hk; try exact Hp; try exact Ha0;
          intros; rewrite ?Epc; cbn; try reflexivity; try (split; assumption); try discriminate.
    - (* TPPPost rem *)
      destruct rem as [|a0 rem']; [cbn in Hhd; contradiction|].
      cbn [prod_pc_acts app] in Hacts; injection Hacts as -> ->.
      cbn [ppc_wf forallb] in Hpwf; apply andb_prop in Hpwf as [Ha0 Hrem].
      eapply tr_inv_p1_scalar_prod with (pc' := TPPPost rem'); try exact Hinv; try exact Hk; try exact Hp; try exact Ha0;
        intros; rewrite ?Epc; cbn; try reflexivity; try exact Hrem; try discriminate.
    - (* TPPCSyncEnd *)
      cbn [prod_pc_acts] in Hacts; injection Hacts as -> ->; exfalso; eapply Hncs; reflexivity.
  Qed.

  (* =================================================================== *)
  (* Section 10a: Consumer Lockstep bar1_epoch Lemmas                    *)
  (* =================================================================== *)

  Lemma mod_diff_neq : forall m g d,
    2 <= m -> 0 < d -> d < m -> d <= g ->
    (g - d) mod m <> g mod m.
  Proof.
    intros m g d Hm Hd1 Hd2 Hdg Heq.
    pose proof (Nat.div_mod (g - d) m ltac:(lia)) as H1.
    pose proof (Nat.div_mod g m ltac:(lia)) as H2.
    pose proof (Nat.mod_upper_bound g m ltac:(lia)) as H3.
    rewrite Heq in H1.
    assert (Hq : m * (g / m - (g - d) / m) = d).
    { assert (Hle : (g - d) / m <= g / m) by (apply Nat.Div0.div_le_mono; lia). nia. }
    destruct (g / m - (g - d) / m) as [|k0]; [lia | nia].
  Qed.

  Lemma div_mod_tile_eq : forall B t1 o1 t2 o2,
    o1 < B -> o2 < B ->
    t1 * B + o1 = t2 * B + o2 ->
    t1 = t2 /\ o1 = o2.
  Proof.
    intros B t1 o1 t2 o2 Ho1 Ho2 Heq.
    assert (Ht : t1 = t2).
    { destruct (Nat.lt_trichotomy t1 t2) as [Hlt | [He | Hgt]]; [|exact He|];
        [assert (t1 * B + o1 < t2 * B + o2) by nia; lia | assert (t2 * B + o2 < t1 * B + o1) by nia; lia]. }
    subst t2; split; [reflexivity | lia].
  Qed.

  Lemma bar1_epoch_op_disjoint : forall k c pc0 t ck,
    cpc_wf k c pc0 ->
    t < T -> ck < C ->
    bar1_epoch pc0 = bar1_epoch (TCPChunk t ck TCCWrOpA) ->
    let s := (t * C + ck) mod OP in
    ~ In s (cons_wgmma_queued pc0) /\
    cons_wgmma_pending pc0 <> Some s /\
    op_just_retired pc0 s = false.
  Proof.
    intros k c pc0 t ck Hwf0 Ht Hck Hb1 s.
    pose proof (trp_HC tp P Hpok) as HC.
    assert (H1 : 1 <= C) by exact HC.
    case_eq (tr_split tp); intros Hsp.
    - (* tr_split = true => OP = 3, B_per_tile = C + 1 *)
      assert (HOP : OP = 3) by (unfold OP; rewrite (tr_HOP tp Hwf), Hsp; reflexivity).
      assert (HB : B_per_tile = C + 1) by (unfold B_per_tile; rewrite Hsp; reflexivity).
      cbn [bar1_epoch] in Hb1; rewrite Hsp, HB in Hb1.
      destruct pc0 as [rem | | | rem | t0 rem | t0 ck0 sub0 | t0 | t0 sub0 | t0 msb rest | | rem | | ];
        cbn [bar1_epoch cons_wgmma_queued cons_wgmma_pending op_just_retired] in *;
        rewrite ?Hsp, ?HB in *;
        try (split; [cbn [In]; tauto | split; [intro H; discriminate H | reflexivity]]).
      + (* TCPChunk t0 ck0 sub0 *)
        cbn [cpc_wf] in Hwf0; destruct Hwf0 as (Ht0 & Hck0 & _).
        destruct sub0;
          lazymatch type of Hb1 with
          | _ + ck0 = _ =>
              destruct (div_mod_tile_eq (C + 1) t0 ck0 t ck ltac:(lia) ltac:(lia) Hb1) as [-> ->];
              assert (Hne1 : ck <> 0 -> (t * C + ck - 1) mod OP <> s)
                by (intro Hnz; unfold s; apply mod_diff_neq; lia);
              assert (Hne2 : ck <> 0 -> ck <> 1 -> (t * C + ck - 2) mod OP <> s)
                by (intros Hn0 Hn1; unfold s; apply mod_diff_neq; lia);
              split_and;
              [intro Hin;
               destruct (Nat.eqb_spec ck 0) as [->|Hn0]; [cbn in Hin; exact Hin|];
               destruct (tr_do_promo tp C (ck - 1)); [cbn in Hin; exact Hin|];
               cbn in Hin;
               try (destruct (Nat.eqb_spec ck 1) as [->|Hn1]; cbn in Hin;
                    [destruct Hin as [He|[]]; exact (Hne1 Hn0 He)
                    |destruct (tr_do_promo tp C (ck - 2)); cbn in Hin;
                     [destruct Hin as [He|[]]; exact (Hne1 Hn0 He)
                     |destruct Hin as [He|[He|[]]]; [exact (Hne2 Hn0 Hn1 He) | exact (Hne1 Hn0 He)]]]);
               destruct Hin as [He|[]]; exact (Hne1 Hn0 He)
              |intro H; discriminate H
              |try reflexivity;
               (destruct (Nat.eqb_spec ck 0) as [->|Hn0]; [reflexivity|];
                cbn [negb andb];
                destruct (Nat.eqb_spec ck 1) as [->|Hn1]; cbn [negb andb];
                [rewrite ?(proj2 (Nat.eqb_neq ((t * C + 1 - 1) mod OP) s) (Hne1 Hn0)); destruct (tr_do_promo tp C (1 - 1)); reflexivity
                |rewrite ?(proj2 (Nat.eqb_neq ((t * C + ck - 2) mod OP) s) (Hne2 Hn0 Hn1)), ?(proj2 (Nat.eqb_neq ((t * C + ck - 1) mod OP) s) (Hne1 Hn0)); destruct (tr_do_promo tp C (ck - 1)); reflexivity])]
          | _ + S ck0 = _ =>
              destruct (div_mod_tile_eq (C + 1) t0 (S ck0) t ck ltac:(lia) ltac:(lia) Hb1) as [-> Eck];
              assert (Eg0 : t * C + ck0 = t * C + ck - 1) by lia;
              assert (Hne1 : (t * C + ck0) mod OP <> s) by (rewrite Eg0; unfold s; apply mod_diff_neq; lia);
              assert (Hne2 : ck0 <> 0 -> (t * C + ck0 - 1) mod OP <> s) by (intro Hn0; replace (t * C + ck0 - 1) with (t * C + ck - 2) by lia; unfold s; apply mod_diff_neq; lia);
              split_and;
              [intro Hin;
               destruct (Nat.eqb_spec ck0 0) as [->|Hn0]; cbn in Hin;
               [try exact Hin; (destruct Hin as [He|[]]; exact (Hne1 He))
               |destruct (tr_do_promo tp C (ck0 - 1)); cbn in Hin;
                [try exact Hin; (destruct Hin as [He|[]]; exact (Hne1 He))
                |try exact Hin; ((destruct Hin as [He|[He|[]]]; [exact (Hne2 Hn0 He) | exact (Hne1 He)]) || (destruct Hin as [He|[]]; exact (Hne2 Hn0 He)))]]
              |try (intro H; discriminate H); (intro He; injection He as He; exact (Hne1 He))
              |try reflexivity;
               (rewrite (proj2 (Nat.eqb_neq ((t * C + ck0) mod OP) s) Hne1); cbn [orb];
                destruct (Nat.eqb_spec ck0 0) as [->|Hn0]; [reflexivity | cbn [negb andb]; rewrite (proj2 (Nat.eqb_neq ((t * C + ck0 - 1) mod OP) s) (Hne2 Hn0)); reflexivity])]
          end.
      + (* TCPTileDrain t0 *)
        destruct (div_mod_tile_eq (C + 1) t0 C t ck ltac:(lia) ltac:(lia) Hb1) as [_ ?]; lia.
      + (* TCPVote t0 sub0 *)
        destruct sub0; try (destruct (div_mod_tile_eq (C + 1) t0 C t ck ltac:(lia) ltac:(lia) Hb1) as [_ ?]; lia);
          (split; [cbn [In]; tauto | split; [intro H; discriminate H | reflexivity]]).
    - (* tr_split = false => OP = 2, B_per_tile = 2 * C + 1 *)
      assert (HOP : OP = 2) by (unfold OP; rewrite (tr_HOP tp Hwf), Hsp; reflexivity).
      assert (HB : B_per_tile = 2 * C + 1) by (unfold B_per_tile; rewrite Hsp; reflexivity).
      cbn [bar1_epoch] in Hb1; rewrite Hsp, HB in Hb1.
      destruct pc0 as [rem | | | rem | t0 rem | t0 ck0 sub0 | t0 | t0 sub0 | t0 msb rest | | rem | | ];
        cbn [bar1_epoch cons_wgmma_queued cons_wgmma_pending op_just_retired] in *;
        rewrite ?Hsp, ?HB in *;
        try (exfalso; assert (H0 : 0 * (2 * C + 1) + 0 = t * (2 * C + 1) + (2 * ck + 1)) by lia; destruct (div_mod_tile_eq (2 * C + 1) 0 0 t (2 * ck + 1) ltac:(lia) ltac:(lia) H0); lia);
        try (exfalso; destruct (div_mod_tile_eq (2 * C + 1) t0 0 t (2 * ck + 1) ltac:(lia) ltac:(lia) ltac:(lia)); lia);
        try (exfalso; destruct (div_mod_tile_eq (2 * C + 1) (S t0) 0 t (2 * ck + 1) ltac:(lia) ltac:(lia) ltac:(lia)); lia);
        try (exfalso; destruct (div_mod_tile_eq (2 * C + 1) T 0 t (2 * ck + 1) ltac:(lia) ltac:(lia) ltac:(lia)); lia).
      + (* TCPChunk t0 ck0 sub0 *)
        cbn [cpc_wf] in Hwf0; destruct Hwf0 as (Ht0 & Hck0 & _).
        destruct sub0;
          try (exfalso; destruct (div_mod_tile_eq (2 * C + 1) t0 (2 * ck0) t (2 * ck + 1) ltac:(lia) ltac:(lia) Hb1); lia);
          try (exfalso; destruct (div_mod_tile_eq (2 * C + 1) t0 (2 * ck0 + 2) t (2 * ck + 1) ltac:(lia) ltac:(lia) Hb1); lia);
          (destruct (div_mod_tile_eq (2 * C + 1) t0 (2 * ck0 + 1) t (2 * ck + 1) ltac:(lia) ltac:(lia) Hb1) as [-> Eck];
           assert (Eck' : ck0 = ck) by lia; subst ck0;
           split_and; [|intro H; discriminate H | reflexivity];
           intro Hin; destruct (Nat.eqb_spec ck 0) as [->|Hn0]; [cbn in Hin; exact Hin|];
           destruct (tr_do_promo tp C (ck - 1)); [cbn in Hin; exact Hin|];
           cbn in Hin; destruct Hin as [He|[]];
           apply (mod_diff_neq OP (t * C + ck) 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) He)).
      + (* TCPTileDrain t0 *)
        exfalso; destruct (div_mod_tile_eq (2 * C + 1) t0 (2 * C) t (2 * ck + 1) ltac:(lia) ltac:(lia) Hb1); lia.
      + (* TCPVote t0 sub0 *)
        destruct sub0; exfalso;
          try (destruct (div_mod_tile_eq (2 * C + 1) t0 (2 * C) t (2 * ck + 1) ltac:(lia) ltac:(lia) Hb1); lia);
          destruct (div_mod_tile_eq (2 * C + 1) (S t0) 0 t (2 * ck + 1) ltac:(lia) ltac:(lia) ltac:(lia)); lia.
  Qed.

  Lemma prev_vote_gen_succ_same : forall t,
    prev_vote_gen (S t) (t mod 2) = S t.
  Proof.
    intros t; unfold prev_vote_gen; cbn [Nat.eqb]; replace (S t - 1) with t by lia; rewrite Nat.eqb_refl; reflexivity.
  Qed.

  Lemma prev_vote_gen_cur_parity : forall t,
    prev_vote_gen t (t mod 2) = if t <? 2 then 0 else t - 1.
  Proof.
    intros t; unfold prev_vote_gen.
    destruct t as [|[|t']]; [reflexivity | reflexivity|].
    cbn [Nat.eqb Nat.ltb].
    assert (Hne : (S (S t') - 1) mod 2 <> S (S t') mod 2) by (apply mod_diff_neq; lia).
    rewrite (proj2 (Nat.eqb_neq _ _) Hne); reflexivity.
  Qed.

  Lemma bar1_epoch_vote_ready : forall k c pc0 t isB,
    cpc_wf k c pc0 ->
    t < T ->
    bar1_epoch pc0 = S t * B_per_tile ->
    vote_gen pc0 (t mod 2) isB = S t /\ vote_pre_bar1 pc0 t isB = false.
  Proof.
    intros k c pc0 t isB Hwf0 Ht Hb1.
    pose proof (trp_HC tp P Hpok) as HC.
    assert (HB_ge : 2 <= B_per_tile) by (unfold B_per_tile; case (tr_split tp); lia).
    destruct pc0 as [rem | | | rem | t0 rem | t0 ck0 sub0 | t0 | t0 sub0 | t0 msb rest | | rem | | ];
      cbn [bar1_epoch vote_gen vote_pre_bar1] in *;
      try (exfalso; nia);
      try (assert (Et : t0 = S t) by nia; subst t0; split; [apply prev_vote_gen_succ_same | reflexivity]);
      try (assert (Et : S t0 = S t) by nia; replace t0 with t by lia; split; [apply prev_vote_gen_succ_same | reflexivity]);
      try (assert (ET : T = S t) by nia; rewrite ET; split; [apply prev_vote_gen_succ_same | reflexivity]).
    - (* TCPChunk t0 ck0 sub0 *)
      cbn [cpc_wf] in Hwf0; destruct Hwf0 as (Ht0 & Hck0 & _).
      assert (Et0 : t0 = S t).
      { case_eq (tr_split tp); intros Hsp; rewrite Hsp in Hb1; unfold B_per_tile in Hb1; rewrite Hsp in Hb1;
          destruct sub0;
          try (destruct (div_mod_tile_eq (C + 1) t0 ck0 (S t) 0 ltac:(lia) ltac:(lia) ltac:(lia)); lia);
          try (destruct (div_mod_tile_eq (C + 1) t0 (S ck0) (S t) 0 ltac:(lia) ltac:(lia) ltac:(lia)); lia);
          try (destruct (div_mod_tile_eq (2 * C + 1) t0 (2 * ck0) (S t) 0 ltac:(lia) ltac:(lia) ltac:(lia)); lia);
          try (destruct (div_mod_tile_eq (2 * C + 1) t0 (2 * ck0 + 1) (S t) 0 ltac:(lia) ltac:(lia) ltac:(lia)); lia);
          destruct (div_mod_tile_eq (2 * C + 1) t0 (2 * ck0 + 2) (S t) 0 ltac:(lia) ltac:(lia) ltac:(lia)); lia. }
      subst t0; split; [apply prev_vote_gen_succ_same | reflexivity].
    - (* TCPTileDrain t0 *)
      exfalso; case_eq (tr_split tp); intros Hsp; rewrite Hsp in Hb1; unfold B_per_tile in Hb1; rewrite Hsp in Hb1;
        [destruct (div_mod_tile_eq (C + 1) t0 C (S t) 0 ltac:(lia) ltac:(lia) ltac:(lia)); lia
        |destruct (div_mod_tile_eq (2 * C + 1) t0 (2 * C) (S t) 0 ltac:(lia) ltac:(lia) ltac:(lia)); lia].
    - (* TCPVote t0 sub0 *)
      destruct sub0;
        try (exfalso; case_eq (tr_split tp); intros Hsp; rewrite Hsp in Hb1; unfold B_per_tile in Hb1; rewrite Hsp in Hb1;
             [destruct (div_mod_tile_eq (C + 1) t0 C (S t) 0 ltac:(lia) ltac:(lia) ltac:(lia)); lia
             |destruct (div_mod_tile_eq (2 * C + 1) t0 (2 * C) (S t) 0 ltac:(lia) ltac:(lia) ltac:(lia)); lia]);
        assert (Et : t0 = t) by nia; subst t0; rewrite Nat.eqb_refl; cbn [andb]; split; reflexivity.
  Qed.

  Lemma cons_head_is_bar1 : forall k c pc rest,
    k < NC -> c < 2 ->
    cpc_wf k c pc ->
    cons_pc_head pc ->
    cons_pc_acts k c pc = tr_bar1 k :: rest ->
    (exists t ck, t < T /\ ck < C /\ tr_split tp = false /\ pc = TCPChunk t ck TCCBar1Pre) \/
    (exists t ck, t < T /\ ck < C /\ pc = TCPChunk t ck TCCBar1Post) \/
    (exists t, t < T /\ pc = TCPVote t TCVBar1).
  Proof.
    intros k c pc rest Hk Hc Hwf0 Hhd Hacts.
    destruct pc as [rem | | | rem | t rem | t ck sub | t | t sub | t msb rest_e | | rem | | ];
      cbn [cons_pc_acts cons_pc_head cpc_wf] in *;
      unfold csync, tr_bar0, tr_bar1 in Hacts;
      try contradiction; try discriminate.
    - destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
        cbn [forallb] in Hwf0; apply andb_prop in Hwf0 as [Ha0 _]; subst a0; unfold is_sc_r in Ha0; discriminate.
    - destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
        cbn [forallb] in Hwf0; apply andb_prop in Hwf0 as [Ha0 _]; subst a0; unfold is_sc_r in Ha0; discriminate.
    - destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
        destruct Hwf0 as [_ Hwf0]; cbn [forallb] in Hwf0; apply andb_prop in Hwf0 as [Ha0 _]; subst a0; unfold is_sc_r in Ha0; discriminate.
    - destruct Hwf0 as (Ht & Hck & Hswf).
      destruct sub as [rem | | | rem | | rem | | rem | | rem | | | | | rem | | rem | | rem | | rem];
        cbn [cons_chunk_sub_acts] in *; unfold tr_bar1 in Hacts;
        try (destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
             (match type of Hswf with _ /\ _ => destruct Hswf as [_ Hswf] | _ => idtac end);
             cbn [forallb] in Hswf; apply andb_prop in Hswf as [Ha0 _]; subst a0;
             unfold is_sc_r, is_scx_r, tr_is_round_rd, tr_is_iss in Ha0; cbn in Ha0; discriminate);
        try discriminate.
      + left; exists t, ck; repeat split; try reflexivity; assumption.
      + right; left; exists t, ck; repeat split; try reflexivity; assumption.
    - destruct Hwf0 as [Ht Hswf].
      destruct sub as [rem | | | | | | | rem]; cbn [cons_vote_sub_acts] in *; unfold tr_bar1 in Hacts;
        try (destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
             cbn [forallb] in Hswf; apply andb_prop in Hswf as [Ha0 _]; subst a0; unfold is_sc_r in Ha0; discriminate);
        try discriminate.
      right; right; exists t; split; [exact Ht | reflexivity].
    - destruct msb as [sb|]; [|contradiction]; destruct Hwf0 as (_ & Hswf & _).
      destruct sb as [rem | rem wr post | wr post | wr post | rem post | post | post | post | post | post | rem];
        cbn [epi_sub_acts epi_sub_wf] in *; repeat rewrite <- app_assoc in Hacts; cbn [app] in Hacts;
        try (destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
             (match type of Hswf with _ /\ _ /\ _ => destruct Hswf as (_ & Hswf & _) | _ /\ _ => destruct Hswf as [_ Hswf] | _ => idtac end); cbn [forallb] in Hswf; apply andb_prop in Hswf as [Ha0 _];
             subst a0; unfold is_sc_r in Ha0; discriminate);
        try discriminate.
    - destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
        cbn [forallb] in Hwf0; apply andb_prop in Hwf0 as [Ha0 _]; subst a0; unfold is_sc_r in Ha0; discriminate.
  Qed.

  Lemma bar1_epoch_sync_match : forall k pc0 pc1 rest0 rest1,
    k < NC ->
    cpc_wf k 0 pc0 -> cpc_wf k 1 pc1 ->
    cons_pc_head pc0 -> cons_pc_head pc1 ->
    bar1_epoch pc0 = bar1_epoch pc1 ->
    cons_pc_acts k 0 pc0 = tr_bar1 k :: rest0 ->
    cons_pc_acts k 1 pc1 = tr_bar1 k :: rest1 ->
    (exists t ck, t < T /\ ck < C /\ tr_split tp = false /\ pc0 = TCPChunk t ck TCCBar1Pre /\ pc1 = TCPChunk t ck TCCBar1Pre) \/
    (exists t ck, t < T /\ ck < C /\ pc0 = TCPChunk t ck TCCBar1Post /\ pc1 = TCPChunk t ck TCCBar1Post) \/
    (exists t, t < T /\ pc0 = TCPVote t TCVBar1 /\ pc1 = TCPVote t TCVBar1).
  Proof.
    intros k pc0 pc1 rest0 rest1 Hk Hwf0 Hwf1 Hhd0 Hhd1 Hb1 Ha0 Ha1.
    destruct (cons_head_is_bar1 k 0 pc0 rest0 Hk ltac:(lia) Hwf0 Hhd0 Ha0)
      as [(t0 & ck0 & Ht0 & Hck0 & Hsp0 & ->) | [(t0 & ck0 & Ht0 & Hck0 & ->) | (t0 & Ht0 & ->)]];
    destruct (cons_head_is_bar1 k 1 pc1 rest1 Hk ltac:(lia) Hwf1 Hhd1 Ha1)
      as [(t1 & ck1 & Ht1 & Hck1 & Hsp1 & ->) | [(t1 & ck1 & Ht1 & Hck1 & ->) | (t1 & Ht1 & ->)]];
      cbn [bar1_epoch] in Hb1; unfold B_per_tile in Hb1.
    - rewrite Hsp0 in Hb1; destruct (div_mod_tile_eq (2 * C + 1) t0 (2 * ck0) t1 (2 * ck1) ltac:(lia) ltac:(lia) Hb1) as [-> Eck].
      left; exists t1, ck1; replace ck0 with ck1 by lia; repeat split; assumption.
    - rewrite Hsp0 in Hb1; destruct (div_mod_tile_eq (2 * C + 1) t0 (2 * ck0) t1 (2 * ck1 + 1) ltac:(lia) ltac:(lia) Hb1); lia.
    - rewrite Hsp0 in Hb1; destruct (div_mod_tile_eq (2 * C + 1) t0 (2 * ck0) t1 (2 * C) ltac:(lia) ltac:(lia) Hb1); lia.
    - rewrite Hsp1 in Hb1; destruct (div_mod_tile_eq (2 * C + 1) t0 (2 * ck0 + 1) t1 (2 * ck1) ltac:(lia) ltac:(lia) Hb1); lia.
    - case_eq (tr_split tp); intros Hsp; rewrite Hsp in Hb1;
        [destruct (div_mod_tile_eq (C + 1) t0 ck0 t1 ck1 ltac:(lia) ltac:(lia) Hb1) as [-> ->]
        |destruct (div_mod_tile_eq (2 * C + 1) t0 (2 * ck0 + 1) t1 (2 * ck1 + 1) ltac:(lia) ltac:(lia) Hb1) as [-> Eck]; replace ck0 with ck1 by lia];
        right; left; exists t1, ck1; repeat split; assumption.
    - case_eq (tr_split tp); intros Hsp; rewrite Hsp in Hb1;
        [destruct (div_mod_tile_eq (C + 1) t0 ck0 t1 C ltac:(lia) ltac:(lia) Hb1); lia
        |destruct (div_mod_tile_eq (2 * C + 1) t0 (2 * ck0 + 1) t1 (2 * C) ltac:(lia) ltac:(lia) Hb1); lia].
    - rewrite Hsp1 in Hb1; destruct (div_mod_tile_eq (2 * C + 1) t0 (2 * C) t1 (2 * ck1) ltac:(lia) ltac:(lia) Hb1); lia.
    - case_eq (tr_split tp); intros Hsp; rewrite Hsp in Hb1;
        [destruct (div_mod_tile_eq (C + 1) t0 C t1 ck1 ltac:(lia) ltac:(lia) Hb1); lia
        |destruct (div_mod_tile_eq (2 * C + 1) t0 (2 * C) t1 (2 * ck1 + 1) ltac:(lia) ltac:(lia) Hb1); lia].
    - case_eq (tr_split tp); intros Hsp; rewrite Hsp in Hb1;
        [destruct (div_mod_tile_eq (C + 1) t0 C t1 C ltac:(lia) ltac:(lia) Hb1) as [-> _]
        |destruct (div_mod_tile_eq (2 * C + 1) t0 (2 * C) t1 (2 * C) ltac:(lia) ltac:(lia) Hb1) as [-> _]];
        right; right; exists t1; repeat split; assumption.
  Qed.

  Lemma cons_head_is_cons_bar : forall k c pc b ps th rest,
    k < NC -> c < 2 ->
    tcp_in_init pc = false ->
    cpc_wf k c pc ->
    cons_pc_head pc ->
    cons_pc_acts k c pc = ActBarSync b ps th :: rest ->
    (b = tr_bar1_id k /\ ps = tr_cons_roles k /\ th = 256) \/
    (b = tr_cons_bar k c /\ ps = [tr_role k c] /\ th = 128 /\
      exists t rest_e, t < T /\
        ((exists wr_sc post_sc, pc = TCPEpi t (Some (TEIBulkBar1 wr_sc post_sc)) rest_e) \/
         (exists post_sc, pc = TCPEpi t (Some (TEIBulkBar2 post_sc)) rest_e))).
  Proof.
    intros k c pc b ps th rest Hk Hc Hni Hwf0 Hhd Hacts.
    destruct pc as [rem | | | rem | t rem | t ck sub | t | t sub | t msb rest_e | | rem | | ];
      cbn [cons_pc_acts cons_pc_head cpc_wf tcp_in_init] in *;
      unfold csync in Hacts;
      try contradiction; try discriminate.
    - destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
        cbn [forallb] in Hwf0; apply andb_prop in Hwf0 as [Ha0 _]; subst a0; unfold is_sc_r in Ha0; discriminate.
    - destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
        destruct Hwf0 as [_ Hwf0]; cbn [forallb] in Hwf0; apply andb_prop in Hwf0 as [Ha0 _]; subst a0; unfold is_sc_r in Ha0; discriminate.
    - destruct Hwf0 as (Ht & Hck & Hswf).
      destruct sub as [rem | | | rem | | rem | | rem | | rem | | | | | rem | | rem | | rem | | rem];
        cbn [cons_chunk_sub_acts] in *;
        try (destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
             (match type of Hswf with _ /\ _ => destruct Hswf as [_ Hswf] | _ => idtac end);
             cbn [forallb] in Hswf; apply andb_prop in Hswf as [Ha0 _]; subst a0;
             unfold is_sc_r, is_scx_r, tr_is_round_rd, tr_is_iss in Ha0; cbn in Ha0; discriminate);
        try discriminate;
        unfold tr_bar1 in Hacts; injection Hacts as <- <- <- _; left; repeat split.
    - destruct Hwf0 as [Ht Hswf].
      destruct sub as [rem | | | | | | | rem]; cbn [cons_vote_sub_acts] in *;
        try (destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
             cbn [forallb] in Hswf; apply andb_prop in Hswf as [Ha0 _]; subst a0; unfold is_sc_r in Ha0; discriminate);
        try discriminate;
        unfold tr_bar1 in Hacts; injection Hacts as <- <- <- _; left; repeat split.
    - destruct msb as [sb|]; [|contradiction]; destruct Hwf0 as (Ht & Hswf & _).
      destruct sb as [rem | rem wr post | wr post | wr post | rem post | post | post | post | post | post | rem];
        cbn [epi_sub_acts epi_sub_wf] in *; repeat rewrite <- app_assoc in Hacts; cbn [app] in Hacts;
        try (destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
             (match type of Hswf with _ /\ _ /\ _ => destruct Hswf as (_ & Hswf & _) | _ /\ _ => destruct Hswf as [_ Hswf] | _ => idtac end); cbn [forallb] in Hswf; apply andb_prop in Hswf as [Ha0 _];
             subst a0; unfold is_sc_r in Ha0; discriminate);
        try discriminate;
        (injection Hacts as <- <- <- _; right; repeat split; exists t, rest_e; split; [exact Ht|]);
        [left; exists wr, post; reflexivity | right; exists post; reflexivity].
    - destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
        cbn [forallb] in Hwf0; apply andb_prop in Hwf0 as [Ha0 _]; subst a0; unfold is_sc_r in Ha0; discriminate.
  Qed.

  (* =================================================================== *)
  (* Section 10b: Phase 1 Consumer Core Step Lemmas                      *)
  (* =================================================================== *)

  Lemma tr_op_wgmma_slots_mem : forall c stg x,
    c < 2 -> stg < OP ->
    In x (tr_op_wgmma_slots tp c stg) ->
    exists c' (isB : bool), c' < 2 /\ x = (if isB then tr_opB_loc tp c' stg else tr_opA_loc tp c' stg).
  Proof.
    intros c stg x Hc Hstg Hin.
    unfold tr_op_wgmma_slots in Hin.
    destruct Hin as [<- | [<- | [<- | []]]].
    - exists c, false; split; [exact Hc | reflexivity].
    - exists 0, true; split; [lia | unfold tr_opB_loc; reflexivity].
    - exists 1, true; split; [lia | unfold tr_opB_loc; reflexivity].
  Qed.

  Lemma tr_op_wgmma_slots_bounds : forall c stg x,
    c < 2 -> stg < OP ->
    In x (tr_op_wgmma_slots tp c stg) ->
    3 * SR <= x /\ x < 3 * SR + 4 * OP.
  Proof.
    intros c stg x Hc Hstg Hin.
    destruct (tr_op_wgmma_slots_mem c stg x Hc Hstg Hin) as (c' & isB & Hc' & ->).
    pose proof (tr_op_slot_bounds c' stg isB Hc' Hstg) as Hb; cbv zeta in Hb; exact Hb.
  Qed.

  Lemma tr_forall2_firstn : forall A B (R : A -> B -> Prop) n l1 l2,
    Forall2 R l1 l2 -> Forall2 R (firstn n l1) (firstn n l2).
  Proof.
    intros A B R n; induction n as [|n IH]; intros l1 l2 H; [constructor|].
    destruct H; cbn; constructor; [assumption | apply IH; assumption].
  Qed.

  Lemma tr_forall2_skipn : forall A B (R : A -> B -> Prop) n l1 l2,
    Forall2 R l1 l2 -> Forall2 R (skipn n l1) (skipn n l2).
  Proof.
    intros A B R n; induction n as [|n IH]; intros l1 l2 H; [exact H|].
    destruct H; cbn; [constructor | apply IH; assumption].
  Qed.

  Lemma tr_forall2_in_concat_smem : forall k c qs stgs s0,
    Forall2 (fun grp stg =>
      Forall (fun s => exists x, s = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp) /\
      Forall (fun rg => In rg (tr_AR tp)) (wg_regs grp)) qs stgs ->
    In s0 (concat (map wg_smem_slots qs)) ->
    exists stg x, In stg stgs /\ s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg).
  Proof.
    intros k c qs stgs s0 Hfa; induction Hfa as [|grp stg qs stgs [Hs _] Hfa IH]; cbn; [intros []|].
    intro Hin; apply in_app_or in Hin as [H1 | H2].
    - rewrite Forall_forall in Hs; destruct (Hs s0 H1) as (x & Ex & Hx); exists stg, x; split_and; [left; reflexivity | exact Ex | exact Hx].
    - destruct (IH H2) as (stg' & x & Hstg' & Ex & Hx); exists stg', x; split_and; [right; exact Hstg' | exact Ex | exact Hx].
  Qed.

  Lemma tr_queued_lt_OP : forall k c pc stg,
    cpc_wf k c pc -> In stg (cons_wgmma_queued pc) -> stg < OP.
  Proof.
    intros k c pc stg Hwf0 Hin.
    assert (HOP : 0 < OP) by (unfold OP; rewrite (tr_HOP tp Hwf); case (tr_split tp); lia).
    destruct pc as [| | | | | t ck sub | t | | | | | |]; cbn [cons_wgmma_queued] in Hin; try destruct Hin.
    - destruct sub;
        repeat match goal with
        | H : In _ (if ?b then _ else _) |- _ => destruct b
        | H : In _ (_ ++ _) |- _ => apply in_app_or in H as [H | H]
        | H : In _ [] |- _ => destruct H
        | H : In _ (_ :: _) |- _ => destruct H as [<- | H]; [apply Nat.mod_upper_bound; lia|]
        end.
    - destruct (C =? 1); cbn in Hin;
        [destruct Hin as [<-|[]]; apply Nat.mod_upper_bound; lia
        |destruct Hin as [<-|[<-|[]]]; apply Nat.mod_upper_bound; lia].
  Qed.

  (** Helper: [ActWgmmaWait (tr_role k c) keep] preservation. *)
  Lemma tr_inv_p1_cons_wgmma_wait : forall st p ppc cpc k c keep pc' rest,
    tr_inv_body st p ppc cpc 1 ->
    k < NC -> c < 2 ->
    cpc_wf k c pc' ->
    tcp_in_init pc' = false ->
    (tr_clustered tp = true -> pc' <> TCPDone) ->
    cons_pc_acts k c pc' = rest ->
    bar1_epoch pc' = bar1_epoch (cpc k c) ->
    (forall r, r < SR -> c_entered pc' r = c_entered (cpc k c) r /\ c_fenced pc' r = c_fenced (cpc k c) r /\
      c_arrL pc' r = c_arrL (cpc k c) r /\ c_arrR pc' r = c_arrR (cpc k c) r /\
      cons_reading_raw pc' r = cons_reading_raw (cpc k c) r) ->
    cons_wgmma_queued pc' = skipn (length (cons_wgmma_queued (cpc k c)) - keep) (cons_wgmma_queued (cpc k c)) ->
    cons_wgmma_pending pc' = cons_wgmma_pending (cpc k c) ->
    (forall s, s < OP ->
      (In s (firstn (length (cons_wgmma_queued (cpc k c)) - keep) (cons_wgmma_queued (cpc k c))) -> op_just_retired pc' s = true) /\
      (op_just_retired (cpc k c) s = true -> op_just_retired pc' s = true)) ->
    (forall isB s, s < OP -> op_just_written pc' isB s = op_just_written (cpc k c) isB s) ->
    (forall s, s < OP -> op_fenced_since_write pc' s = op_fenced_since_write (cpc k c) s) ->
    (forall isB, c_g_written pc' isB = c_g_written (cpc k c) isB) ->
    (forall p_par isB, p_par < 2 -> vote_gen pc' p_par isB = vote_gen (cpc k c) p_par isB) ->
    (forall t' isB, vote_pre_bar1 pc' t' isB = vote_pre_bar1 (cpc k c) t' isB) ->
    cons_bulk_stage pc' = cons_bulk_stage (cpc k c) ->
    (forall t ck sub, pc' = TCPChunk t ck sub ->
      match sub with
      | TCCPre _ | TCCWait1 | TCCBar1Pre | TCCAfterW1 _ | TCCMbarWait => True
      | _ => exists sub0, cpc k c = TCPChunk t ck sub0 /\
               match sub0 with TCCPre _ | TCCWait1 | TCCBar1Pre | TCCAfterW1 _ | TCCMbarWait => False | _ => True end
      end) ->
    (forall t ck rem, pc' = TCPChunk t ck (TCCWgIss rem) -> False) ->
    epoch_step_outcome st (ActWgmmaWait (tr_role k c) keep) <> StepErr /\
    (forall st', epoch_step st (ActWgmmaWait (tr_role k c) keep) = Some st' ->
      tr_inv st' (set_prog p (tr_role k c) rest)).
  Proof.
    intros st p ppc cpc k c keep pc' rest Hinv Hk Hc Hwf' Hni' Hnd' Hacts' Hb1' Hraw' Hwgq' Hwgp' Hret' Hjw' Hfw' Hgw' Hvg' Hvpb' Hbs' Hc3' Hc4'.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    set (rid := tr_role k c).
    assert (Hrid_lt : rid < NC * tr_n_roles_cta) by (clear - Hk Hc; unfold rid, tr_role, tr_n_roles_cta; lia).
    assert (Hwf_a : act_wf st (ActWgmmaWait rid keep) = true).
    { apply tr_act_wf_simple with tp; [exact (ti_n_roles _ _ _ _ _ Hinv) | exact (ti_n_slots _ _ _ _ _ Hinv) | exact (ti_threads _ _ _ _ _ Hinv) | exact Hrid_lt]. }
    set (rs := es_roles st rid).
    set (q := rs_wgmma_queue rs).
    set (retire_n := length q - keep).
    set (retired_smem := concat (map wg_smem_slots (firstn retire_n q))).
    set (kept := skipn retire_n q).
    set (vc' := vc_inc rid (rs_vc rs)).
    set (rs' := mk_role_state vc' (rs_cp_queue rs) (rs_cp_pending rs) kept
                  (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs)
                  (rs_bulk_queue rs) (rs_bulk_pending rs)).
    set (st1 := upd_role st rid rs').
    set (st2 := fold_left (fun acc s => let sl := es_slots acc s in
                  upd_slot acc s (mk_slot_record (sl_writer sl) (epoch_pair_add rid (vc' rid) (sl_readers sl))
                                    (sl_proxy sl) (release_wgmma_owner rid (sl_owner sl)))) retired_smem st1).
    assert (Hs1 : epoch_step st (ActWgmmaWait rid keep) = Some st2).
    { rewrite epoch_step_unfold_wf by exact Hwf_a; reflexivity. }
    destruct (epoch_step_outcome_of_some _ _ _ Hs1) as [Hne Huniq].
    split; [exact Hne | intros st' Hs'; rewrite (Huniq st' Hs')].
    clear Hne Huniq Hs1 Hs' Hwf_a.
    (* Meta properties of st2 *)
    assert (Hmeta : es_n_roles st2 = es_n_roles st /\ es_n_slots st2 = es_n_slots st /\
                    es_role_threads st2 = es_role_threads st /\ es_roles st2 = es_roles st1 /\
                    es_mbars st2 = es_mbars st /\ es_bars st2 = es_bars st /\
                    es_syncs st2 = es_syncs st /\ es_unfenced st2 = es_unfenced st).
    { assert (Hf : forall l a,
        let b := fold_left (fun acc s => let sl := es_slots acc s in
                   upd_slot acc s (mk_slot_record (sl_writer sl) (epoch_pair_add rid (vc' rid) (sl_readers sl))
                                     (sl_proxy sl) (release_wgmma_owner rid (sl_owner sl)))) l a in
        es_n_roles b = es_n_roles a /\ es_n_slots b = es_n_slots a /\ es_role_threads b = es_role_threads a /\
        es_roles b = es_roles a /\ es_mbars b = es_mbars a /\ es_bars b = es_bars a /\
        es_syncs b = es_syncs a /\ es_unfenced b = es_unfenced a).
      { clear; induction l as [|y l IH]; intros a; [repeat split | cbn [fold_left]; exact (IH _)]. }
      exact (Hf retired_smem st1). }
    destruct Hmeta as (Mn & Ms & Mth & Mro & Mmb & Mba & Msyn & Munf).
    assert (Hsl_other : forall s0, ~ In s0 retired_smem -> es_slots st2 s0 = es_slots st s0).
    { intros s0 Hni.
      assert (Hf : forall l a, ~ In s0 l ->
        es_slots (fold_left (fun acc s => let sl := es_slots acc s in
          upd_slot acc s (mk_slot_record (sl_writer sl) (epoch_pair_add rid (vc' rid) (sl_readers sl))
                            (sl_proxy sl) (release_wgmma_owner rid (sl_owner sl)))) l a) s0 = es_slots a s0).
      { clear; induction l as [|y l IH]; intros a Hn; [reflexivity|].
        cbn [fold_left]; rewrite IH by (intro H; apply Hn; right; exact H).
        cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq s0 y) ltac:(intro H; apply Hn; left; symmetry; exact H)); reflexivity. }
      exact (Hf retired_smem st1 Hni). }
    (* Apply fold_wgmma_dec *)
    assert (Hwg_split : forall s0, occ (wgq_of (es_roles st rid)) s0 = occ retired_smem s0 + occ (wgq_of (es_roles st1 rid)) s0).
    { intros s0; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; unfold wgq_of, rs'; fold rs q;
      cbn [rs_wgmma_queue rs_wgmma_pending_smem].
      assert (Hq_eq : q = firstn retire_n q ++ kept) by (unfold kept; symmetry; apply firstn_skipn).
      rewrite Hq_eq at 1; rewrite map_app, concat_app, !occ_app; fold retired_smem; lia. }
    destruct (fold_wgmma_dec wrp retired_smem rid vc' st st1) as [Hown2 Hsl2];
    [ unfold wrp, tr_wgmma_rp; cbn [pcr_n_cons]; exact Hrid_lt
    | intros s0 _; pose proof (Hwg_split s0); lia
    | intros q0 Hne0; unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq q0 rid) Hne0); reflexivity
    | exact Hwg_split
    | reflexivity
    | ].
    fold st2 in Hown2, Hsl2.
    (* Relate retired_smem to firstn retire_n (cons_wgmma_queued (cpc k c)) *)
    destruct (Q12 k c Hk Hc) as (C1k & _).
    assert (Hlen_q : length q = length (cons_wgmma_queued (cpc k c))) by (eapply Forall2_length; exact C1k).
    assert (Hfa_ret : Forall2 (fun grp stg =>
      Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp) /\
      Forall (fun rg => In rg (tr_AR tp)) (wg_regs grp))
      (firstn retire_n q) (firstn retire_n (cons_wgmma_queued (cpc k c))))
      by (apply tr_forall2_firstn; exact C1k).
    assert (Hfa_kept : Forall2 (fun grp stg =>
      Forall (fun s0 => exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)) (wg_smem_slots grp) /\
      Forall (fun rg => In rg (tr_AR tp)) (wg_regs grp))
      kept (cons_wgmma_queued pc'))
      by (rewrite Hwgq', <- Hlen_q; apply tr_forall2_skipn; exact C1k).
    assert (Hret_op : forall s0, In s0 retired_smem ->
      exists stg x, In stg (firstn retire_n (cons_wgmma_queued (cpc k c))) /\ stg < OP /\
        s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c stg)).
    { intros s0 Hin; destruct (tr_forall2_in_concat_smem k c _ _ s0 Hfa_ret Hin) as (stg & x & Hstg & Ex & Hx).
      assert (Hstg_in : In stg (cons_wgmma_queued (cpc k c))) by (rewrite <- (firstn_skipn retire_n (cons_wgmma_queued (cpc k c))); apply in_or_app; left; exact Hstg).
      exists stg, x; split_and; [exact Hstg | eapply tr_queued_lt_OP; [exact (ti_cpc_wf _ _ _ _ _ Hinv k c Hk Hc) | exact Hstg_in] | exact Ex | exact Hx]. }
    assert (Hvc_mono : forall q0 x0, rs_vc (es_roles st q0) x0 <= rs_vc (es_roles st2 q0) x0).
    { intros q0 x0; rewrite Mro; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 rid) as [->|]; [unfold rs'; cbn [rs_vc]; unfold vc'; apply vc_inc_ge | lia]. }
    assert (Hro_other : forall q0, q0 <> rid -> es_roles st2 q0 = es_roles st q0).
    { intros q0 Hne0; rewrite Mro; unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq q0 rid) Hne0); reflexivity. }
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    assert (Hb1_eq : forall k0 c0, bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0))
      by (intros k0 c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [exact Hb1' | reflexivity | reflexivity | reflexivity]).
    assert (Hraw_eq : forall k0 c0 r, r < SR ->
      c_entered (cpc' k0 c0) r = c_entered (cpc k0 c0) r /\ c_fenced (cpc' k0 c0) r = c_fenced (cpc k0 c0) r /\
      c_arrL (cpc' k0 c0) r = c_arrL (cpc k0 c0) r /\ c_arrR (cpc' k0 c0) r = c_arrR (cpc k0 c0) r /\
      cons_reading_raw (cpc' k0 c0) r = cons_reading_raw (cpc k0 c0) r)
      by (intros k0 c0 r Hr; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [exact (Hraw' r Hr) | repeat split | repeat split | repeat split]).
    (* Non-operand slots are completely untouched *)
    assert (Hsl_raw : forall k0 r0 x0, k0 < NC -> r0 < SR -> In x0 (tr_raw_stage_slots tp r0) -> es_slots st2 (tr_slot tp k0 x0) = es_slots st (tr_slot tp k0 x0)).
    { intros k0 r0 x0 Hk0 Hr0 Hx0; apply Hsl_other; intro Hin; destruct (Hret_op _ Hin) as (stg & x1 & _ & Hstg & Heq & Hx1).
      apply tr_slot_inj in Heq; [|apply tr_raw_slot_lt_S with r0; assumption | pose proof (tr_op_wgmma_slots_bounds c stg x1 Hc Hstg Hx1); unfold S_, tr_S, SR, OP in *; lia].
      destruct Heq as [_ Ex]; pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); pose proof (tr_op_wgmma_slots_bounds c stg x1 Hc Hstg Hx1); lia. }
    assert (Hsl_vote : forall k0 c0 p_par (isB : bool), k0 < NC -> c0 < 2 -> p_par < 2 ->
      let ls := if isB then tr_voteB_loc tp c0 p_par else tr_voteA_loc tp c0 p_par in
      es_slots st2 (tr_slot tp k0 ls) = es_slots st (tr_slot tp k0 ls)).
    { intros k0 c0 p_par isB Hk0 Hc0 Hpp ls; apply Hsl_other; intro Hin; destruct (Hret_op _ Hin) as (stg & x1 & _ & Hstg & Heq & Hx1).
      apply tr_slot_inj in Heq; [|unfold ls; apply tr_vote_slot_lt_S; assumption | pose proof (tr_op_wgmma_slots_bounds c stg x1 Hc Hstg Hx1); unfold S_, tr_S, SR, OP in *; lia].
      destruct Heq as [_ Ex]; pose proof (tr_vote_slot_bounds c0 p_par isB Hc0 Hpp) as Hb; cbv zeta in Hb; pose proof (tr_op_wgmma_slots_bounds c stg x1 Hc Hstg Hx1); unfold ls in Ex; destruct isB; lia. }
    assert (Hsl_bulk : forall k0 c0, k0 < NC -> c0 < 2 -> es_slots st2 (tr_bulk_slot tp k0 c0) = es_slots st (tr_bulk_slot tp k0 c0)).
    { intros k0 c0 Hk0 Hc0; apply Hsl_other; intro Hin; destruct (Hret_op _ Hin) as (stg & x1 & _ & Hstg & Heq & Hx1).
      unfold tr_bulk_slot in Heq; apply tr_slot_inj in Heq; [|pose proof (tr_bulk_slot_bounds c0 Hc0); lia | pose proof (tr_op_wgmma_slots_bounds c stg x1 Hc Hstg Hx1); unfold S_, tr_S, SR, OP in *; lia].
      destruct Heq as [_ Ex]; pose proof (tr_bulk_slot_bounds c0 Hc0); pose proof (tr_op_wgmma_slots_bounds c stg x1 Hc Hstg Hx1); lia. }
    clearbody st2.
    exists ppc, cpc', 1; constructor;
      try (rewrite Mn; exact (ti_n_roles _ _ _ _ _ Hinv)); try (rewrite Ms; exact (ti_n_slots _ _ _ _ _ Hinv));
      try (rewrite Mth; exact (ti_threads _ _ _ _ _ Hinv)); try exact (ti_ppc_wf _ _ _ _ _ Hinv);
      try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq (tr_prod k0) rid) ltac:(clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [->|Hnek]; destruct (Nat.eqb_spec c0 c) as [->|Hnec]; cbn;
        [rewrite Nat.eqb_refl; symmetry; exact Hacts'
        |rewrite (proj2 (Nat.eqb_neq (tr_role k c0) rid) ltac:(clear - Hc Hc0 Hnec; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k c0 Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 rid) ltac:(clear - Hrid_lt Hr0; lia)); exact (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [exact Hwf' | exact (ti_cpc_wf _ _ _ _ _ Hinv k c0 Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros _; rewrite Mmb, Mba, Msyn, Munf; split_and; try exact Q1; try exact Q4; try exact Q13.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [split; assumption | exact (Q2 k c0 Hk0 Hc0) | exact (Q2 k0 c Hk0 Hc0) | exact (Q2 k0 c0 Hk0 Hc0)].
      + intros k0 Hk0; rewrite !Hb1_eq; exact (Q3 k0 Hk0).
      + (* Empty mbarriers *)
        intros k0 r0 Hk0 Hr0; destruct (Q5 k0 r0 Hk0 Hr0) as (mbe & Embe & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
        exists mbe; split; [exact Embe | cbv zeta; split_and; try assumption].
        * intros q0 Hq0; eapply mbar_visible_to_mono; [intros x; apply Hvc_mono | exact (E6 q0 Hq0)].
        * intros c0 Hc0; rewrite (proj1 (proj2 (proj2 (Hraw_eq k0 c0 r0 Hr0)))), (proj1 (proj2 (proj2 (proj2 (Hraw_eq (1 - k0) c0 r0 Hr0))))); exact (E7 c0 Hc0).
        * rewrite (proj1 (proj2 (proj2 (Hraw_eq k0 0 r0 Hr0)))), (proj1 (proj2 (proj2 (Hraw_eq k0 1 r0 Hr0)))),
                  (proj1 (proj2 (proj2 (proj2 (Hraw_eq (1 - k0) 0 r0 Hr0))))), (proj1 (proj2 (proj2 (proj2 (Hraw_eq (1 - k0) 1 r0 Hr0))))); exact E8.
        * intros c0 Hc0 HarrL mbf Embf Hphf x0 Hx0; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0); rewrite (proj1 (proj2 (proj2 (Hraw_eq k0 c0 r0 Hr0)))) in HarrL; exact (E13 c0 Hc0 HarrL mbf Embf Hphf x0 Hx0).
        * intros Hcl c0 Hc0 HarrR mbf Embf Hphf x0 Hx0; assert (Hk1 : 1 - k0 < NC) by (clear - Hk0 Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia);
            rewrite (Hsl_raw (1 - k0) r0 x0 Hk1 Hr0 Hx0); rewrite (proj1 (proj2 (proj2 (proj2 (Hraw_eq (1 - k0) c0 r0 Hr0))))) in HarrR; exact (E14 Hcl c0 Hc0 HarrR mbf Embf Hphf x0 Hx0).
        * intros p' cvc Hp' Hcvc; destruct (E15 p' cvc Hp' Hcvc) as (A1 & A2 & A3); split_and.
          -- intros Hst0 Hsp q0; rewrite Hro_other by (clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia); exact (A1 Hst0 Hsp q0).
          -- intros c0 Hc0 Hfen mbf Embf Hphf x0 Hx0; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0); rewrite (proj1 (proj2 (Hraw_eq k0 c0 r0 Hr0))) in Hfen; exact (A2 c0 Hc0 Hfen mbf Embf Hphf x0 Hx0).
          -- intros Hcl c0 Hc0 Hfen mbf Embf Hphf x0 Hx0; assert (Hk1 : 1 - k0 < NC) by (clear - Hk0 Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia);
               rewrite (Hsl_raw (1 - k0) r0 x0 Hk1 Hr0 Hx0); rewrite (proj1 (proj2 (Hraw_eq (1 - k0) c0 r0 Hr0))) in Hfen; exact (A3 Hcl c0 Hc0 Hfen mbf Embf Hphf x0 Hx0).
      + (* Full mbarriers *)
        intros k0 r0 Hk0 Hr0; destruct (Q6 k0 r0 Hk0 Hr0) as (mbf & Embf & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18).
        exists mbf; split; [exact Embf | cbv zeta; split_and; try assumption].
        * intros q0 Hq0; eapply mbar_visible_to_mono; [intros x; apply Hvc_mono | exact (F3 q0 Hq0)].
        * intros c0 Hc0; rewrite (proj1 (Hraw_eq k0 c0 r0 Hr0)); exact (F17 c0 Hc0).
      + (* Unfenced *)
        intros q0 s0 Hin; destruct (Q7 q0 s0 Hin) as (k0 & c0 & r0 & x0 & Hk0 & Hc0 & Hr0 & Eq0 & Es0 & Hx0 & Hrr).
        exists k0, c0, r0, x0; rewrite (proj2 (proj2 (proj2 (proj2 (Hraw_eq k0 c0 r0 Hr0))))); repeat split; assumption.
      + (* Raw slots *)
        intros k0 r0 x0 Hk0 Hr0 Hx0; cbv zeta; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0).
        destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [Hsf Hq8]; split.
        * unfold slot_store_fenced, role_env; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0), Mn; exact Hsf.
        * intros mbf Embf; cbv zeta; destruct (Hq8 mbf Embf) as [A1 A2]; split; [intros Hlc0; destruct (A1 Hlc0) as (B1 & B2 & B3); split_and; [exact B1 | exact B2 | intros e0 He0; pose proof (B3 e0 He0); pose proof (Hvc_mono env_r env_r); lia] | intro Hlc; destruct (A2 Hlc) as [A2a A2b]; split; [exact A2a|]].
          intros p' Ep'; destruct (A2b p' Ep') as (B1 & B2 & (e & B3a & B3b & B3c) & B4); split_and; [exact B1 | exact B2 | |].
          -- exists e; split_and; [exact B3a | pose proof (Hvc_mono env_r env_r); lia | exact B3c].
          -- intros rr re Hin; destruct (B4 rr re Hin) as (c' & Hc' & Err & Hle); exists c'; split_and; [exact Hc' | exact Err | pose proof (Hvc_mono rr rr); lia].
      + (* Operand slots *)
        intros k0 c0 s isB Hk0 Hc0 Hs ls s0 sl; unfold sl, s0; clear sl s0.
        destruct (Hsl2 (tr_slot tp k0 ls)) as (Ew2 & Ep2 & Hrds2).
        destruct (Q9 k0 c0 s isB Hk0 Hc0 Hs) as (A1 & A2 & A3 & A4 & A5 & A6); fold ls in A1, A2, A3, A4, A5, A6.
        assert (Hjw_eq : op_just_written (cpc' k0 c0) isB s = op_just_written (cpc k0 c0) isB s)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [exact (Hjw' isB s Hs) | reflexivity | reflexivity | reflexivity]).
        assert (Hfw_eq : op_fenced_since_write (cpc' k0 c0) s = op_fenced_since_write (cpc k0 c0) s)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [exact (Hfw' s Hs) | reflexivity | reflexivity | reflexivity]).
        assert (Hgw_eq : c_g_written (cpc' k0 c0) isB = c_g_written (cpc k0 c0) isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [exact (Hgw' isB) | reflexivity | reflexivity | reflexivity]).
        rewrite Ew2, Ep2, Hjw_eq, Hfw_eq, Hgw_eq; split_and; try exact A3.
        * exact (Hown2 (tr_slot tp k0 ls) A1).
        * intros wr we Hw; destruct (A2 wr we Hw) as [Ewr0 Hle]; split; [exact Ewr0 | pose proof (Hvc_mono wr wr); lia].
        * intros Hj; destruct (A4 Hj) as [(we & Ew & Hle) Hp]; split; [exists we; split; [exact Ew | pose proof (Hvc_mono (tr_role k0 c0) (tr_role k0 c0)); lia] | exact Hp].
        * intros Hj; destruct (A5 Hj) as [Hp Hw]; split; [exact Hp | intros we Ew; destruct (Hw we Ew) as [Hp2 Hle]; split; [exact Hp2 | intros c' Hc'; pose proof (Hle c' Hc'); pose proof (Hvc_mono (tr_role k0 c') (tr_role k0 c0)); lia]].
        * intros rr re Hin; destruct (Hrds2 rr re Hin) as [(Hin_ret & -> & ->) | Hin0].
          -- destruct (Hret_op _ Hin_ret) as (stg & x1 & Hstg_ret & Hstg_lt & Heq & Hx1).
             apply tr_slot_inj in Heq; [|unfold ls; apply tr_op_slot_lt_S; assumption | pose proof (tr_op_wgmma_slots_bounds c stg x1 Hc Hstg_lt Hx1); unfold S_, tr_S, SR, OP in *; lia].
             destruct Heq as [-> Ex].
             destruct (tr_op_wgmma_slots_mem c stg x1 Hc Hstg_lt Hx1) as (c1 & isB1 & Hc1 & Ex1); rewrite Ex1 in Ex.
             destruct (tr_op_slot_inj c0 s isB c1 stg isB1 Hc0 Hs Hc1 Hstg_lt Ex) as (_ & -> & _).
             exists c; split_and; [exact Hc | reflexivity | rewrite Mro; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; unfold rs'; cbn [rs_vc]; lia|].
             right; left; unfold cpc'; rewrite (Nat.eqb_refl k), (Nat.eqb_refl c); cbn [andb]; unfold retire_n in Hstg_ret; rewrite Hlen_q in Hstg_ret; exact (proj1 (Hret' stg Hstg_lt) Hstg_ret).
          -- destruct (A6 rr re Hin0) as (c' & Hc' & Err & Hle & Hdisj); exists c'; split_and; [exact Hc' | exact Err | pose proof (Hvc_mono rr rr); lia|].
             destruct Hdisj as [Hq_in | [Hjr | Hdom]].
             ++ unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn; [|left; exact Hq_in | left; exact Hq_in | left; exact Hq_in].
                rewrite <- (firstn_skipn (length (cons_wgmma_queued (cpc k c)) - keep) (cons_wgmma_queued (cpc k c))) in Hq_in.
                apply in_app_or in Hq_in as [Hret_in | Hkept_in]; [right; left; exact (proj1 (Hret' s Hs) Hret_in) | left; rewrite Hwgq'; exact Hkept_in].
             ++ right; left; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn; [exact (proj2 (Hret' s Hs) Hjr) | exact Hjr | exact Hjr | exact Hjr].
             ++ right; right; intros c2 Hc2; pose proof (Hdom c2 Hc2); pose proof (Hvc_mono (tr_role k0 c2) rr); lia.
      + (* Vote slots *)
        intros k0 c0 p_par isB Hk0 Hc0 Hpp ls sl; unfold sl; clear sl.
        pose proof (Hsl_vote k0 c0 p_par isB Hk0 Hc0 Hpp) as Eslv; cbv zeta in Eslv; fold ls in Eslv; rewrite Eslv.
        assert (Hvg_eq : vote_gen (cpc' k0 c0) p_par isB = vote_gen (cpc k0 c0) p_par isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [exact (Hvg' p_par isB Hpp) | reflexivity | reflexivity | reflexivity]).
        rewrite Hvg_eq; pose proof (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp) as Q10'; cbv zeta in Q10'; fold ls in Q10'.
        destruct (vote_gen (cpc k0 c0) p_par isB) as [|t']; [exact Q10'|].
        destruct Q10' as (stmp & rds & Esl & Hstmp & Hpre & Hrds); exists stmp, rds; split_and; [exact Esl | exact Hstmp | |].
        * intros Hpb; apply Hpre; unfold cpc' in Hpb; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn in Hpb; [rewrite Hvpb' in Hpb | | |]; exact Hpb.
        * intros rr rsmp Hin; rewrite Hb1_eq; exact (Hrds rr rsmp Hin).
      + (* Producer queues *)
        intros k0 Hk0; cbv zeta; rewrite Hro_other by (clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia); exact (Q11 k0 Hk0).
      + (* Consumer queues & bulk *)
        intros k0 c0 Hk0 Hc0; cbv zeta; rewrite (Hsl_bulk k0 c0 Hk0 Hc0).
        destruct (Q12 k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        destruct (Nat.eq_dec (tr_role k0 c0) rid) as [Eeq | Hne0].
        * assert (Ekc : k0 = k /\ c0 = c) by (clear - Hc Hc0 Eeq; unfold rid, tr_role, tr_n_roles_cta in *; lia); destruct Ekc as [-> ->].
          assert (Epc' : cpc' k c = pc') by (unfold cpc'; rewrite (Nat.eqb_refl k), (Nat.eqb_refl c); reflexivity).
          rewrite Epc', Hwgp', Hbs', Mro; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; unfold rs';
            cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_bulk_queue rs_bulk_pending rs_vc].
          split_and; [exact Hfa_kept | exact C2 | | | | | |].
          -- intros t ck sub Hpc; destruct sub; try exact I;
               destruct (Hc3' t ck _ Hpc) as (sub0 & Esub0 & Hsub0);
               pose proof (C3 t ck sub0 Esub0) as C3'; destruct sub0; try contradiction;
               intros mbf cvc Embf Hcvc q0; pose proof (C3' mbf cvc Embf Hcvc q0); unfold vc', rs, rid; pose proof (vc_inc_ge (tr_role k c) (rs_vc (es_roles st (tr_role k c))) q0); lia.
          -- intros t ck rem Hpc; exfalso; exact (Hc4' t ck rem Hpc).
          -- intros r0 p' Hr0 Hfen mbf Embf Hphf x0 Hx0; rewrite (Hsl_raw k r0 x0 Hk Hr0 Hx0); rewrite (proj1 (proj2 (Hraw' r0 Hr0))) in Hfen.
             eapply raw_slot_vc_dom_mono; [intros q0; unfold vc', rs, rid; apply vc_inc_ge | exact (C5 r0 p' Hr0 Hfen mbf Embf Hphf x0 Hx0)].
          -- intros wr we Hw; destruct (C6 wr we Hw) as [-> Hle]; split; [reflexivity | unfold vc', rs, rid; pose proof (vc_inc_ge (tr_role k c) (rs_vc (es_roles st (tr_role k c))) (tr_role k c)); lia].
          -- intros rr re Hin; destruct (C7 rr re Hin) as [-> Hle]; split; [reflexivity | unfold vc', rs, rid; pose proof (vc_inc_ge (tr_role k c) (rs_vc (es_roles st (tr_role k c))) (tr_role k c)); lia].
          -- destruct (cons_bulk_stage (cpc k c)) as [|[|[|[|?]]]]; try exact C8;
               (destruct C8 as (B1 & B2 & B3 & B4 & (we & B5 & B6)); split_and; try assumption; exists we; split; [exact B5 | unfold vc', rs, rid; pose proof (vc_inc_ge (tr_role k c) (rs_vc (es_roles st (tr_role k c))) (tr_role k c)); lia]).
        * assert (Hkc_ne : k0 <> k \/ c0 <> c) by (clear - Hne0; unfold rid; destruct (Nat.eq_dec k0 k); [right; intro; subst; exact (Hne0 eq_refl) | left; assumption]).
          assert (Epc' : cpc' k0 c0 = cpc k0 c0) by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; try reflexivity; lia).
          rewrite Epc', Hro_other by exact Hne0; split_and; try assumption.
          intros r0 p' Hr0 Hfen mbf Embf Hphf x0 Hx0; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0); exact (C5 r0 p' Hr0 Hfen mbf Embf Hphf x0 Hx0).
  Qed.

  (** Helper: [ActMbarTryWait] on [tr_mfull tp k r] at [TCPChunk t ck TCCMbarWait]. *)
  Lemma tr_inv_p1_cons_mbar_wait : forall st p ppc cpc k c t ck rest,
    tr_inv_body st p ppc cpc 1 ->
    k < NC -> c < 2 -> t < T -> ck < C ->
    cpc k c = TCPChunk t ck TCCMbarWait ->
    let g := t * C + ck in
    let r := g mod SR in
    let q := g / SR in
    let pc' := TCPChunk t ck (TCCRdPre (trp_cons_rd_pre P k c t ck)) in
    cons_pc_acts k c pc' = rest ->
    epoch_step_outcome st (ActMbarTryWait (tr_role k c) (tr_mfull tp k r) (Nat.odd q) false) <> StepErr /\
    (forall st', epoch_step st (ActMbarTryWait (tr_role k c) (tr_mfull tp k r) (Nat.odd q) false) = Some st' ->
      tr_inv st' (set_prog p (tr_role k c) rest)).
  Proof.
    intros st p ppc cpc k c t ck rest Hinv Hk Hc Ht Hck Epc g r q pc' Hacts'.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    assert (Hr : r < SR) by (unfold r; apply Nat.mod_upper_bound; pose proof (tr_HSR tp Hwf); unfold SR; lia).
    set (rid := tr_role k c).
    assert (Hrid_lt : rid < NC * tr_n_roles_cta) by (clear - Hk Hc; unfold rid, tr_role, tr_n_roles_cta; lia).
    destruct (Q5 k r Hk Hr) as (mbe & Embe & _ & _ & _ & _ & _ & _ & Earrb & _ & _ & Est_le & _).
    destruct (Q6 k r Hk Hr) as (mbf & Embf & Fia & Ffi & Fvis & Fpf_le & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fent & Fcvcs).
    assert (Hrev_g : rev_of SR g r = q) by (clear; unfold rev_of, r, q; rewrite Nat.ltb_irrefl; lia).
    assert (Hent_q : c_entered (cpc k c) r = q) by (rewrite Epc; cbn [c_entered]; fold g; exact Hrev_g).
    assert (Harr_q : c_arrL (cpc k c) r = q) by (rewrite Epc; cbn [c_arrL]; fold g; exact Hrev_g).
    assert (Hpf_lo : q <= mb_phase mbf) by (pose proof (Fent c Hc); lia).
    assert (Hpf_hi : mb_phase mbf <= S q).
    { destruct (Earrb c Hc) as [Hpe_le _]; destruct (tpp_counters_order (ppc k) r) as (_ & _ & _ & Hexp_le); clear - Fpf_le Est_le Hpe_le Hexp_le Harr_q; lia. }
    assert (Hwf_a : act_wf st (ActMbarTryWait rid (tr_mfull tp k r) (Nat.odd q) false) = true).
    { apply tr_act_wf_simple with tp; [exact (ti_n_roles _ _ _ _ _ Hinv) | exact (ti_n_slots _ _ _ _ _ Hinv) | exact (ti_threads _ _ _ _ _ Hinv) | exact Hrid_lt]. }
    unfold epoch_step_outcome, epoch_step; rewrite Hwf_a; cbn [negb epoch_step_core]; rewrite Embf, (Fvis rid Hrid_lt).
    destruct (Bool.eqb (Nat.odd (mb_phase mbf)) (Nat.odd q)) eqn:Epar; [split; [discriminate | intros ? H; discriminate]|].
    assert (Hpf_eq : mb_phase mbf = S q).
    { destruct (Nat.eq_dec (mb_phase mbf) q) as [Heq | Hne]; [rewrite Heq, Bool.eqb_reflx in Epar; discriminate | lia]. }
    destruct (Fcvcs q ltac:(lia)) as [cvc Hcvc]; rewrite Hpf_eq, Hcvc.
    split; [discriminate | intros st' Hs'; injection Hs' as <-].
    set (vc' := vc_join (rs_vc (es_roles st rid)) cvc).
    set (st1 := upd_role st rid (set_role_vc (es_roles st rid) vc')).
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    assert (Hvc_mono : forall q0 x0, rs_vc (es_roles st q0) x0 <= rs_vc (es_roles st1 q0) x0).
    { intros q0 x0; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 rid) as [->|]; [cbn [rs_vc]; unfold vc'; apply vc_join_ge_l | lia]. }
    assert (Hro_other : forall q0, q0 <> rid -> es_roles st1 q0 = es_roles st q0).
    { intros q0 Hne0; unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq q0 rid) Hne0); reflexivity. }
    assert (Hwg_eq : forall q0, wgq_of (es_roles st1 q0) = wgq_of (es_roles st q0)).
    { intros q0; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 rid) as [->|]; reflexivity. }
    assert (Hb1_eq : forall k0 c0, bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0))
      by (intros k0 c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [rewrite Epc; reflexivity | reflexivity | reflexivity | reflexivity]).
    assert (Hent_pc' : forall r0, r0 < SR -> c_entered pc' r0 = if r0 =? r then S q else c_entered (cpc k c) r0).
    { intros r0 Hr0; rewrite Epc; unfold pc'; cbn [c_entered]; fold g; rewrite (rev_of_succ SR g r0 (tr_HSR tp Hwf) Hr0); fold r.
      destruct (Nat.eqb_spec r0 r) as [->|Hner]; [rewrite Hrev_g; lia | reflexivity]. }
    assert (Hraw_same : forall k0 c0 r0, r0 < SR ->
      c_fenced (cpc' k0 c0) r0 = c_fenced (cpc k0 c0) r0 /\
      c_arrL (cpc' k0 c0) r0 = c_arrL (cpc k0 c0) r0 /\
      c_arrR (cpc' k0 c0) r0 = c_arrR (cpc k0 c0) r0)
      by (intros k0 c0 r0 Hr0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; rewrite ?Epc; repeat split).
    clear Earrb Est_le Fpf_le Fent Fcvcs Hwf_a Epar.
    exists ppc, cpc', 1; constructor; cbn [es_n_roles es_n_slots es_role_threads es_mbars es_slots es_bars es_syncs es_unfenced];
      try exact (ti_n_roles _ _ _ _ _ Hinv); try exact (ti_n_slots _ _ _ _ _ Hinv);
      try exact (ti_threads _ _ _ _ _ Hinv); try exact (ti_ppc_wf _ _ _ _ _ Hinv);
      try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq (tr_prod k0) rid) ltac:(clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [->|Hnek]; destruct (Nat.eqb_spec c0 c) as [->|Hnec]; cbn;
        [rewrite Nat.eqb_refl; symmetry; exact Hacts'
        |rewrite (proj2 (Nat.eqb_neq (tr_role k c0) rid) ltac:(clear - Hc Hc0 Hnec; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k c0 Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 rid) ltac:(clear - Hrid_lt Hr0; lia)); exact (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn;
        [split_and; [exact Ht | exact Hck | apply (trp_Hcons_rd_pre tp P Hpok k c t ck Hk Hc Ht Hck)]
        |exact (ti_cpc_wf _ _ _ _ _ Hinv k c0 Hk0 Hc0)
        |exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c Hk0 Hc0)
        |exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros _; assert (Emb1 : es_mbars st1 = es_mbars st) by reflexivity; rewrite Emb1; split_and; try exact Q1; try exact Q4; try exact Q13.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [split; [reflexivity | discriminate] | exact (Q2 k c0 Hk0 Hc0) | exact (Q2 k0 c Hk0 Hc0) | exact (Q2 k0 c0 Hk0 Hc0)].
      + intros k0 Hk0; rewrite !Hb1_eq; exact (Q3 k0 Hk0).
      + intros k0 r0 Hk0 Hr0; destruct (Q5 k0 r0 Hk0 Hr0) as (mbe0 & Embe0 & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
        exists mbe0; split; [exact Embe0 | cbv zeta; split_and; try assumption].
        * intros q0 Hq0; eapply mbar_visible_to_mono; [intros x; apply Hvc_mono | exact (E6 q0 Hq0)].
        * intros c0 Hc0; rewrite (proj1 (proj2 (Hraw_same k0 c0 r0 Hr0))), (proj2 (proj2 (Hraw_same (1 - k0) c0 r0 Hr0))); exact (E7 c0 Hc0).
        * rewrite (proj1 (proj2 (Hraw_same k0 0 r0 Hr0))), (proj1 (proj2 (Hraw_same k0 1 r0 Hr0))),
                  (proj2 (proj2 (Hraw_same (1 - k0) 0 r0 Hr0))), (proj2 (proj2 (Hraw_same (1 - k0) 1 r0 Hr0))); exact E8.
        * intros c0 Hc0 HarrL mbf0 Embf0 Hphf x0 Hx0; rewrite (proj1 (proj2 (Hraw_same k0 c0 r0 Hr0))) in HarrL; exact (E13 c0 Hc0 HarrL mbf0 Embf0 Hphf x0 Hx0).
        * intros Hcl c0 Hc0 HarrR mbf0 Embf0 Hphf x0 Hx0; rewrite (proj2 (proj2 (Hraw_same (1 - k0) c0 r0 Hr0))) in HarrR; exact (E14 Hcl c0 Hc0 HarrR mbf0 Embf0 Hphf x0 Hx0).
        * intros p' cvc0 Hp' Hcvc0; destruct (E15 p' cvc0 Hp' Hcvc0) as (A1 & A2 & A3); split_and.
          -- intros Hst0 Hsp q0; rewrite Hro_other by (clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia); exact (A1 Hst0 Hsp q0).
          -- intros c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (proj1 (Hraw_same k0 c0 r0 Hr0)) in Hfen; exact (A2 c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0).
          -- intros Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (proj1 (Hraw_same (1 - k0) c0 r0 Hr0)) in Hfen; exact (A3 Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0).
      + intros k0 r0 Hk0 Hr0; destruct (Q6 k0 r0 Hk0 Hr0) as (mbf0 & Embf0 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18).
        exists mbf0; split; [exact Embf0 | cbv zeta; split_and; try assumption].
        * intros q0 Hq0; eapply mbar_visible_to_mono; [intros x; apply Hvc_mono | exact (F3 q0 Hq0)].
        * intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [|exact (F17 c0 Hc0) | exact (F17 c Hc0) | exact (F17 c0 Hc0)].
          rewrite (Hent_pc' r0 Hr0); destruct (Nat.eqb_spec r0 r) as [->|]; [rewrite Embf in Embf0; injection Embf0 as <-; lia | exact (F17 c Hc0)].
      + intros q0 s0 Hin; destruct (Q7 q0 s0 Hin) as (k0 & c0 & r0 & x0 & Hk0 & Hc0 & Hr0 & Eq0 & Es0 & Hx0 & Hrr).
        exists k0, c0, r0, x0; split_and; try assumption.
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [rewrite Epc in Hrr; discriminate | exact Hrr | exact Hrr | exact Hrr].
      + intros k0 r0 x0 Hk0 Hr0 Hx0; cbv zeta; destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [Hsf Hq8]; split; [exact Hsf|].
        intros mbf0 Embf0; cbv zeta; destruct (Hq8 mbf0 Embf0) as [A1 A2]; split; [intros Hlc0; destruct (A1 Hlc0) as (B1 & B2 & B3); split_and; [exact B1 | exact B2 | intros e0 He0; pose proof (B3 e0 He0); pose proof (Hvc_mono env_r env_r); lia] | intro Hlc; destruct (A2 Hlc) as [A2a A2b]; split; [exact A2a|]].
        intros p' Ep'; destruct (A2b p' Ep') as (B1 & B2 & (e & B3a & B3b & B3c) & B4); split_and; [exact B1 | exact B2 | |].
        * exists e; split_and; [exact B3a | pose proof (Hvc_mono env_r env_r); lia | exact B3c].
        * intros rr re Hin; destruct (B4 rr re Hin) as (c' & Hc' & Err & Hle); exists c'; split_and; [exact Hc' | exact Err | pose proof (Hvc_mono rr rr); lia].
      + intros k0 c0 s isB Hk0 Hc0 Hs; cbv zeta.
        destruct (Q9 k0 c0 s isB Hk0 Hc0 Hs) as (A1 & A2 & A3 & A4 & A5 & A6).
        assert (Hsame : op_just_written (cpc' k0 c0) isB s = op_just_written (cpc k0 c0) isB s /\
                        op_fenced_since_write (cpc' k0 c0) s = op_fenced_since_write (cpc k0 c0) s /\
                        c_g_written (cpc' k0 c0) isB = c_g_written (cpc k0 c0) isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; rewrite ?Epc; repeat split).
        rewrite (proj1 Hsame), (proj1 (proj2 Hsame)), (proj2 (proj2 Hsame)); split_and; try exact A3.
        * eapply owner_eq_wgmma_ext; [intros q0 Hq0; rewrite Hwg_eq; reflexivity | exact A1].
        * intros wr we Hw; destruct (A2 wr we Hw) as [Ewr0 Hle]; split; [exact Ewr0 | pose proof (Hvc_mono wr wr); lia].
        * intros Hj; destruct (A4 Hj) as [(we & Ew & Hle) Hp]; split; [exists we; split; [exact Ew | pose proof (Hvc_mono (tr_role k0 c0) (tr_role k0 c0)); lia] | exact Hp].
        * intros Hj; destruct (A5 Hj) as [Hp Hw]; split; [exact Hp | intros we Ew; destruct (Hw we Ew) as [Hp2 Hle]; split; [exact Hp2 | intros c' Hc'; pose proof (Hle c' Hc'); pose proof (Hvc_mono (tr_role k0 c') (tr_role k0 c0)); lia]].
        * intros rr re Hin; destruct (A6 rr re Hin) as (c' & Hc' & Err & Hle & Hdisj); exists c'; split_and; [exact Hc' | exact Err | pose proof (Hvc_mono rr rr); lia|].
          assert (Hq_same : cons_wgmma_queued (cpc' k0 c') = cons_wgmma_queued (cpc k0 c') /\ op_just_retired (cpc' k0 c') s = op_just_retired (cpc k0 c') s)
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn; rewrite ?Epc; split; reflexivity).
          rewrite (proj1 Hq_same), (proj2 Hq_same); destruct Hdisj as [H1 | [H2 | H3]]; [left; exact H1 | right; left; exact H2 | right; right; intros c2 Hc2; pose proof (H3 c2 Hc2); pose proof (Hvc_mono (tr_role k0 c2) rr); lia].
      + intros k0 c0 p_par isB Hk0 Hc0 Hpp; cbv zeta.
        assert (Hvg : vote_gen (cpc' k0 c0) p_par isB = vote_gen (cpc k0 c0) p_par isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; rewrite ?Epc; reflexivity).
        rewrite Hvg; pose proof (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp) as Q10'; destruct (vote_gen (cpc k0 c0) p_par isB) as [|t']; [exact Q10'|].
        destruct Q10' as (stmp & rds & Esl & Hstmp & Hpre & Hrds); exists stmp, rds; split_and; [exact Esl | exact Hstmp | |].
        * intros Hpb; apply Hpre; unfold cpc' in Hpb; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn in Hpb; rewrite ?Epc; exact Hpb.
        * intros rr rsmp Hin; rewrite Hb1_eq; exact (Hrds rr rsmp Hin).
      + intros k0 Hk0; cbv zeta; rewrite Hro_other by (clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia); exact (Q11 k0 Hk0).
      + intros k0 c0 Hk0 Hc0; cbv zeta; destruct (Q12 k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        destruct (Nat.eq_dec (tr_role k0 c0) rid) as [Eeq | Hne0].
        * assert (Ekc : k0 = k /\ c0 = c) by (clear - Hc Hc0 Eeq; unfold rid, tr_role, tr_n_roles_cta in *; lia); destruct Ekc as [-> ->].
          assert (Epc' : cpc' k c = pc') by (unfold cpc'; rewrite (Nat.eqb_refl k), (Nat.eqb_refl c); reflexivity).
          rewrite Epc'; unfold st1, set_role_vc; cbn [es_roles upd_role]; rewrite Nat.eqb_refl;
            cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_bulk_queue rs_bulk_pending rs_vc].
          rewrite Epc in C1, C2, C5, C8; split_and; try assumption.
          -- intros t0 ck0 sub0 Hpc0; unfold pc' in Hpc0; injection Hpc0 as <- <- <-.
             intros mbf0 cvc0 Embf0 Hcvc0 q0; fold g r q in Embf0, Hcvc0; rewrite Embf in Embf0; injection Embf0 as <-; rewrite Hcvc in Hcvc0; injection Hcvc0 as <-; unfold vc'; apply vc_join_ge_r.
          -- intros t0 ck0 rem0 Hpc0; unfold pc' in Hpc0; discriminate.
          -- intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; eapply raw_slot_vc_dom_mono; [intros q0; unfold vc', rid; apply vc_join_ge_l | exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0)].
          -- intros wr we Hw; destruct (C6 wr we Hw) as [-> Hle]; split; [reflexivity | unfold vc', rid; pose proof (vc_join_ge_l (rs_vc (es_roles st (tr_role k c))) cvc (tr_role k c)); lia].
          -- intros rr re Hin; destruct (C7 rr re Hin) as [-> Hle]; split; [reflexivity | unfold vc', rid; pose proof (vc_join_ge_l (rs_vc (es_roles st (tr_role k c))) cvc (tr_role k c)); lia].
        * assert (Epc' : cpc' k0 c0 = cpc k0 c0) by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; try reflexivity; exfalso; apply Hne0; unfold rid; congruence).
          rewrite Epc', Hro_other by exact Hne0; exact (Q12 k0 c0 Hk0 Hc0).
  Qed.

  (** Helper: [ActGenericRead] on a raw slot during [TCCRdPre | TCCRdMid | TCCRdPost]. *)
  Lemma tr_inv_p1_cons_raw_read : forall st p ppc cpc k c t ck sub sub' x rest,
    tr_inv_body st p ppc cpc 1 ->
    k < NC -> c < 2 -> t < T -> ck < C ->
    cpc k c = TCPChunk t ck sub ->
    let g := t * C + ck in
    let r := g mod SR in
    let q := g / SR in
    In x (tr_raw_stage_slots tp r) ->
    (match sub with TCCRdPre _ | TCCRdMid _ | TCCRdPost _ => True | _ => False end) ->
    (match sub' with TCCRdPre _ | TCCRdMid _ | TCCRdPost _ => True | _ => False end) ->
    (match sub, sub' with
     | TCCRdPre _, TCCRdPre _ | TCCRdMid _, TCCRdMid _ | TCCRdPost _, TCCRdPost _ => True
     | _, _ => False end) ->
    let pc' := TCPChunk t ck sub' in
    cpc_wf k c pc' ->
    cons_pc_acts k c pc' = rest ->
    epoch_step_outcome st (ActGenericRead (tr_role k c) (tr_slot tp k x)) <> StepErr /\
    (forall st', epoch_step st (ActGenericRead (tr_role k c) (tr_slot tp k x)) = Some st' ->
      tr_inv st' (set_prog p (tr_role k c) rest)).
  Proof.
    intros st p ppc cpc k c t ck sub sub' x rest Hinv Hk Hc Ht Hck Epc g r q Hx Hsub Hsub' Hsame_tag pc' Hwf' Hacts'.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    assert (Hr : r < SR) by (unfold r; apply Nat.mod_upper_bound; pose proof (tr_HSR tp Hwf); unfold SR; lia).
    set (rid := tr_role k c).
    assert (Hrid_lt : rid < NC * tr_n_roles_cta) by (clear - Hk Hc; unfold rid, tr_role, tr_n_roles_cta; lia).
    set (s0 := tr_slot tp k x).
    assert (Hs0_lt : s0 < NC * S_).
    { unfold s0, tr_slot; pose proof (tr_raw_slot_lt_S r x Hr Hx); unfold S_, NC, tr_n_ctas in *; case_eq (tr_clustered tp); intros Hcl; rewrite Hcl in Hk; destruct k as [|[|?]]; lia. }
    assert (Hwf_a : act_wf st (ActGenericRead rid s0) = true).
    { apply tr_act_wf_simple with tp; [exact (ti_n_roles _ _ _ _ _ Hinv) | exact (ti_n_slots _ _ _ _ _ Hinv) | exact (ti_threads _ _ _ _ _ Hinv) | split; assumption]. }
    destruct (Q5 k r Hk Hr) as (mbe & Embe & _ & _ & _ & _ & _ & _ & Earrb & _ & _ & Est_le & _).
    destruct (Q6 k r Hk Hr) as (mbf & Embf & Fia & Ffi & Fvis & Fpf_le & Fexp_le & Farr & Fra_le & Fra_hi & Fob_le & Fob_hi & Fpb_b & Fiss_eq & Fslots & Fcmp_le & Ftx0 & Ftx1 & Fent & Fcvcs).
    assert (Hrev_g : rev_of SR g r = q) by (clear; unfold rev_of, r, q; rewrite Nat.ltb_irrefl; lia).
    assert (Hent_s : c_entered (cpc k c) r = S q).
    { rewrite Epc; destruct sub; try contradiction; cbn [c_entered]; fold g; rewrite (rev_of_succ SR g r (tr_HSR tp Hwf) Hr); fold r; rewrite Nat.eqb_refl, Hrev_g; lia. }
    assert (Hfen_q : c_fenced (cpc k c) r = q) by (rewrite Epc; destruct sub; try contradiction; cbn [c_fenced]; fold g; exact Hrev_g).
    assert (HarrL_q : c_arrL (cpc k c) r = q) by (rewrite Epc; destruct sub; try contradiction; cbn [c_arrL]; fold g; exact Hrev_g).
    assert (HarrR_q : c_arrR (cpc k c) r = q) by (rewrite Epc; destruct sub; try contradiction; cbn [c_arrR]; fold g; exact Hrev_g).
    (* Show mb_phase mbf = S q and raw_leg_of ppc k r x = S q *)
    assert (Hleg_le : raw_leg_of ppc k r x <= S q).
    { unfold raw_leg_of.
      destruct (Nat.eqb_spec x (tr_rawA_loc tp r)).
      - destruct (tpp_counters_order (ppc k) r) as (_ & _ & O3 & O4); destruct (Earrb c Hc) as [Hpe_le _]; clear - O3 O4 Est_le Hpe_le HarrL_q; lia.
      - case_eq (tr_clustered tp); intros Hcl.
        + destruct (Nat.eqb_spec x (tr_rawB_of_loc tp k r)).
          * destruct (tpp_counters_order (ppc k) r) as (_ & O2 & O3 & O4); destruct (Earrb c Hc) as [Hpe_le _]; clear - O2 O3 O4 Est_le Hpe_le HarrL_q; lia.
          * assert (Hk1 : 1 - k < NC) by (clear - Hk Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia).
            destruct (Q5 (1 - k) r Hk1 Hr) as (mbe1 & _ & _ & _ & _ & _ & _ & _ & Earrb1 & _ & _ & Est_le1 & _).
            destruct (Earrb1 c Hc) as (_ & _ & Hr1); destruct (Hr1 Hcl) as [Hpe1_le _].
            replace (1 - (1 - k)) with k in Hpe1_le by (clear - Hk Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia).
            destruct (tpp_counters_order (ppc (1 - k)) r) as (O1 & O2 & O3 & O4); clear - O1 O2 O3 O4 Est_le1 Hpe1_le HarrR_q; lia.
        + destruct (tpp_counters_order (ppc k) r) as (_ & O2 & O3 & O4); destruct (Earrb c Hc) as [Hpe_le _]; clear - O2 O3 O4 Est_le Hpe_le HarrL_q; lia. }
    assert (Hpf_le_leg : mb_phase mbf <= raw_leg_of ppc k r x).
    { unfold raw_leg_of; destruct (Nat.eqb_spec x (tr_rawA_loc tp r)); [exact Fra_le|];
        case_eq (tr_clustered tp); intros Hcl; [destruct (Nat.eqb_spec x (tr_rawB_of_loc tp k r)); [exact Fob_le | exact (proj1 (Fpb_b Hcl))] | exact Fob_le]. }
    assert (Hpf_eq : mb_phase mbf = S q /\ raw_leg_of ppc k r x = S q) by (pose proof (Fent c Hc); clear - Hent_s Hleg_le Hpf_le_leg H; lia).
    destruct Hpf_eq as [Hpf_sq Hleg_sq].
    (* Discharge GenericRead preconditions from Q8 + C3 *)
    destruct (Q8 k r x Hk Hr Hx) as [Hsf Hq8].
    destruct (Hq8 mbf Embf) as [_ Hq8'].
    destruct (Hq8' ltac:(lia)) as [_ Hqs].
    destruct (Hqs q Hpf_sq) as (Hpx & Hown & (e & Ewr & He_le & Hcvc_e) & Hrds).
    destruct (Fcvcs q ltac:(lia)) as [cvc Hcvc].
    destruct (Q12 k c Hk Hc) as (_ & _ & C3k & _).
    assert (He_vis : e <= rs_vc (es_roles st rid) env_r).
    { pose proof (C3k t ck sub Epc) as C3'; destruct sub; try contradiction;
        cbv zeta in C3'; fold g r q in C3'; pose proof (C3' mbf cvc Embf Hcvc env_r); pose proof (Hcvc_e cvc Hcvc); unfold rid; lia. }
    (* Compute epoch_step *)
    set (rs := es_roles st rid).
    set (vc' := vc_inc rid (rs_vc rs)).
    set (sl0 := es_slots st s0).
    set (sl1 := mk_slot_record (sl_writer sl0) (epoch_pair_add rid (vc' rid) (sl_readers sl0)) (sl_proxy sl0) (sl_owner sl0)).
    set (st1 := upd_slot (upd_role (set_unfenced st (unfenced_add rid s0 (es_unfenced st))) rid (set_role_vc rs vc')) s0 sl1).
    assert (Hs1 : epoch_step st (ActGenericRead rid s0) = Some st1).
    { rewrite epoch_step_unfold_wf by exact Hwf_a; cbn [epoch_step_core]; fold rs s0.
      assert (Hp_ok : proxy_generic_ok (sl_proxy (es_slots st s0)) = true) by (unfold s0; rewrite Hpx; reflexivity).
      assert (Ho_ok : slot_owner_allows_generic_read (sl_owner (es_slots st s0)) = true) by (unfold s0; rewrite Hown; reflexivity).
      assert (Hv_ok : slot_has_visible_writer (rs_vc rs) (es_slots st s0) = true)
        by (unfold slot_has_visible_writer, s0; rewrite Ewr; unfold vc_happens_after; fold rs in He_vis; rewrite (proj2 (Nat.leb_le _ _) He_vis); reflexivity).
      rewrite Hp_ok, Ho_ok, Hv_ok; reflexivity. }
    destruct (epoch_step_outcome_of_some _ _ _ Hs1) as [Hne Huniq].
    split; [exact Hne | intros st' Hs'; rewrite (Huniq st' Hs')].
    clear Earrb Est_le Fpf_le Fexp_le Farr Fra_le Fra_hi Fob_le Fob_hi Fpb_b Fiss_eq Fslots Fcmp_le Ftx0 Ftx1 Fent Fcvcs Hwf_a Hs1 Hne Huniq Hs' Hsf Hq8 Hq8' Hqs Hrds C3k He_vis Hcvc_e Hcvc.
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    assert (Hvc_mono : forall q0 x0, rs_vc (es_roles st q0) x0 <= rs_vc (es_roles st1 q0) x0).
    { intros q0 x0; unfold st1; cbn [es_roles set_unfenced upd_slot upd_role]; destruct (Nat.eqb_spec q0 rid) as [->|]; [cbn [rs_vc]; unfold vc'; apply vc_inc_ge | lia]. }
    assert (Hro_other : forall q0, q0 <> rid -> es_roles st1 q0 = es_roles st q0).
    { intros q0 Hne0; unfold st1; cbn [es_roles set_unfenced upd_slot upd_role]; rewrite (proj2 (Nat.eqb_neq q0 rid) Hne0); reflexivity. }
    assert (Hwg_eq : forall q0, wgq_of (es_roles st1 q0) = wgq_of (es_roles st q0)).
    { intros q0; unfold st1; cbn [es_roles set_unfenced upd_slot upd_role]; destruct (Nat.eqb_spec q0 rid) as [->|]; reflexivity. }
    assert (Hsl_ne : forall s', s' <> s0 -> es_slots st1 s' = es_slots st s').
    { intros s' Hnes; unfold st1; cbn [es_slots set_unfenced upd_slot upd_role]; rewrite (proj2 (Nat.eqb_neq s' s0) Hnes); reflexivity. }
    assert (Hpc_all_same :
      bar1_epoch pc' = bar1_epoch (cpc k c) /\
      (forall r0, r0 < SR -> c_entered pc' r0 = c_entered (cpc k c) r0 /\ c_fenced pc' r0 = c_fenced (cpc k c) r0 /\
        c_arrL pc' r0 = c_arrL (cpc k c) r0 /\ c_arrR pc' r0 = c_arrR (cpc k c) r0 /\
        cons_reading_raw pc' r0 = cons_reading_raw (cpc k c) r0) /\
      cons_wgmma_queued pc' = cons_wgmma_queued (cpc k c) /\ cons_wgmma_pending pc' = cons_wgmma_pending (cpc k c) /\
      (forall s', op_just_retired pc' s' = op_just_retired (cpc k c) s') /\
      (forall isB s', op_just_written pc' isB s' = op_just_written (cpc k c) isB s') /\
      (forall s', op_fenced_since_write pc' s' = op_fenced_since_write (cpc k c) s') /\
      (forall isB, c_g_written pc' isB = c_g_written (cpc k c) isB) /\
      (forall p_par isB, vote_gen pc' p_par isB = vote_gen (cpc k c) p_par isB) /\
      (forall t' isB, vote_pre_bar1 pc' t' isB = vote_pre_bar1 (cpc k c) t' isB) /\
      cons_bulk_stage pc' = cons_bulk_stage (cpc k c)).
    { rewrite Epc; unfold pc'; destruct sub, sub'; try contradiction; repeat split. }
    destruct Hpc_all_same as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11).
    assert (Hdom_st1 : forall vc rr er0 s', rr <> rid -> raw_slot_vc_dom vc (es_slots st s') rr er0 -> raw_slot_vc_dom vc (es_slots st1 s') rr er0).
    { intros vc rr er0 s' Hnerr [Hdw Hdr]; unfold st1; cbn [es_slots set_unfenced upd_slot upd_role].
      destruct (Nat.eqb_spec s' s0) as [->|]; [|split; assumption].
      unfold sl1, sl0; cbn [sl_writer sl_readers]; split; [exact Hdw|].
      intros e0 Hin; apply epoch_pair_add_in in Hin as [[Heq _] | Hin]; [contradiction | exact (Hdr e0 Hin)]. }
    assert (Hmeta1 : es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
                     es_role_threads st1 = es_role_threads st /\ es_mbars st1 = es_mbars st /\
                     es_bars st1 = es_bars st /\ es_syncs st1 = es_syncs st /\
                     es_unfenced st1 = unfenced_add rid s0 (es_unfenced st) /\
                     es_slots st1 s0 = sl1 /\ es_roles st1 rid = set_role_vc rs vc').
    { unfold st1; repeat split; cbn [es_slots es_roles upd_slot upd_role set_unfenced]; rewrite Nat.eqb_refl; reflexivity. }
    destruct Hmeta1 as (Mn & Ms & Mth & Mmb & Mba & Msyn & Hunf1 & Esl1 & Hro_rid).
    clearbody st1.
    exists ppc, cpc', 1; constructor;
      try (rewrite Mn; exact (ti_n_roles _ _ _ _ _ Hinv)); try (rewrite Ms; exact (ti_n_slots _ _ _ _ _ Hinv));
      try (rewrite Mth; exact (ti_threads _ _ _ _ _ Hinv)); try exact (ti_ppc_wf _ _ _ _ _ Hinv);
      try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq (tr_prod k0) rid) ltac:(clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [->|Hnek]; destruct (Nat.eqb_spec c0 c) as [->|Hnec]; cbn;
        [rewrite Nat.eqb_refl; symmetry; exact Hacts'
        |rewrite (proj2 (Nat.eqb_neq (tr_role k c0) rid) ltac:(clear - Hc Hc0 Hnec; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k c0 Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 rid) ltac:(clear - Hrid_lt Hr0; lia)); exact (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [exact Hwf' | exact (ti_cpc_wf _ _ _ _ _ Hinv k c0 Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros _; rewrite Mmb, Mba, Msyn, Hunf1; split_and; try exact Q1; try exact Q4; try exact Q13.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [split; [reflexivity | discriminate] | exact (Q2 k c0 Hk0 Hc0) | exact (Q2 k0 c Hk0 Hc0) | exact (Q2 k0 c0 Hk0 Hc0)].
      + intros k0 Hk0; assert (Hb1_eq : forall c0, bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0))
          by (intro c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [exact S1 | reflexivity | reflexivity | reflexivity]);
        rewrite !Hb1_eq; exact (Q3 k0 Hk0).
      + (* Empty mbarriers *)
        intros k0 r0 Hk0 Hr0; destruct (Q5 k0 r0 Hk0 Hr0) as (mbe0 & Embe0 & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
        assert (Hraw_k0 : forall j c0, c_fenced (cpc' j c0) r0 = c_fenced (cpc j c0) r0 /\ c_arrL (cpc' j c0) r0 = c_arrL (cpc j c0) r0 /\ c_arrR (cpc' j c0) r0 = c_arrR (cpc j c0) r0)
          by (intros j c0; unfold cpc'; destruct (Nat.eqb_spec j k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [destruct (S2 r0 Hr0) as (_ & ? & ? & ? & _); repeat split; assumption | repeat split | repeat split | repeat split]).
        exists mbe0; split; [exact Embe0 | cbv zeta; split_and; try assumption].
        * intros q0 Hq0; eapply mbar_visible_to_mono; [intros x1; apply Hvc_mono | exact (E6 q0 Hq0)].
        * intros c0 Hc0; rewrite (proj1 (proj2 (Hraw_k0 k0 c0))), (proj2 (proj2 (Hraw_k0 (1 - k0) c0))); exact (E7 c0 Hc0).
        * rewrite (proj1 (proj2 (Hraw_k0 k0 0))), (proj1 (proj2 (Hraw_k0 k0 1))), (proj2 (proj2 (Hraw_k0 (1 - k0) 0))), (proj2 (proj2 (Hraw_k0 (1 - k0) 1))); exact E8.
        * intros c0 Hc0 HarrL mbf0 Embf0 Hphf x0 Hx0; rewrite (proj1 (proj2 (Hraw_k0 k0 c0))) in HarrL.
          destruct (Nat.eq_dec (tr_role k0 c0) rid) as [Eeq | Hnerr]; [|apply Hdom_st1; [exact Hnerr | exact (E13 c0 Hc0 HarrL mbf0 Embf0 Hphf x0 Hx0)]].
          assert (Ekc : k0 = k /\ c0 = c) by (clear - Hc Hc0 Eeq; unfold rid, tr_role, tr_n_roles_cta in *; lia); destruct Ekc as [-> ->].
          destruct (Nat.eq_dec r0 r) as [-> | Hner];
            [rewrite Embf in Embf0; injection Embf0 as <-; clear - HarrL HarrL_q Hphf Hpf_sq; lia
            |rewrite Hsl_ne; [exact (E13 c Hc HarrL mbf0 Embf0 Hphf x0 Hx0) | intro Heq; unfold s0 in Heq; apply tr_slot_inj in Heq; [|apply tr_raw_slot_lt_S with r0; assumption | apply tr_raw_slot_lt_S with r; assumption]; destruct Heq as [_ Ex]; exact (Hner (tr_raw_stage_slots_disj r0 r x0 Hr0 Hr Hx0 ltac:(rewrite Ex; exact Hx)))]].
        * intros Hcl c0 Hc0 HarrR mbf0 Embf0 Hphf x0 Hx0; rewrite (proj2 (proj2 (Hraw_k0 (1 - k0) c0))) in HarrR.
          destruct (Nat.eq_dec (tr_role (1 - k0) c0) rid) as [Eeq | Hnerr]; [|apply Hdom_st1; [exact Hnerr | exact (E14 Hcl c0 Hc0 HarrR mbf0 Embf0 Hphf x0 Hx0)]].
          assert (Ekc : 1 - k0 = k /\ c0 = c) by (clear - Hc Hc0 Eeq; unfold rid, tr_role, tr_n_roles_cta in *; lia); destruct Ekc as [Ek1 ->].
          destruct (Nat.eq_dec r0 r) as [-> | Hner];
            [rewrite Ek1, Embf in Embf0; injection Embf0 as <-; rewrite Ek1 in HarrR; clear - HarrR HarrR_q Hphf Hpf_sq; lia
            |rewrite Hsl_ne; [exact (E14 Hcl c Hc HarrR mbf0 Embf0 Hphf x0 Hx0) | intro Heq; unfold s0 in Heq; apply tr_slot_inj in Heq; [|apply tr_raw_slot_lt_S with r0; assumption | apply tr_raw_slot_lt_S with r; assumption]; destruct Heq as [_ Ex]; exact (Hner (tr_raw_stage_slots_disj r0 r x0 Hr0 Hr Hx0 ltac:(rewrite Ex; exact Hx)))]].
        * intros p' cvc0 Hp' Hcvc0; destruct (E15 p' cvc0 Hp' Hcvc0) as (A1 & A2 & A3); split_and.
          -- intros Hst0 Hsp q0; rewrite Hro_other by (clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia); exact (A1 Hst0 Hsp q0).
          -- intros c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (proj1 (Hraw_k0 k0 c0)) in Hfen.
             destruct (Nat.eq_dec (tr_role k0 c0) rid) as [Eeq | Hnerr]; [|apply Hdom_st1; [exact Hnerr | exact (A2 c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0)]].
             assert (Ekc : k0 = k /\ c0 = c) by (clear - Hc Hc0 Eeq; unfold rid, tr_role, tr_n_roles_cta in *; lia); destruct Ekc as [-> ->].
             destruct (Nat.eq_dec r0 r) as [-> | Hner];
               [rewrite Embf in Embf0; injection Embf0 as <-; clear - Hfen Hfen_q Hphf Hpf_sq; lia
               |rewrite Hsl_ne; [exact (A2 c Hc Hfen mbf0 Embf0 Hphf x0 Hx0) | intro Heq; unfold s0 in Heq; apply tr_slot_inj in Heq; [|apply tr_raw_slot_lt_S with r0; assumption | apply tr_raw_slot_lt_S with r; assumption]; destruct Heq as [_ Ex]; exact (Hner (tr_raw_stage_slots_disj r0 r x0 Hr0 Hr Hx0 ltac:(rewrite Ex; exact Hx)))]].
          -- intros Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (proj1 (Hraw_k0 (1 - k0) c0)) in Hfen.
             destruct (Nat.eq_dec (tr_role (1 - k0) c0) rid) as [Eeq | Hnerr]; [|apply Hdom_st1; [exact Hnerr | exact (A3 Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0)]].
             assert (Ekc : 1 - k0 = k /\ c0 = c) by (clear - Hc Hc0 Eeq; unfold rid, tr_role, tr_n_roles_cta in *; lia); destruct Ekc as [Ek1 ->].
             destruct (Nat.eq_dec r0 r) as [-> | Hner];
               [rewrite Ek1, Embf in Embf0; injection Embf0 as <-; rewrite Ek1 in Hfen; clear - Hfen Hfen_q Hphf Hpf_sq; lia
               |rewrite Hsl_ne; [exact (A3 Hcl c Hc Hfen mbf0 Embf0 Hphf x0 Hx0) | intro Heq; unfold s0 in Heq; apply tr_slot_inj in Heq; [|apply tr_raw_slot_lt_S with r0; assumption | apply tr_raw_slot_lt_S with r; assumption]; destruct Heq as [_ Ex]; exact (Hner (tr_raw_stage_slots_disj r0 r x0 Hr0 Hr Hx0 ltac:(rewrite Ex; exact Hx)))]].
      + (* Full mbarriers *)
        intros k0 r0 Hk0 Hr0; destruct (Q6 k0 r0 Hk0 Hr0) as (mbf0 & Embf0 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18).
        exists mbf0; split; [exact Embf0 | cbv zeta; split_and; try assumption].
        * intros q0 Hq0; eapply mbar_visible_to_mono; [intros x1; apply Hvc_mono | exact (F3 q0 Hq0)].
        * intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite (proj1 (S2 r0 Hr0)) | | |]; exact (F17 _ Hc0).
      + (* Unfenced *)
        intros q0 s' Hin; apply unfenced_add_in in Hin as [[-> ->] | Hin0].
        * exists k, c, r, x; split_and; try assumption; try reflexivity.
          unfold cpc'; rewrite (Nat.eqb_refl k), (Nat.eqb_refl c); cbn [andb]; unfold pc'; destruct sub'; try contradiction; cbn [cons_reading_raw]; fold g r; apply Nat.eqb_refl.
        * destruct (Q7 q0 s' Hin0) as (k0 & c0 & r0 & x0 & Hk0 & Hc0 & Hr0 & Eq0 & Es0 & Hx0 & Hrr).
          exists k0, c0, r0, x0; split_and; try assumption.
          unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite (proj2 (proj2 (proj2 (proj2 (S2 r0 Hr0))))) | | |]; exact Hrr.
      + (* Raw slots *)
        intros k0 r0 x0 Hk0 Hr0 Hx0; cbv zeta; destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [Hsf Hq8].
        destruct (Nat.eq_dec (tr_slot tp k0 x0) s0) as [Esl | Hnes].
        * assert (Ekrx : k0 = k /\ r0 = r /\ x0 = x).
          { unfold s0 in Esl; apply tr_slot_inj in Esl; [|apply tr_raw_slot_lt_S with r0; assumption | apply tr_raw_slot_lt_S with r; assumption].
            destruct Esl as [-> ->]; split_and; [reflexivity | exact (tr_raw_stage_slots_disj r0 r x Hr0 Hr Hx0 Hx) | reflexivity]. }
          destruct Ekrx as [-> [-> ->]].
          fold s0; rewrite Esl1; split.
          -- unfold slot_store_fenced, role_env; rewrite Esl1, Mn; exact Hsf.
          -- intros mbf0 Embf0; cbv zeta; destruct (Hq8 mbf0 Embf0) as [A1 A2]; split; [intros Hlc0; destruct (A1 Hlc0) as (B1 & B2 & B3); split_and; [exact B1 | exact B2 | intros e0 He0; pose proof (B3 e0 He0); pose proof (Hvc_mono env_r env_r); lia] | intro Hlc; destruct (A2 Hlc) as [A2a A2b]; split].
             ++ intros H0; rewrite Embf in Embf0; injection Embf0 as <-; lia.
             ++ intros p' Ep'; destruct (A2b p' Ep') as (B1 & B2 & (e0 & B3a & B3b & B3c) & B4); split_and; [exact B1 | exact B2 | |].
                ** exists e0; split_and; [exact B3a | pose proof (Hvc_mono env_r env_r); lia | exact B3c].
                ** intros rr re Hin; unfold sl1, sl0 in Hin; cbn [sl_readers] in Hin; apply epoch_pair_add_in in Hin as [[-> ->] | Hin0].
                   --- exists c; split_and; [exact Hc | reflexivity | rewrite Hro_rid; unfold set_role_vc; cbn [rs_vc]; lia].
                   --- destruct (B4 rr re Hin0) as (c' & Hc' & Err & Hle); exists c'; split_and; [exact Hc' | exact Err | pose proof (Hvc_mono rr rr); lia].
        * rewrite (Hsl_ne _ Hnes); split.
          -- unfold slot_store_fenced, role_env; rewrite (Hsl_ne _ Hnes), Mn; exact Hsf.
          -- intros mbf0 Embf0; cbv zeta; destruct (Hq8 mbf0 Embf0) as [A1 A2]; split; [intros Hlc0; destruct (A1 Hlc0) as (B1 & B2 & B3); split_and; [exact B1 | exact B2 | intros e0 He0; pose proof (B3 e0 He0); pose proof (Hvc_mono env_r env_r); lia] | intro Hlc; destruct (A2 Hlc) as [A2a A2b]; split; [exact A2a|]].
             intros p' Ep'; destruct (A2b p' Ep') as (B1 & B2 & (e0 & B3a & B3b & B3c) & B4); split_and; [exact B1 | exact B2 | |].
             ++ exists e0; split_and; [exact B3a | pose proof (Hvc_mono env_r env_r); lia | exact B3c].
             ++ intros rr re Hin; destruct (B4 rr re Hin) as (c' & Hc' & Err & Hle); exists c'; split_and; [exact Hc' | exact Err | pose proof (Hvc_mono rr rr); lia].
      + (* Operand slots *)
        intros k0 c0 s isB Hk0 Hc0 Hs ls s0' sl; unfold sl, s0'; clear sl s0'.
        assert (Hnes : tr_slot tp k0 ls <> s0).
        { intro Heq; unfold s0 in Heq; apply tr_slot_inj in Heq; [|unfold ls; apply tr_op_slot_lt_S; assumption | apply tr_raw_slot_lt_S with r; assumption].
          destruct Heq as [_ Ex]; pose proof (tr_op_slot_bounds c0 s isB Hc0 Hs) as Hb; cbv zeta in Hb; pose proof (tr_raw_slot_bounds r x Hr Hx) as Hb2; clear - Ex Hb Hb2; unfold ls in Ex; destruct isB; lia. }
        rewrite (Hsl_ne _ Hnes); destruct (Q9 k0 c0 s isB Hk0 Hc0 Hs) as (A1 & A2 & A3 & A4 & A5 & A6); fold ls in A1, A2, A3, A4, A5, A6.
        assert (Hsame : op_just_written (cpc' k0 c0) isB s = op_just_written (cpc k0 c0) isB s /\
                        op_fenced_since_write (cpc' k0 c0) s = op_fenced_since_write (cpc k0 c0) s /\
                        c_g_written (cpc' k0 c0) isB = c_g_written (cpc k0 c0) isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [split_and; [apply S6 | apply S7 | apply S8] | repeat split | repeat split | repeat split]).
        rewrite (proj1 Hsame), (proj1 (proj2 Hsame)), (proj2 (proj2 Hsame)); split_and; try exact A3.
        * eapply owner_eq_wgmma_ext; [intros q0 Hq0; rewrite Hwg_eq; reflexivity | exact A1].
        * intros wr we Hw; destruct (A2 wr we Hw) as [Ewr0 Hle]; split; [exact Ewr0 | pose proof (Hvc_mono wr wr); lia].
        * intros Hj; destruct (A4 Hj) as [(we & Ew & Hle) Hp]; split; [exists we; split; [exact Ew | pose proof (Hvc_mono (tr_role k0 c0) (tr_role k0 c0)); lia] | exact Hp].
        * intros Hj; destruct (A5 Hj) as [Hp Hw]; split; [exact Hp | intros we Ew; destruct (Hw we Ew) as [Hp2 Hle]; split; [exact Hp2 | intros c' Hc'; pose proof (Hle c' Hc'); pose proof (Hvc_mono (tr_role k0 c') (tr_role k0 c0)); lia]].
        * intros rr re Hin; destruct (A6 rr re Hin) as (c' & Hc' & Err & Hle & Hdisj); exists c'; split_and; [exact Hc' | exact Err | pose proof (Hvc_mono rr rr); lia|].
          assert (Hq_same : cons_wgmma_queued (cpc' k0 c') = cons_wgmma_queued (cpc k0 c') /\ op_just_retired (cpc' k0 c') s = op_just_retired (cpc k0 c') s)
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn [andb]; [split; [exact S3 | apply S5] | split; reflexivity | split; reflexivity | split; reflexivity]).
          rewrite (proj1 Hq_same), (proj2 Hq_same); destruct Hdisj as [H1 | [H2 | H3]]; [left; exact H1 | right; left; exact H2 | right; right; intros c2 Hc2; pose proof (H3 c2 Hc2); pose proof (Hvc_mono (tr_role k0 c2) rr); lia].
      + (* Vote slots *)
        intros k0 c0 p_par isB Hk0 Hc0 Hpp ls sl; unfold sl; clear sl.
        assert (Hnes : tr_slot tp k0 ls <> s0).
        { intro Heq; unfold s0 in Heq; apply tr_slot_inj in Heq; [|unfold ls; apply tr_vote_slot_lt_S; assumption | apply tr_raw_slot_lt_S with r; assumption].
          destruct Heq as [_ Ex]; pose proof (tr_vote_slot_bounds c0 p_par isB Hc0 Hpp) as Hb; cbv zeta in Hb; pose proof (tr_raw_slot_bounds r x Hr Hx) as Hb2; clear - Ex Hb Hb2; unfold ls in Ex; destruct isB; lia. }
        rewrite (Hsl_ne _ Hnes); pose proof (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp) as Q10'; cbv zeta in Q10'; fold ls in Q10'.
        assert (Hvg : vote_gen (cpc' k0 c0) p_par isB = vote_gen (cpc k0 c0) p_par isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [apply S9 | reflexivity | reflexivity | reflexivity]).
        rewrite Hvg; destruct (vote_gen (cpc k0 c0) p_par isB) as [|t']; [exact Q10'|].
        destruct Q10' as (stmp & rds & Esl & Hstmp & Hpre & Hrds); exists stmp, rds; split_and; [exact Esl | exact Hstmp | |].
        * intros Hpb; apply Hpre; unfold cpc' in Hpb; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb] in Hpb; [rewrite S10 in Hpb | | |]; exact Hpb.
        * intros rr rsmp Hin; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite S1 | | |]; exact (Hrds rr rsmp Hin).
      + (* Producer queues *)
        intros k0 Hk0; cbv zeta; rewrite Hro_other by (clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia); exact (Q11 k0 Hk0).
      + (* Consumer queues & bulk *)
        intros k0 c0 Hk0 Hc0; cbv zeta.
        assert (Hneb : tr_bulk_slot tp k0 c0 <> s0).
        { intro Heq; unfold tr_bulk_slot, s0 in Heq; apply tr_slot_inj in Heq; [|pose proof (tr_bulk_slot_bounds c0 Hc0) as Hb; clear - Hb; lia | apply tr_raw_slot_lt_S with r; assumption].
          destruct Heq as [_ Ex]; pose proof (tr_bulk_slot_bounds c0 Hc0) as Hb; pose proof (tr_raw_slot_bounds r x Hr Hx) as Hb2; clear - Ex Hb Hb2; lia. }
        rewrite (Hsl_ne _ Hneb); destruct (Q12 k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        destruct (Nat.eq_dec (tr_role k0 c0) rid) as [Eeq | Hne0].
        * assert (Ekc : k0 = k /\ c0 = c) by (clear - Hc Hc0 Eeq; unfold rid, tr_role, tr_n_roles_cta in *; lia); destruct Ekc as [-> ->].
          assert (Epc' : cpc' k c = pc') by (unfold cpc'; rewrite (Nat.eqb_refl k), (Nat.eqb_refl c); reflexivity).
          unfold rid in Hro_rid; rewrite Epc', S3, S4, S11, Hro_rid; unfold set_role_vc;
            cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_bulk_queue rs_bulk_pending rs_vc].
          split_and; try assumption.
          -- intros t0 ck0 sub0 Hpc0; unfold pc' in Hpc0; injection Hpc0 as <- <- <-; destruct sub'; try contradiction;
               pose proof (C3 t ck sub Epc) as C3'; destruct sub; try contradiction;
               intros mbf0 cvc0 Embf0 Hcvc0 q0; pose proof (C3' mbf0 cvc0 Embf0 Hcvc0 q0); unfold vc', rs, rid; pose proof (vc_inc_ge (tr_role k c) (rs_vc (es_roles st (tr_role k c))) q0); lia.
          -- intros t0 ck0 rem0 Hpc0; unfold pc' in Hpc0; destruct sub'; try contradiction; discriminate.
          -- intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (proj1 (proj2 (S2 r0 Hr0))) in Hfen.
             destruct (Nat.eq_dec r0 r) as [-> | Hner];
               [rewrite Embf in Embf0; injection Embf0 as <-; clear - Hfen Hfen_q Hphf Hpf_sq; lia
               |rewrite Hsl_ne; [eapply raw_slot_vc_dom_mono; [intros q0; unfold vc', rs, rid; apply vc_inc_ge | exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0)] | intro Heq; unfold s0 in Heq; apply tr_slot_inj in Heq; [|apply tr_raw_slot_lt_S with r0; assumption | apply tr_raw_slot_lt_S with r; assumption]; destruct Heq as [_ Ex]; exact (Hner (tr_raw_stage_slots_disj r0 r x0 Hr0 Hr Hx0 ltac:(rewrite Ex; exact Hx)))]].
          -- intros wr we Hw; destruct (C6 wr we Hw) as [-> Hle]; split; [reflexivity | unfold vc', rs, rid; pose proof (vc_inc_ge (tr_role k c) (rs_vc (es_roles st (tr_role k c))) (tr_role k c)); lia].
          -- intros rr re Hin; destruct (C7 rr re Hin) as [-> Hle]; split; [reflexivity | unfold vc', rs, rid; pose proof (vc_inc_ge (tr_role k c) (rs_vc (es_roles st (tr_role k c))) (tr_role k c)); lia].
          -- rewrite Epc in C8 |- *; exact C8.
        * assert (Epc' : cpc' k0 c0 = cpc k0 c0) by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; try reflexivity; exfalso; apply Hne0; unfold rid; congruence).
          rewrite Epc', Hro_other by exact Hne0; split_and; try assumption.
          intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; apply Hdom_st1; [exact Hne0 | exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0)].
  Qed.

  (* =================================================================== *)
  (* Section 10c: Phase 1 Consumer Op-Write, Fence, Arrive, WGMMA        *)
  (* =================================================================== *)

  Lemma bar1_epoch_op_ready : forall k c' pc0 t ck (isB : bool),
    cpc_wf k c' pc0 ->
    t < T -> ck < C ->
    bar1_epoch pc0 = bar1_epoch (TCPChunk t ck (TCCWgIss [])) ->
    let s := (t * C + ck) mod OP in
    op_just_written pc0 isB s = false /\ s < c_g_written pc0 isB.
  Proof.
    intros k c' pc0 t ck isB Hwf0 Ht Hck Hb1 s.
    pose proof (trp_HC tp P Hpok) as HC.
    assert (HOP_pos : 0 < OP) by (unfold OP; rewrite (tr_HOP tp Hwf); case (tr_split tp); lia).
    assert (Hs_le : s <= t * C + ck) by (unfold s; apply Nat.Div0.mod_le).
    case_eq (tr_split tp); intros Hsp.
    - assert (HOP : OP = 3) by (unfold OP; rewrite (tr_HOP tp Hwf), Hsp; reflexivity).
      assert (HB : B_per_tile = C + 1) by (unfold B_per_tile; rewrite Hsp; reflexivity).
      cbn [bar1_epoch] in Hb1; rewrite Hsp, HB in Hb1.
      destruct pc0 as [rem | | | rem | t0 rem | t0 ck0 sub0 | t0 | t0 sub0 | t0 msb rest | | rem | | ];
        cbn [bar1_epoch op_just_written c_g_written] in *;
        rewrite ?Hsp, ?HB in *;
        try (exfalso; assert (H0 : 0 * (C + 1) + 0 = t * (C + 1) + S ck) by lia;
             destruct (div_mod_tile_eq (C + 1) 0 0 t (S ck) ltac:(lia) ltac:(lia) H0); lia);
        try (exfalso; destruct (div_mod_tile_eq (C + 1) t0 0 t (S ck) ltac:(lia) ltac:(lia) ltac:(lia)); lia);
        try (exfalso; destruct (div_mod_tile_eq (C + 1) (S t0) 0 t (S ck) ltac:(lia) ltac:(lia) ltac:(lia)); lia);
        try (exfalso; destruct (div_mod_tile_eq (C + 1) T 0 t (S ck) ltac:(lia) ltac:(lia) ltac:(lia)); lia).
      + cbn [cpc_wf] in Hwf0; destruct Hwf0 as (Ht0 & Hck0 & _).
        destruct sub0;
          match goal with
          | Hb1 : t0 * (C + 1) + S ck0 = t * (C + 1) + S ck |- _ =>
              destruct (div_mod_tile_eq (C + 1) t0 (S ck0) t (S ck) ltac:(lia) ltac:(lia) Hb1) as [-> Eck];
              split; [rewrite Bool.andb_false_r; reflexivity | lia]
          | Hb1 : t0 * (C + 1) + ck0 = t * (C + 1) + S ck |- _ =>
              destruct (div_mod_tile_eq (C + 1) t0 ck0 t (S ck) ltac:(lia) ltac:(lia) Hb1) as [-> ->];
              assert (Hne : (t * C + S ck) mod OP <> s)
                by (intro He; apply (mod_diff_neq OP (t * C + S ck) 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
                    replace (t * C + S ck - 1) with (t * C + ck) by lia; symmetry; exact He);
              split; [rewrite (proj2 (Nat.eqb_neq _ _) Hne); reflexivity | destruct isB; lia]
          end.
      + destruct (div_mod_tile_eq (C + 1) t0 C t (S ck) ltac:(lia) ltac:(lia) Hb1) as [-> Eck].
        split; [reflexivity | nia].
      + destruct sub0;
          try (exfalso; destruct (div_mod_tile_eq (C + 1) (S t0) 0 t (S ck) ltac:(lia) ltac:(lia) ltac:(lia)); lia);
          (destruct (div_mod_tile_eq (C + 1) t0 C t (S ck) ltac:(lia) ltac:(lia) Hb1) as [-> Eck]; split; [reflexivity | nia]).
    - assert (HOP : OP = 2) by (unfold OP; rewrite (tr_HOP tp Hwf), Hsp; reflexivity).
      assert (HB : B_per_tile = 2 * C + 1) by (unfold B_per_tile; rewrite Hsp; reflexivity).
      cbn [bar1_epoch] in Hb1; rewrite Hsp, HB in Hb1.
      destruct pc0 as [rem | | | rem | t0 rem | t0 ck0 sub0 | t0 | t0 sub0 | t0 msb rest | | rem | | ];
        cbn [bar1_epoch op_just_written c_g_written] in *;
        rewrite ?Hsp, ?HB in *;
        try (exfalso; assert (H0 : 0 * (2 * C + 1) + 0 = t * (2 * C + 1) + (2 * ck + 2)) by lia;
             destruct (div_mod_tile_eq (2 * C + 1) 0 0 t (2 * ck + 2) ltac:(lia) ltac:(lia) H0); lia);
        try (exfalso; destruct (div_mod_tile_eq (2 * C + 1) t0 0 t (2 * ck + 2) ltac:(lia) ltac:(lia) ltac:(lia)); lia);
        try (exfalso; destruct (div_mod_tile_eq (2 * C + 1) (S t0) 0 t (2 * ck + 2) ltac:(lia) ltac:(lia) ltac:(lia)); lia);
        try (exfalso; destruct (div_mod_tile_eq (2 * C + 1) T 0 t (2 * ck + 2) ltac:(lia) ltac:(lia) ltac:(lia)); lia).
      + cbn [cpc_wf] in Hwf0; destruct Hwf0 as (Ht0 & Hck0 & _).
        destruct sub0;
          try (exfalso; destruct (div_mod_tile_eq (2 * C + 1) t0 (2 * ck0 + 1) t (2 * ck + 2) ltac:(lia) ltac:(lia) Hb1); lia);
          match goal with
          | Hb1 : t0 * (2 * C + 1) + (2 * ck0 + 2) = t * (2 * C + 1) + (2 * ck + 2) |- _ =>
              destruct (div_mod_tile_eq (2 * C + 1) t0 (2 * ck0 + 2) t (2 * ck + 2) ltac:(lia) ltac:(lia) Hb1) as [-> Eck];
              split; [rewrite Bool.andb_false_r; reflexivity | lia]
          | Hb1 : t0 * (2 * C + 1) + 2 * ck0 = t * (2 * C + 1) + (2 * ck + 2) |- _ =>
              destruct (div_mod_tile_eq (2 * C + 1) t0 (2 * ck0) t (2 * ck + 2) ltac:(lia) ltac:(lia) Hb1) as [-> Eck];
              split; [rewrite Bool.andb_false_r; reflexivity | lia]
          end.
      + destruct (div_mod_tile_eq (2 * C + 1) t0 (2 * C) t (2 * ck + 2) ltac:(lia) ltac:(lia) Hb1) as [-> Eck].
        split; [reflexivity | nia].
      + destruct sub0;
          try (exfalso; destruct (div_mod_tile_eq (2 * C + 1) (S t0) 0 t (2 * ck + 2) ltac:(lia) ltac:(lia) ltac:(lia)); lia);
          (destruct (div_mod_tile_eq (2 * C + 1) t0 (2 * C) t (2 * ck + 2) ltac:(lia) ltac:(lia) Hb1) as [-> Eck]; split; [reflexivity | nia]).
  Qed.

  Lemma fold_left_tma_complete_noop_slot : forall er0 m ph e l st s0,
    (forall p0, sl_owner (es_slots st s0) <> OwnerTma m p0) ->
    es_slots (fold_left (fun acc s =>
      let sl := es_slots acc s in
      match sl_owner sl with
      | OwnerTma m' p' =>
          if (m' =? m) && (p' =? ph) then
            upd_slot acc s (mk_slot_record (Some (er0, e)) [] VisBoth OwnerNone)
          else acc
      | _ => acc
      end) l st) s0 = es_slots st s0.
  Proof.
    intros er0 m ph e l; induction l as [|y l IH]; intros st s0 Hno; [reflexivity|].
    cbn [fold_left].
    destruct (sl_owner (es_slots st y)) as [| | m' p' | | | ] eqn:Eown; try (apply IH; exact Hno).
    destruct ((m' =? m) && (p' =? ph)) eqn:Eb; [|apply IH; exact Hno].
    apply andb_prop in Eb as [Em _]; apply Nat.eqb_eq in Em; subst m'.
    assert (Hne : s0 <> y) by (intro Heq; subst y; exact (Hno p' Eown)).
    rewrite IH; cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq s0 y) Hne); [reflexivity | exact Hno].
  Qed.

  Lemma tr_fold_wgmma_add : forall ss c st0 st1,
    c < NC * tr_n_roles_cta ->
    (forall s, In s ss -> owner_eq_wgmma wrp st0 s (sl_owner (es_slots st0 s))) ->
    (forall q, q <> c -> wgq_of (es_roles st1 q) = wgq_of (es_roles st0 q)) ->
    (forall s, occ (wgq_of (es_roles st1 c)) s = occ ss s + occ (wgq_of (es_roles st0 c)) s) ->
    es_slots st1 = es_slots st0 ->
    let st2 := fold_left (fun acc s => let sl := es_slots acc s in
                 upd_slot acc s (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl)))) ss st1 in
    (forall s, owner_eq_wgmma wrp st0 s (sl_owner (es_slots st0 s)) -> owner_eq_wgmma wrp st2 s (sl_owner (es_slots st2 s))) /\
    (forall s, sl_writer (es_slots st2 s) = sl_writer (es_slots st0 s) /\
               sl_readers (es_slots st2 s) = sl_readers (es_slots st0 s) /\
               sl_proxy (es_slots st2 s) = sl_proxy (es_slots st0 s)).
  Proof.
    intros ss c; induction ss as [|x ss IH]; intros st0 st1 Hc Hin Hoth Hocc Esl.
    - cbn; split.
      + intros s Hs; rewrite Esl; eapply owner_eq_wgmma_ext; [|exact Hs].
        intros q Hq; destruct (Nat.eq_dec q c) as [->|Hne]; [specialize (Hocc s); cbn in Hocc; lia | rewrite Hoth by exact Hne; reflexivity].
      + intros s; rewrite Esl; repeat split.
    - set (slx := es_slots st1 x).
      set (st1' := upd_slot st1 x (mk_slot_record (sl_writer slx) (sl_readers slx) (sl_proxy slx) (add_wgmma_owner c (sl_owner slx)))).
      set (rs0 := es_roles st0 c).
      set (rs_mid := mk_role_state (rs_vc rs0) (rs_cp_queue rs0) (rs_cp_pending rs0)
                       (rs_wgmma_queue rs0) (x :: rs_wgmma_pending_smem rs0)
                       (rs_wgmma_pending_regs rs0) (rs_wgmma_touched_regs rs0)
                       (rs_bulk_queue rs0) (rs_bulk_pending rs0)).
      set (st0' := upd_slot (upd_role st0 c rs_mid) x (mk_slot_record (sl_writer slx) (sl_readers slx) (sl_proxy slx) (add_wgmma_owner c (sl_owner slx)))).
      assert (Hocc_mid : forall s, occ (wgq_of (es_roles st0' c)) s = (if Nat.eq_dec x s then 1 else 0) + occ (wgq_of (es_roles st0 c)) s).
      { intros s; unfold st0', rs_mid; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; unfold wgq_of; cbn [rs_wgmma_queue rs_wgmma_pending_smem].
        unfold occ; rewrite !count_occ_app; cbn [count_occ]; unfold rs0; destruct (Nat.eq_dec x s); lia. }
      assert (Hoth_mid : forall q, q <> c -> wgq_of (es_roles st0' q) = wgq_of (es_roles st0 q)).
      { intros q Hne; unfold st0'; cbn [es_roles upd_slot upd_role]; rewrite (proj2 (Nat.eqb_neq q c) Hne); reflexivity. }
      assert (Hown_step : forall s, owner_eq_wgmma wrp st0 s (sl_owner (es_slots st0 s)) -> owner_eq_wgmma wrp st0' s (sl_owner (es_slots st0' s))).
      { intros s Hs; unfold st0'; cbn [es_slots upd_slot upd_role].
        destruct (Nat.eqb_spec s x) as [->|Hne].
        - cbn [sl_owner]; unfold slx; rewrite Esl; fold st0'.
          apply (owner_eq_wgmma_add wrp st0 st0' c x Hc Hoth_mid);
            [pose proof (Hocc_mid x); destruct (Nat.eq_dec x x); [lia | contradiction] | exact Hs].
        - fold st0'; eapply owner_eq_wgmma_ext; [|exact Hs].
          intros q Hq; destruct (Nat.eq_dec q c) as [->|Hneq];
            [pose proof (Hocc_mid s); destruct (Nat.eq_dec x s); [subst; contradiction | lia]
            |rewrite Hoth_mid by exact Hneq; reflexivity]. }
      assert (Esl' : es_slots st1' = es_slots st0').
      { unfold st1', st0'; cbn [es_slots upd_slot upd_role]; rewrite Esl; reflexivity. }
      destruct (IH st0' st1' Hc
                  (fun s Hs => Hown_step s (Hin s (or_intror Hs)))
                  (fun q Hne => eq_trans (Hoth q Hne) (eq_sym (Hoth_mid q Hne)))
                  (fun s => ltac:(unfold st1'; cbn [es_roles upd_slot]; pose proof (Hocc s); pose proof (Hocc_mid s); unfold occ in *; cbn [count_occ] in H; destruct (Nat.eq_dec x s); lia))
                  Esl') as [Hown2 Hsl2].
      split.
      + intros s Hs; exact (Hown2 s (Hown_step s Hs)).
      + intros s; destruct (Hsl2 s) as (A1 & A2 & A3); split_and;
          [etransitivity; [exact A1|] | etransitivity; [exact A2|] | etransitivity; [exact A3|]];
          unfold st0'; cbn [es_slots upd_slot upd_role]; destruct (Nat.eqb_spec s x) as [->|]; unfold slx; rewrite ?Esl; reflexivity.
  Qed.

  (** Helper: [ActGenericWrite] on operand slot [opA_c s] or [opB_c s]. *)
  Lemma tr_inv_p1_cons_op_write : forall st p ppc cpc k c t ck (isB_w : bool) rest,
    tr_inv_body st p ppc cpc 1 ->
    k < NC -> c < 2 -> t < T -> ck < C ->
    cpc k c = TCPChunk t ck (if isB_w then TCCWrOpB else TCCWrOpA) ->
    let g := t * C + ck in
    let s := g mod OP in
    let ls_w := if isB_w then tr_opB_loc tp c s else tr_opA_loc tp c s in
    let pc' := TCPChunk t ck (if isB_w then TCCRdPost (trp_cons_rd_post P k c t ck) else TCCRdMid (trp_cons_rd_mid P k c t ck)) in
    cons_pc_acts k c pc' = rest ->
    epoch_step_outcome st (ActGenericWrite (tr_role k c) (tr_slot tp k ls_w)) <> StepErr /\
    (forall st', epoch_step st (ActGenericWrite (tr_role k c) (tr_slot tp k ls_w)) = Some st' ->
      tr_inv st' (set_prog p (tr_role k c) rest)).
  Proof.
    intros st p ppc cpc k c t ck isB_w rest Hinv Hk Hc Ht Hck Epc g s ls_w pc' Hacts'.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    assert (HOP_pos : 0 < OP) by (unfold OP; rewrite (tr_HOP tp Hwf); case (tr_split tp); lia).
    assert (Hs : s < OP) by (unfold s; apply Nat.mod_upper_bound; lia).
    set (rid := tr_role k c).
    assert (Hrid_lt : rid < NC * tr_n_roles_cta) by (clear - Hk Hc; unfold rid, tr_role, tr_n_roles_cta; lia).
    set (s0 := tr_slot tp k ls_w).
    assert (Hs0_lt : s0 < NC * S_).
    { unfold s0, tr_slot, ls_w; pose proof (tr_op_slot_lt_S c s isB_w Hc Hs) as Hlt; unfold S_, NC, tr_n_ctas in *; case_eq (tr_clustered tp); intros Hcl; rewrite Hcl in Hk; destruct isB_w, k as [|[|?]]; lia. }
    assert (Hwf_a : act_wf st (ActGenericWrite rid s0) = true).
    { apply tr_act_wf_simple with tp; [exact (ti_n_roles _ _ _ _ _ Hinv) | exact (ti_n_slots _ _ _ _ _ Hinv) | exact (ti_threads _ _ _ _ _ Hinv) | split; assumption]. }
    (* Disjointness of stage s from both consumers in CTA k *)
    assert (Hdisj : forall c0, c0 < 2 ->
      ~ In s (cons_wgmma_queued (cpc k c0)) /\
      cons_wgmma_pending (cpc k c0) <> Some s /\
      op_just_retired (cpc k c0) s = false).
    { intros c0 Hc0.
      assert (Hb1 : bar1_epoch (cpc k c0) = bar1_epoch (TCPChunk t ck TCCWrOpA)).
      { assert (Heq : bar1_epoch (cpc k c0) = bar1_epoch (cpc k c)).
        { destruct c as [|[|?]]; destruct c0 as [|[|?]]; try lia; try reflexivity; [symmetry; apply Q3; exact Hk | apply Q3; exact Hk]. }
        rewrite Heq, Epc; destruct isB_w; reflexivity. }
      exact (bar1_epoch_op_disjoint k c0 (cpc k c0) t ck (ti_cpc_wf _ _ _ _ _ Hinv k c0 Hk Hc0) Ht Hck Hb1). }
    (* No role has s0 in wgq_of => sl_owner s0 = OwnerNone *)
    assert (Hwg_zero : forall q0, q0 < NC * tr_n_roles_cta -> occ (wgq_of (es_roles st q0)) s0 = 0).
    { intros q0 Hq0.
      destruct (Nat.eq_dec (occ (wgq_of (es_roles st q0)) s0) 0) as [Hz | Hnz]; [exact Hz | exfalso].
      assert (Hin : In s0 (wgq_of (es_roles st q0))) by (apply (proj2 (count_occ_In Nat.eq_dec _ _)); unfold occ in Hnz; lia).
      set (k0 := q0 / 3); set (r0 := q0 mod 3).
      assert (Hk0 : k0 < NC) by (unfold k0; apply Nat.Div0.div_lt_upper_bound; unfold tr_n_roles_cta in Hq0; lia).
      assert (Hr0 : r0 < 3) by (unfold r0; apply Nat.mod_upper_bound; lia).
      assert (Eq0 : q0 = k0 * 3 + r0) by (pose proof (Nat.div_mod q0 3 ltac:(lia)); unfold k0, r0; lia).
      destruct r0 as [|[|[|?]]]; try lia.
      - assert (Hq0' : q0 = tr_role k0 0) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hq0' in Hin.
        destruct (Q12 k0 0 Hk0 ltac:(lia)) as (C1 & C2 & _); unfold wgq_of in Hin; apply in_app_or in Hin as [H1 | H2].
        + destruct (tr_forall2_in_concat_smem k0 0 _ _ s0 C1 H1) as (stg & x1 & Hstg & Heq & Hx1).
          assert (Hstg_lt : stg < OP) by (eapply tr_queued_lt_OP; [exact (ti_cpc_wf _ _ _ _ _ Hinv k0 0 Hk0 ltac:(lia)) | exact Hstg]).
          unfold s0 in Heq; apply tr_slot_inj in Heq; [|unfold ls_w; apply tr_op_slot_lt_S; assumption | pose proof (tr_op_wgmma_slots_bounds 0 stg x1 ltac:(lia) Hstg_lt Hx1); unfold S_, tr_S, SR, OP in *; lia].
          destruct Heq as [-> Ex]; destruct (tr_op_wgmma_slots_mem 0 stg x1 ltac:(lia) Hstg_lt Hx1) as (c1 & isB1 & Hc1 & Ex1); rewrite Ex1 in Ex.
          destruct (tr_op_slot_inj c s isB_w c1 stg isB1 Hc Hs Hc1 Hstg_lt Ex) as (_ & -> & _).
          exact (proj1 (Hdisj 0 ltac:(lia)) Hstg).
        + destruct (cons_wgmma_pending (cpc k0 0)) as [stg|] eqn:Epg; [|rewrite (proj1 C2) in H2; destruct H2].
          destruct C2 as [Hs_fa _]; rewrite Forall_forall in Hs_fa; destruct (Hs_fa s0 H2) as (x1 & Heq & Hx1).
          assert (Hstg_lt : stg < OP).
          { destruct (cpc k0 0) as [| | | | | ? ? sb | | | | | | |]; cbn in Epg; try discriminate; destruct sb; try discriminate; injection Epg as <-; apply Nat.mod_upper_bound; lia. }
          unfold s0 in Heq; apply tr_slot_inj in Heq; [|unfold ls_w; apply tr_op_slot_lt_S; assumption | pose proof (tr_op_wgmma_slots_bounds 0 stg x1 ltac:(lia) Hstg_lt Hx1); unfold S_, tr_S, SR, OP in *; lia].
          destruct Heq as [-> Ex]; destruct (tr_op_wgmma_slots_mem 0 stg x1 ltac:(lia) Hstg_lt Hx1) as (c1 & isB1 & Hc1 & Ex1); rewrite Ex1 in Ex.
          destruct (tr_op_slot_inj c s isB_w c1 stg isB1 Hc Hs Hc1 Hstg_lt Ex) as (_ & -> & _).
          exact (proj1 (proj2 (Hdisj 0 ltac:(lia))) Epg).
      - assert (Hq0' : q0 = tr_role k0 1) by (unfold tr_role, tr_n_roles_cta; lia); rewrite Hq0' in Hin.
        destruct (Q12 k0 1 Hk0 ltac:(lia)) as (C1 & C2 & _); unfold wgq_of in Hin; apply in_app_or in Hin as [H1 | H2].
        + destruct (tr_forall2_in_concat_smem k0 1 _ _ s0 C1 H1) as (stg & x1 & Hstg & Heq & Hx1).
          assert (Hstg_lt : stg < OP) by (eapply tr_queued_lt_OP; [exact (ti_cpc_wf _ _ _ _ _ Hinv k0 1 Hk0 ltac:(lia)) | exact Hstg]).
          unfold s0 in Heq; apply tr_slot_inj in Heq; [|unfold ls_w; apply tr_op_slot_lt_S; assumption | pose proof (tr_op_wgmma_slots_bounds 1 stg x1 ltac:(lia) Hstg_lt Hx1); unfold S_, tr_S, SR, OP in *; lia].
          destruct Heq as [-> Ex]; destruct (tr_op_wgmma_slots_mem 1 stg x1 ltac:(lia) Hstg_lt Hx1) as (c1 & isB1 & Hc1 & Ex1); rewrite Ex1 in Ex.
          destruct (tr_op_slot_inj c s isB_w c1 stg isB1 Hc Hs Hc1 Hstg_lt Ex) as (_ & -> & _).
          exact (proj1 (Hdisj 1 ltac:(lia)) Hstg).
        + destruct (cons_wgmma_pending (cpc k0 1)) as [stg|] eqn:Epg; [|rewrite (proj1 C2) in H2; destruct H2].
          destruct C2 as [Hs_fa _]; rewrite Forall_forall in Hs_fa; destruct (Hs_fa s0 H2) as (x1 & Heq & Hx1).
          assert (Hstg_lt : stg < OP).
          { destruct (cpc k0 1) as [| | | | | ? ? sb | | | | | | |]; cbn in Epg; try discriminate; destruct sb; try discriminate; injection Epg as <-; apply Nat.mod_upper_bound; lia. }
          unfold s0 in Heq; apply tr_slot_inj in Heq; [|unfold ls_w; apply tr_op_slot_lt_S; assumption | pose proof (tr_op_wgmma_slots_bounds 1 stg x1 ltac:(lia) Hstg_lt Hx1); unfold S_, tr_S, SR, OP in *; lia].
          destruct Heq as [-> Ex]; destruct (tr_op_wgmma_slots_mem 1 stg x1 ltac:(lia) Hstg_lt Hx1) as (c1 & isB1 & Hc1 & Ex1); rewrite Ex1 in Ex.
          destruct (tr_op_slot_inj c s isB_w c1 stg isB1 Hc Hs Hc1 Hstg_lt Ex) as (_ & -> & _).
          exact (proj1 (proj2 (Hdisj 1 ltac:(lia))) Epg).
      - assert (Hq0' : q0 = tr_prod k0) by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); rewrite Hq0' in Hin.
        destruct (Q11 k0 Hk0) as (P1 & P2 & _); unfold wgq_of in Hin; rewrite P1, P2 in Hin; destruct Hin. }
    (* Discharge slot_writable_by *)
    destruct (Q9 k c s isB_w Hk Hc Hs) as (A1 & A2 & A3 & A4 & A5 & A6); fold ls_w s0 in A1, A2, A3, A4, A5, A6.
    assert (Hown_none : sl_owner (es_slots st s0) = OwnerNone)
      by (apply (owner_wgmma_none_of_zero wrp st s0 (sl_owner (es_slots st s0)) A1); exact Hwg_zero).
    set (rs := es_roles st rid).
    assert (Hwr_ok : slot_writable_by (rs_vc rs) (es_slots st s0) = true).
    { unfold slot_writable_by; rewrite Hown_none; cbn [slot_owner_is_none andb]; apply andb_true_iff; split.
      - unfold slot_writer_happens_before; destruct (sl_writer (es_slots st s0)) as [[wr we]|] eqn:Ew; [|reflexivity].
        destruct (A2 wr we eq_refl) as [-> Hle]; unfold vc_happens_after; apply Nat.leb_le; exact Hle.
      - unfold slot_readers_happen_before; apply forallb_forall; intros [rr re] Hin.
        destruct (A6 rr re Hin) as (c' & Hc' & -> & _ & Hcase).
        destruct (Hdisj c' Hc') as (Hnq & _ & Hnjr).
        destruct Hcase as [H1 | [H2 | H3]]; [contradiction | rewrite H2 in Hnjr; discriminate|].
        unfold vc_happens_after; apply Nat.leb_le; exact (H3 c Hc). }
    (* Compute epoch_step *)
    set (vc' := vc_inc rid (rs_vc rs)).
    set (sl1 := mk_slot_record (Some (rid, vc' rid)) [] VisGeneric OwnerNone).
    set (st1 := upd_slot (upd_role st rid (set_role_vc rs vc')) s0 sl1).
    assert (Hs1 : epoch_step st (ActGenericWrite rid s0) = Some st1).
    { rewrite epoch_step_unfold_wf by exact Hwf_a; cbn [epoch_step_core]; fold rs s0; rewrite Hwr_ok; reflexivity. }
    destruct (epoch_step_outcome_of_some _ _ _ Hs1) as [Hne Huniq].
    split; [exact Hne | intros st' Hs'; rewrite (Huniq st' Hs')].
    clear Hwf_a Hwr_ok Hs1 Hne Huniq Hs' A1 A2 A3 A4 A5 A6 Hdisj.
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    assert (Hvc_mono : forall q0 x0, rs_vc (es_roles st q0) x0 <= rs_vc (es_roles st1 q0) x0).
    { intros q0 x0; unfold st1, set_role_vc; cbn [es_roles upd_slot upd_role]; destruct (Nat.eqb_spec q0 rid) as [->|]; [cbn [rs_vc]; unfold vc'; apply vc_inc_ge | lia]. }
    assert (Hro_other : forall q0, q0 <> rid -> es_roles st1 q0 = es_roles st q0).
    { intros q0 Hne0; unfold st1; cbn [es_roles upd_slot upd_role]; rewrite (proj2 (Nat.eqb_neq q0 rid) Hne0); reflexivity. }
    assert (Hwg_eq : forall q0, wgq_of (es_roles st1 q0) = wgq_of (es_roles st q0)).
    { intros q0; unfold st1, set_role_vc; cbn [es_roles upd_slot upd_role]; destruct (Nat.eqb_spec q0 rid) as [->|]; reflexivity. }
    assert (Hsl_ne : forall s', s' <> s0 -> es_slots st1 s' = es_slots st s').
    { intros s' Hnes; unfold st1; cbn [es_slots upd_slot upd_role]; rewrite (proj2 (Nat.eqb_neq s' s0) Hnes); reflexivity. }
    assert (Hmeta1 : es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
                     es_role_threads st1 = es_role_threads st /\ es_mbars st1 = es_mbars st /\
                     es_bars st1 = es_bars st /\ es_syncs st1 = es_syncs st /\
                     es_unfenced st1 = es_unfenced st /\
                     es_slots st1 s0 = sl1 /\ es_roles st1 rid = set_role_vc rs vc').
    { unfold st1; repeat split; cbn [es_slots es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; reflexivity. }
    destruct Hmeta1 as (Mn & Ms & Mth & Mmb & Mba & Msyn & Munf & Esl1 & Hro_rid).
    assert (Hpc_same :
      bar1_epoch pc' = bar1_epoch (cpc k c) /\
      (forall r0, c_entered pc' r0 = c_entered (cpc k c) r0 /\ c_fenced pc' r0 = c_fenced (cpc k c) r0 /\
        c_arrL pc' r0 = c_arrL (cpc k c) r0 /\ c_arrR pc' r0 = c_arrR (cpc k c) r0 /\
        cons_reading_raw pc' r0 = cons_reading_raw (cpc k c) r0) /\
      cons_wgmma_queued pc' = cons_wgmma_queued (cpc k c) /\ cons_wgmma_pending pc' = cons_wgmma_pending (cpc k c) /\
      (forall s', op_just_retired pc' s' = op_just_retired (cpc k c) s') /\
      (forall s', op_fenced_since_write pc' s' = op_fenced_since_write (cpc k c) s') /\
      (forall p_par isB, vote_gen pc' p_par isB = vote_gen (cpc k c) p_par isB) /\
      (forall t' isB, vote_pre_bar1 pc' t' isB = vote_pre_bar1 (cpc k c) t' isB) /\
      cons_bulk_stage pc' = cons_bulk_stage (cpc k c)).
    { rewrite Epc; unfold pc'; destruct isB_w; repeat split. }
    destruct Hpc_same as (S1 & S2 & S3 & S4 & S5 & S7 & S9 & S10 & S11).
    assert (Hsl_raw : forall k0 r0 x0, k0 < NC -> r0 < SR -> In x0 (tr_raw_stage_slots tp r0) -> es_slots st1 (tr_slot tp k0 x0) = es_slots st (tr_slot tp k0 x0)).
    { intros k0 r0 x0 Hk0 Hr0 Hx0; apply Hsl_ne; intro Heq; unfold s0 in Heq; apply tr_slot_inj in Heq; [|apply tr_raw_slot_lt_S with r0; assumption | unfold ls_w; apply tr_op_slot_lt_S; assumption].
      destruct Heq as [_ Ex]; pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); pose proof (tr_op_slot_bounds c s isB_w Hc Hs) as Hb; cbv zeta in Hb; unfold ls_w in Ex; destruct isB_w; lia. }
    assert (Hsl_vote : forall k0 c0 p_par (isB : bool), k0 < NC -> c0 < 2 -> p_par < 2 ->
      let ls := if isB then tr_voteB_loc tp c0 p_par else tr_voteA_loc tp c0 p_par in
      es_slots st1 (tr_slot tp k0 ls) = es_slots st (tr_slot tp k0 ls)).
    { intros k0 c0 p_par isB Hk0 Hc0 Hpp ls; apply Hsl_ne; intro Heq; unfold s0 in Heq; apply tr_slot_inj in Heq; [|unfold ls; apply tr_vote_slot_lt_S; assumption | unfold ls_w; apply tr_op_slot_lt_S; assumption].
      destruct Heq as [_ Ex]; pose proof (tr_vote_slot_bounds c0 p_par isB Hc0 Hpp) as Hb1; cbv zeta in Hb1; pose proof (tr_op_slot_bounds c s isB_w Hc Hs) as Hb2; cbv zeta in Hb2; unfold ls, ls_w in Ex; destruct isB, isB_w; lia. }
    assert (Hsl_bulk : forall k0 c0, k0 < NC -> c0 < 2 -> es_slots st1 (tr_bulk_slot tp k0 c0) = es_slots st (tr_bulk_slot tp k0 c0)).
    { intros k0 c0 Hk0 Hc0; apply Hsl_ne; intro Heq; unfold tr_bulk_slot, s0 in Heq; apply tr_slot_inj in Heq; [|pose proof (tr_bulk_slot_bounds c0 Hc0); lia | unfold ls_w; apply tr_op_slot_lt_S; assumption].
      destruct Heq as [_ Ex]; pose proof (tr_bulk_slot_bounds c0 Hc0); pose proof (tr_op_slot_bounds c s isB_w Hc Hs) as Hb2; cbv zeta in Hb2; unfold ls_w in Ex; destruct isB_w; lia. }
    clearbody st1.
    exists ppc, cpc', 1; constructor;
      try (rewrite Mn; exact (ti_n_roles _ _ _ _ _ Hinv)); try (rewrite Ms; exact (ti_n_slots _ _ _ _ _ Hinv));
      try (rewrite Mth; exact (ti_threads _ _ _ _ _ Hinv)); try exact (ti_ppc_wf _ _ _ _ _ Hinv);
      try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq (tr_prod k0) rid) ltac:(clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [->|Hnek]; destruct (Nat.eqb_spec c0 c) as [->|Hnec]; cbn;
        [rewrite Nat.eqb_refl; symmetry; exact Hacts'
        |rewrite (proj2 (Nat.eqb_neq (tr_role k c0) rid) ltac:(clear - Hc Hc0 Hnec; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k c0 Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 rid) ltac:(clear - Hrid_lt Hr0; lia)); exact (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn;
        [split_and; [exact Ht | exact Hck | destruct isB_w; [apply (trp_Hcons_rd_post tp P Hpok) | apply (trp_Hcons_rd_mid tp P Hpok)]; assumption]
        |exact (ti_cpc_wf _ _ _ _ _ Hinv k c0 Hk0 Hc0)
        |exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c Hk0 Hc0)
        |exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros _; rewrite Mmb, Mba, Msyn, Munf; split_and; try exact Q1; try exact Q4; try exact Q13.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [destruct isB_w; (split; [reflexivity | discriminate]) | exact (Q2 k c0 Hk0 Hc0) | exact (Q2 k0 c Hk0 Hc0) | exact (Q2 k0 c0 Hk0 Hc0)].
      + intros k0 Hk0; assert (Hb1 : forall c0, bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0))
          by (intro c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [exact S1 | reflexivity | reflexivity | reflexivity]);
        rewrite !Hb1; exact (Q3 k0 Hk0).
      + intros k0 r0 Hk0 Hr0; destruct (Q5 k0 r0 Hk0 Hr0) as (mbe0 & Embe0 & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
        assert (Hraw_k0 : forall j c0, c_fenced (cpc' j c0) r0 = c_fenced (cpc j c0) r0 /\ c_arrL (cpc' j c0) r0 = c_arrL (cpc j c0) r0 /\ c_arrR (cpc' j c0) r0 = c_arrR (cpc j c0) r0)
          by (intros j c0; unfold cpc'; destruct (Nat.eqb_spec j k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [destruct (S2 r0) as (_ & ? & ? & ? & _); repeat split; assumption | repeat split | repeat split | repeat split]).
        exists mbe0; split; [exact Embe0 | cbv zeta; split_and; try assumption].
        * intros q0 Hq0; eapply mbar_visible_to_mono; [intros x1; apply Hvc_mono | exact (E6 q0 Hq0)].
        * intros c0 Hc0; rewrite (proj1 (proj2 (Hraw_k0 k0 c0))), (proj2 (proj2 (Hraw_k0 (1 - k0) c0))); exact (E7 c0 Hc0).
        * rewrite (proj1 (proj2 (Hraw_k0 k0 0))), (proj1 (proj2 (Hraw_k0 k0 1))), (proj2 (proj2 (Hraw_k0 (1 - k0) 0))), (proj2 (proj2 (Hraw_k0 (1 - k0) 1))); exact E8.
        * intros c0 Hc0 HarrL mbf0 Embf0 Hphf x0 Hx0; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0); rewrite (proj1 (proj2 (Hraw_k0 k0 c0))) in HarrL; exact (E13 c0 Hc0 HarrL mbf0 Embf0 Hphf x0 Hx0).
        * intros Hcl c0 Hc0 HarrR mbf0 Embf0 Hphf x0 Hx0; assert (Hk1 : 1 - k0 < NC) by (clear - Hk0 Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia);
            rewrite (Hsl_raw (1 - k0) r0 x0 Hk1 Hr0 Hx0); rewrite (proj2 (proj2 (Hraw_k0 (1 - k0) c0))) in HarrR; exact (E14 Hcl c0 Hc0 HarrR mbf0 Embf0 Hphf x0 Hx0).
        * intros p' cvc0 Hp' Hcvc0; destruct (E15 p' cvc0 Hp' Hcvc0) as (A1 & A2 & A3); split_and.
          -- intros Hst0 Hsp q0; rewrite Hro_other by (clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia); exact (A1 Hst0 Hsp q0).
          -- intros c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0); rewrite (proj1 (Hraw_k0 k0 c0)) in Hfen; exact (A2 c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0).
          -- intros Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; assert (Hk1 : 1 - k0 < NC) by (clear - Hk0 Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia);
               rewrite (Hsl_raw (1 - k0) r0 x0 Hk1 Hr0 Hx0); rewrite (proj1 (Hraw_k0 (1 - k0) c0)) in Hfen; exact (A3 Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0).
      + intros k0 r0 Hk0 Hr0; destruct (Q6 k0 r0 Hk0 Hr0) as (mbf0 & Embf0 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18).
        exists mbf0; split; [exact Embf0 | cbv zeta; split_and; try assumption].
        * intros q0 Hq0; eapply mbar_visible_to_mono; [intros x1; apply Hvc_mono | exact (F3 q0 Hq0)].
        * intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite (proj1 (S2 r0)) | | |]; exact (F17 _ Hc0).
      + intros q0 s' Hin; destruct (Q7 q0 s' Hin) as (k0 & c0 & r0 & x0 & Hk0 & Hc0 & Hr0 & Eq0 & Es0 & Hx0 & Hrr).
        exists k0, c0, r0, x0; split_and; try assumption.
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite (proj2 (proj2 (proj2 (proj2 (S2 r0))))) | | |]; exact Hrr.
      + intros k0 r0 x0 Hk0 Hr0 Hx0; cbv zeta; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0); destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [Hsf Hq8]; split.
        * unfold slot_store_fenced, role_env; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0), Mn; exact Hsf.
        * intros mbf0 Embf0; cbv zeta; destruct (Hq8 mbf0 Embf0) as [A1 A2]; split; [intros Hlc0; destruct (A1 Hlc0) as (B1 & B2 & B3); split_and; [exact B1 | exact B2 | intros e0 He0; pose proof (B3 e0 He0); pose proof (Hvc_mono env_r env_r); lia] | intro Hlc; destruct (A2 Hlc) as [A2a A2b]; split; [exact A2a|]].
          intros p' Ep'; destruct (A2b p' Ep') as (B1 & B2 & (e0 & B3a & B3b & B3c) & B4); split_and; [exact B1 | exact B2 | |].
          -- exists e0; split_and; [exact B3a | pose proof (Hvc_mono env_r env_r); lia | exact B3c].
          -- intros rr re Hin; destruct (B4 rr re Hin) as (c' & Hc' & Err & Hle); exists c'; split_and; [exact Hc' | exact Err | pose proof (Hvc_mono rr rr); lia].
      + (* Operand slots *)
        intros k0 c0 s1 isB Hk0 Hc0 Hs1' ls s0' sl; unfold sl, s0'; clear sl s0'.
        destruct (Nat.eq_dec (tr_slot tp k0 ls) s0) as [Eeq | Hnes].
        * assert (Eall : k0 = k /\ c0 = c /\ s1 = s /\ isB = isB_w).
          { unfold s0 in Eeq; apply tr_slot_inj in Eeq; [|unfold ls; apply tr_op_slot_lt_S; assumption | unfold ls_w; apply tr_op_slot_lt_S; assumption].
            destruct Eeq as [-> Ex]; destruct (tr_op_slot_inj c0 s1 isB c s isB_w Hc0 Hs1' Hc Hs Ex) as (Ec & Es' & Eb); repeat split; assumption. }
          rewrite Eeq, Esl1; destruct Eall as [-> [-> [-> ->]]]; unfold sl1; cbn [sl_writer sl_readers sl_proxy sl_owner].
          assert (Epc' : cpc' k c = pc') by (unfold cpc'; rewrite (Nat.eqb_refl k), (Nat.eqb_refl c); reflexivity).
          rewrite Epc'; split_and.
          -- intros q0 Hq0; rewrite Hwg_eq; exact (Hwg_zero q0 Hq0).
          -- intros wr we Hw; injection Hw as <- <-; split; [reflexivity | rewrite Hro_rid; unfold set_role_vc; cbn [rs_vc]; lia].
          -- intros _; discriminate.
          -- intros _; split; [exists (vc' rid); split; [reflexivity | fold rid; rewrite Hro_rid; unfold set_role_vc; cbn [rs_vc]; lia] | unfold pc'; destruct isB_w; reflexivity].
          -- intros Hjw; unfold pc' in Hjw; destruct isB_w; cbn [op_just_written] in Hjw; fold g s in Hjw; rewrite Nat.eqb_refl in Hjw; discriminate.
          -- intros rr re [].
        * rewrite (Hsl_ne _ Hnes); destruct (Q9 k0 c0 s1 isB Hk0 Hc0 Hs1') as (A1 & A2 & A3 & A4 & A5 & A6); fold ls in A1, A2, A3, A4, A5, A6.
          assert (Hnot_self : k0 <> k \/ c0 <> c \/ s1 <> s \/ isB <> isB_w).
          { destruct (Nat.eq_dec k0 k) as [->|]; [|left; assumption]; destruct (Nat.eq_dec c0 c) as [->|]; [|right; left; assumption];
            destruct (Nat.eq_dec s1 s) as [->|]; [|right; right; left; assumption]; destruct (Bool.bool_dec isB isB_w) as [->|]; [exfalso; exact (Hnes eq_refl) | right; right; right; assumption]. }
          assert (Hsame_op : op_just_written (cpc' k0 c0) isB s1 = op_just_written (cpc k0 c0) isB s1 /\
                             op_fenced_since_write (cpc' k0 c0) s1 = op_fenced_since_write (cpc k0 c0) s1 /\
                             (s1 < c_g_written (cpc' k0 c0) isB -> s1 < c_g_written (cpc k0 c0) isB)).
          { unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb];
              [|repeat split; auto | repeat split; auto | repeat split; auto].
            rewrite Epc; unfold pc'; cbn [op_just_written op_fenced_since_write c_g_written]; fold g s.
            destruct Hnot_self as [H1 | [H1 | [Hnes1 | Hneb]]]; try contradiction.
            - rewrite (proj2 (Nat.eqb_neq s s1) ltac:(lia)); cbn [andb]; destruct isB_w; (split_and; [reflexivity | reflexivity|]);
              destruct isB; intro Hlt; try lia;
                (destruct (Nat.eq_dec s1 g) as [->|]; [exfalso; unfold s in Hnes1; pose proof (Nat.mod_small g OP ltac:(lia)); lia | lia]).
            - destruct isB_w, isB; try contradiction; cbn [negb]; split_and; try reflexivity; lia. }
          rewrite (proj1 Hsame_op), (proj1 (proj2 Hsame_op)); split_and.
          -- eapply owner_eq_wgmma_ext; [intros q0 Hq0; rewrite Hwg_eq; reflexivity | exact A1].
          -- intros wr we Hw; destruct (A2 wr we Hw) as [Ewr0 Hle]; split; [exact Ewr0 | pose proof (Hvc_mono wr wr); lia].
          -- intro Hlt; apply A3; exact (proj2 (proj2 Hsame_op) Hlt).
          -- intros Hj; destruct (A4 Hj) as [(we & Ew & Hle) Hp]; split; [exists we; split; [exact Ew | pose proof (Hvc_mono (tr_role k0 c0) (tr_role k0 c0)); lia] | exact Hp].
          -- intros Hj; destruct (A5 Hj) as [Hp Hw]; split; [exact Hp | intros we Ew; destruct (Hw we Ew) as [Hp2 Hle]; split; [exact Hp2 | intros c' Hc'; pose proof (Hle c' Hc'); pose proof (Hvc_mono (tr_role k0 c') (tr_role k0 c0)); lia]].
          -- intros rr re Hin; destruct (A6 rr re Hin) as (c' & Hc' & Err & Hle & Hdisj); exists c'; split_and; [exact Hc' | exact Err | pose proof (Hvc_mono rr rr); lia|].
             assert (Hq_same : cons_wgmma_queued (cpc' k0 c') = cons_wgmma_queued (cpc k0 c') /\ op_just_retired (cpc' k0 c') s1 = op_just_retired (cpc k0 c') s1)
               by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn [andb]; [split; [exact S3 | apply S5] | split; reflexivity | split; reflexivity | split; reflexivity]).
             rewrite (proj1 Hq_same), (proj2 Hq_same); destruct Hdisj as [H1 | [H2 | H3]]; [left; exact H1 | right; left; exact H2 | right; right; intros c2 Hc2; pose proof (H3 c2 Hc2); pose proof (Hvc_mono (tr_role k0 c2) rr); lia].
      + (* Vote slots *)
        intros k0 c0 p_par isB Hk0 Hc0 Hpp ls sl; unfold sl; clear sl.
        pose proof (Hsl_vote k0 c0 p_par isB Hk0 Hc0 Hpp) as Eslv; cbv zeta in Eslv; fold ls in Eslv; rewrite Eslv.
        pose proof (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp) as Q10'; cbv zeta in Q10'; fold ls in Q10'.
        assert (Hvg : vote_gen (cpc' k0 c0) p_par isB = vote_gen (cpc k0 c0) p_par isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [apply S9 | reflexivity | reflexivity | reflexivity]).
        rewrite Hvg; destruct (vote_gen (cpc k0 c0) p_par isB) as [|t']; [exact Q10'|].
        destruct Q10' as (stmp & rds & Esl & Hstmp & Hpre & Hrds); exists stmp, rds; split_and; [exact Esl | exact Hstmp | |].
        * intros Hpb; apply Hpre; unfold cpc' in Hpb; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb] in Hpb; [rewrite S10 in Hpb | | |]; exact Hpb.
        * intros rr rsmp Hin; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite S1 | | |]; exact (Hrds rr rsmp Hin).
      + (* Producer queues *)
        intros k0 Hk0; cbv zeta; rewrite Hro_other by (clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia); exact (Q11 k0 Hk0).
      + (* Consumer queues & bulk *)
        intros k0 c0 Hk0 Hc0; cbv zeta; rewrite (Hsl_bulk k0 c0 Hk0 Hc0).
        destruct (Q12 k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        destruct (Nat.eq_dec (tr_role k0 c0) rid) as [Eeq | Hne0].
        * assert (Ekc : k0 = k /\ c0 = c) by (clear - Hc Hc0 Eeq; unfold rid, tr_role, tr_n_roles_cta in *; lia); destruct Ekc as [-> ->].
          assert (Epc' : cpc' k c = pc') by (unfold cpc'; rewrite (Nat.eqb_refl k), (Nat.eqb_refl c); reflexivity).
          unfold rid in Hro_rid; rewrite Epc', S3, S4, S11, Hro_rid; unfold set_role_vc;
            cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_bulk_queue rs_bulk_pending rs_vc].
          split_and; try assumption.
          -- intros t0 ck0 sub0 Hpc0; unfold pc' in Hpc0; injection Hpc0 as <- <- <-;
               pose proof (C3 t ck _ Epc) as C3'; destruct isB_w;
               intros mbf0 cvc0 Embf0 Hcvc0 q0; pose proof (C3' mbf0 cvc0 Embf0 Hcvc0 q0); unfold vc', rs, rid; pose proof (vc_inc_ge (tr_role k c) (rs_vc (es_roles st (tr_role k c))) q0); lia.
          -- intros t0 ck0 rem0 Hpc0; unfold pc' in Hpc0; destruct isB_w; discriminate.
          -- intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (Hsl_raw k r0 x0 Hk Hr0 Hx0); rewrite (proj1 (proj2 (S2 r0))) in Hfen.
             eapply raw_slot_vc_dom_mono; [intros q0; unfold vc', rs, rid; apply vc_inc_ge | exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0)].
          -- intros wr we Hw; destruct (C6 wr we Hw) as [-> Hle]; split; [reflexivity | unfold vc', rs, rid; pose proof (vc_inc_ge (tr_role k c) (rs_vc (es_roles st (tr_role k c))) (tr_role k c)); lia].
          -- intros rr re Hin; destruct (C7 rr re Hin) as [-> Hle]; split; [reflexivity | unfold vc', rs, rid; pose proof (vc_inc_ge (tr_role k c) (rs_vc (es_roles st (tr_role k c))) (tr_role k c)); lia].
          -- rewrite Epc in C8 |- *; destruct isB_w; exact C8.
        * assert (Epc' : cpc' k0 c0 = cpc k0 c0) by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; try reflexivity; exfalso; apply Hne0; unfold rid; congruence).
          rewrite Epc', Hro_other by exact Hne0; split_and; try assumption.
          intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0); exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
  Qed.

  (** Helper: [ActFenceProxyAsync (tr_role k c) false] at [TCPChunk t ck TCCFenceProxy]. *)
  Lemma tr_inv_p1_cons_fence_proxy : forall st p ppc cpc k c t ck rest,
    tr_inv_body st p ppc cpc 1 ->
    k < NC -> c < 2 -> t < T -> ck < C ->
    cpc k c = TCPChunk t ck TCCFenceProxy ->
    let pc' := TCPChunk t ck TCCArrL in
    cons_pc_acts k c pc' = rest ->
    epoch_step_outcome st (ActFenceProxyAsync (tr_role k c) false) <> StepErr /\
    (forall st', epoch_step st (ActFenceProxyAsync (tr_role k c) false) = Some st' ->
      tr_inv st' (set_prog p (tr_role k c) rest)).
  Proof.
    intros st p ppc cpc k c t ck rest Hinv Hk Hc Ht Hck Epc pc' Hacts'.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    set (g := t * C + ck); set (r := g mod SR); set (q := g / SR); set (s := g mod OP).
    assert (Hr : r < SR) by (unfold r; apply Nat.mod_upper_bound; pose proof (tr_HSR tp Hwf); unfold SR; lia).
    assert (HOP_pos : 0 < OP) by (unfold OP; rewrite (tr_HOP tp Hwf); case (tr_split tp); lia).
    assert (Hs : s < OP) by (unfold s; apply Nat.mod_upper_bound; lia).
    set (rid := tr_role k c).
    assert (Hrid_lt : rid < NC * tr_n_roles_cta) by (clear - Hk Hc; unfold rid, tr_role, tr_n_roles_cta; lia).
    assert (Hwf_a : act_wf st (ActFenceProxyAsync rid false) = true).
    { apply tr_act_wf_simple with tp; [exact (ti_n_roles _ _ _ _ _ Hinv) | exact (ti_n_slots _ _ _ _ _ Hinv) | exact (ti_threads _ _ _ _ _ Hinv) | exact Hrid_lt]. }
    set (vc := rs_vc (es_roles st rid)).
    set (st_f := fold_left (fun acc s0 =>
                   let sl := es_slots acc s0 in
                   match sl_proxy sl, sl_writer sl with
                   | VisGeneric, Some (wr, we) =>
                       if Nat.eqb wr rid && vc_happens_after vc wr we then
                         upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl))
                       else acc
                   | _, _ => acc
                   end) (seq 0 (es_n_slots st)) st).
    set (st1 := set_unfenced st_f (unfenced_clear rid (es_unfenced st))).
    assert (Hs1 : epoch_step st (ActFenceProxyAsync rid false) = Some st1).
    { rewrite epoch_step_unfold_wf by exact Hwf_a; reflexivity. }
    destruct (epoch_step_outcome_of_some _ _ _ Hs1) as [Hne Huniq].
    split; [exact Hne | intros st' Hs'; rewrite (Huniq st' Hs')].
    clear Hwf_a Hs1 Hne Huniq Hs'.
    (* Meta & slot characterization via fold_fence_proxy_meta_gen / slot_gen *)
    destruct (fold_fence_proxy_meta_gen rid vc (seq 0 (es_n_slots st)) st) as (Mn & Ms & Mth & Mro & Mmb & _ & Mba & Msyn & _).
    fold st_f in Mn, Ms, Mth, Mro, Mmb, Mba, Msyn.
    assert (Hslot1 : forall x0, x0 < NC * S_ ->
      es_slots st1 x0 =
      let sl := es_slots st x0 in
      match sl_proxy sl, sl_writer sl with
      | VisGeneric, Some (wr, we) =>
          if Nat.eqb wr rid && vc_happens_after vc wr we then
            mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl)
          else sl
      | _, _ => sl
      end).
    { intros x0 Hx0; unfold st1; cbn [es_slots set_unfenced]; unfold st_f.
      etransitivity; [apply (fold_fence_proxy_slot_gen rid vc (seq 0 (es_n_slots st)) st x0 (seq_NoDup (es_n_slots st) 0))|].
      assert (Hin : nat_in_list x0 (seq 0 (es_n_slots st)) = true)
        by (apply nat_in_list_true_iff; apply in_seq; rewrite (ti_n_slots _ _ _ _ _ Hinv); lia).
      rewrite Hin; reflexivity. }
    assert (Hslot_lt : forall k0 loc, k0 < NC -> loc < S_ -> tr_slot tp k0 loc < NC * S_).
    { intros k0 loc Hk0 Hloc; unfold tr_slot, S_, NC, tr_n_ctas in *; case_eq (tr_clustered tp); intros Hcl; rewrite Hcl in Hk0; destruct k0 as [|[|?]]; lia. }
    (* Non-promoted slots are unchanged *)
    assert (Hsl_raw : forall k0 r0 x0, k0 < NC -> r0 < SR -> In x0 (tr_raw_stage_slots tp r0) -> es_slots st1 (tr_slot tp k0 x0) = es_slots st (tr_slot tp k0 x0)).
    { intros k0 r0 x0 Hk0 Hr0 Hx0; rewrite Hslot1 by (apply Hslot_lt; [exact Hk0 | apply tr_raw_slot_lt_S with r0; assumption]); cbv zeta.
      destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [Hsf _]; unfold slot_store_fenced, role_env in Hsf; rewrite (ti_n_roles _ _ _ _ _ Hinv) in Hsf.
      destruct (sl_proxy (es_slots st (tr_slot tp k0 x0))) eqn:Epx; try reflexivity.
      destruct (sl_writer (es_slots st (tr_slot tp k0 x0))) as [[wr we]|] eqn:Ewr; [|reflexivity].
      apply Nat.eqb_eq in Hsf; subst wr; rewrite (proj2 (Nat.eqb_neq (NC * tr_n_roles_cta) rid) ltac:(clear - Hrid_lt; lia)); reflexivity. }
    assert (Hsl_vote : forall k0 c0 p_par (isB : bool), k0 < NC -> c0 < 2 -> p_par < 2 ->
      let ls := if isB then tr_voteB_loc tp c0 p_par else tr_voteA_loc tp c0 p_par in
      es_slots st1 (tr_slot tp k0 ls) = es_slots st (tr_slot tp k0 ls)).
    { intros k0 c0 p_par isB Hk0 Hc0 Hpp ls; rewrite Hslot1 by (apply Hslot_lt; [exact Hk0 | unfold ls; apply tr_vote_slot_lt_S; assumption]); cbv zeta.
      pose proof (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp) as Q10'; cbv zeta in Q10'; fold ls in Q10'.
      destruct (vote_gen (cpc k0 c0) p_par isB) as [|t']; [rewrite Q10'; reflexivity | destruct Q10' as (stmp & rds & Esl & _); rewrite Esl; reflexivity]. }
    assert (Hsl_bulk : forall k0 c0, k0 < NC -> c0 < 2 -> es_slots st1 (tr_bulk_slot tp k0 c0) = es_slots st (tr_bulk_slot tp k0 c0)).
    { intros k0 c0 Hk0 Hc0; unfold tr_bulk_slot; rewrite Hslot1 by (apply Hslot_lt; [exact Hk0 | pose proof (tr_bulk_slot_bounds c0 Hc0); lia]); cbv zeta.
      fold (tr_bulk_slot tp k0 c0); destruct (Q12 k0 c0 Hk0 Hc0) as (_ & _ & _ & _ & _ & C6 & _ & C8).
      destruct (sl_proxy (es_slots st (tr_bulk_slot tp k0 c0))) eqn:Epx; try reflexivity.
      destruct (sl_writer (es_slots st (tr_bulk_slot tp k0 c0))) as [[wr we]|] eqn:Ewr; [|reflexivity].
      destruct (C6 wr we eq_refl) as [-> _].
      destruct (Nat.eqb_spec (tr_role k0 c0) rid) as [Eeq | Hne0]; [|reflexivity].
      assert (Ekc : k0 = k /\ c0 = c) by (clear - Hc Hc0 Eeq; unfold rid, tr_role, tr_n_roles_cta in *; lia); destruct Ekc as [-> ->].
      rewrite Epc in C8; cbn [cons_bulk_stage] in C8; destruct C8 as [_ [[_ [_ Hng]] | [_ [_ Hvb]]]]; [exfalso; exact (Hng eq_refl) | discriminate]. }
    (* Establish raw_slot_vc_dom for (k, c) at stage r, phase S q *)
    assert (Hrev_g : rev_of SR g r = q) by (clear; unfold rev_of, r, q; rewrite Nat.ltb_irrefl; lia).
    assert (Hdom_kc : forall mbf0, es_mbars st (tr_mfull tp k r) = Some mbf0 -> mb_phase mbf0 = S q ->
      forall x0, In x0 (tr_raw_stage_slots tp r) ->
        raw_slot_vc_dom (rs_vc (es_roles st rid)) (es_slots st (tr_slot tp k x0)) rid env_r).
    { intros mbf0 Embf0 Hphf x0 Hx0.
      destruct (Q5 k r Hk Hr) as (mbe & _ & _ & _ & _ & _ & _ & _ & Earrb & _ & _ & Est_le & _).
      destruct (Q6 k r Hk Hr) as (mbf1 & Embf1 & _ & _ & _ & _ & _ & _ & Fra_le & _ & Fob_le & _ & Fpb_b & _ & _ & _ & _ & _ & Fent & Fcvcs).
      rewrite Embf0 in Embf1; injection Embf1 as <-.
      assert (HarrL_q : c_arrL (cpc k c) r = q) by (rewrite Epc; cbn [c_arrL]; fold g; exact Hrev_g).
      assert (HarrR_q : c_arrR (cpc k c) r = q) by (rewrite Epc; cbn [c_arrR]; fold g; exact Hrev_g).
      assert (Hleg_le : raw_leg_of ppc k r x0 <= S q).
      { unfold raw_leg_of; destruct (Nat.eqb_spec x0 (tr_rawA_loc tp r)).
        - destruct (tpp_counters_order (ppc k) r) as (_ & _ & O3 & O4); destruct (Earrb c Hc) as [Hpe_le _]; clear - O3 O4 Est_le Hpe_le HarrL_q; lia.
        - case_eq (tr_clustered tp); intros Hcl.
          + destruct (Nat.eqb_spec x0 (tr_rawB_of_loc tp k r)).
            * destruct (tpp_counters_order (ppc k) r) as (_ & O2 & O3 & O4); destruct (Earrb c Hc) as [Hpe_le _]; clear - O2 O3 O4 Est_le Hpe_le HarrL_q; lia.
            * assert (Hk1 : 1 - k < NC) by (clear - Hk Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia).
              destruct (Q5 (1 - k) r Hk1 Hr) as (mbe1 & _ & _ & _ & _ & _ & _ & _ & Earrb1 & _ & _ & Est_le1 & _).
              destruct (Earrb1 c Hc) as (_ & _ & Hr1); destruct (Hr1 Hcl) as [Hpe1_le _].
              replace (1 - (1 - k)) with k in Hpe1_le by (clear - Hk Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia).
              destruct (tpp_counters_order (ppc (1 - k)) r) as (O1 & O2 & O3 & O4); clear - O1 O2 O3 O4 Est_le1 Hpe1_le HarrR_q; lia.
          + destruct (tpp_counters_order (ppc k) r) as (_ & O2 & O3 & O4); destruct (Earrb c Hc) as [Hpe_le _]; clear - O2 O3 O4 Est_le Hpe_le HarrL_q; lia. }
      assert (Hpf_le_leg : mb_phase mbf0 <= raw_leg_of ppc k r x0).
      { unfold raw_leg_of; destruct (Nat.eqb_spec x0 (tr_rawA_loc tp r)); [exact Fra_le|];
          case_eq (tr_clustered tp); intros Hcl; [destruct (Nat.eqb_spec x0 (tr_rawB_of_loc tp k r)); [exact Fob_le | exact (proj1 (Fpb_b Hcl))] | exact Fob_le]. }
      destruct (Q8 k r x0 Hk Hr Hx0) as [_ Hq8]; destruct (Hq8 mbf0 Embf0) as [_ Hq8'].
      destruct (Hq8' ltac:(lia)) as [_ Hqs]; destruct (Hqs q Hphf) as (_ & _ & (e0 & Ewr & _ & Hcvc_e) & Hrds).
      destruct (Fcvcs q ltac:(lia)) as [cvc Hcvc].
      destruct (Q12 k c Hk Hc) as (_ & _ & C3k & _).
      pose proof (C3k t ck TCCFenceProxy Epc) as C3'; cbv zeta in C3'; fold g r q in C3'.
      split.
      - intros e1 Ewr1; rewrite Ewr in Ewr1; injection Ewr1 as <-; pose proof (Hcvc_e cvc Hcvc); pose proof (C3' mbf0 cvc Embf0 Hcvc env_r); unfold rid; lia.
      - intros e1 Hin1; destruct (Hrds rid e1 Hin1) as (_ & _ & _ & Hle); exact Hle. }
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    assert (Hfen_pc' : forall r0, r0 < SR -> c_fenced pc' r0 = if r0 =? r then S q else c_fenced (cpc k c) r0).
    { intros r0 Hr0; rewrite Epc; unfold pc'; cbn [c_fenced]; fold g; rewrite (rev_of_succ SR g r0 (tr_HSR tp Hwf) Hr0); fold r.
      destruct (Nat.eqb_spec r0 r) as [->|]; [rewrite Hrev_g; lia | reflexivity]. }
    assert (Hmeta1 : es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
                     es_role_threads st1 = es_role_threads st /\ es_roles st1 = es_roles st /\
                     es_mbars st1 = es_mbars st /\ es_bars st1 = es_bars st /\
                     es_syncs st1 = es_syncs st /\ es_unfenced st1 = unfenced_clear rid (es_unfenced st))
      by (unfold st1; cbn [es_n_roles es_n_slots es_role_threads es_roles es_mbars es_bars es_syncs es_unfenced set_unfenced]; repeat split; assumption).
    clear Mn Ms Mth Mro Mmb Mba Msyn; destruct Hmeta1 as (Mn & Ms & Mth & Mro & Mmb & Mba & Msyn & Munf).
    clearbody st1.
    exists ppc, cpc', 1; constructor;
      try (rewrite Mn; exact (ti_n_roles _ _ _ _ _ Hinv)); try (rewrite Ms; exact (ti_n_slots _ _ _ _ _ Hinv));
      try (rewrite Mth; exact (ti_threads _ _ _ _ _ Hinv)); try exact (ti_ppc_wf _ _ _ _ _ Hinv);
      try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq (tr_prod k0) rid) ltac:(clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [->|Hnek]; destruct (Nat.eqb_spec c0 c) as [->|Hnec]; cbn;
        [rewrite Nat.eqb_refl; symmetry; exact Hacts'
        |rewrite (proj2 (Nat.eqb_neq (tr_role k c0) rid) ltac:(clear - Hc Hc0 Hnec; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k c0 Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 rid) ltac:(clear - Hrid_lt Hr0; lia)); exact (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn;
        [split_and; [exact Ht | exact Hck | exact I] | exact (ti_cpc_wf _ _ _ _ _ Hinv k c0 Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros _; rewrite Mro, Mmb, Mba, Msyn, Munf; split_and; try exact Q1; try exact Q4; try exact Q11; try exact Q13.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [split; [reflexivity | discriminate] | exact (Q2 k c0 Hk0 Hc0) | exact (Q2 k0 c Hk0 Hc0) | exact (Q2 k0 c0 Hk0 Hc0)].
      + intros k0 Hk0; assert (Hb1 : forall c0, bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0))
          by (intro c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc; reflexivity | reflexivity | reflexivity | reflexivity]);
        rewrite !Hb1; exact (Q3 k0 Hk0).
      + intros k0 r0 Hk0 Hr0; destruct (Q5 k0 r0 Hk0 Hr0) as (mbe0 & Embe0 & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
        assert (Harr_same : forall j c0, c_arrL (cpc' j c0) r0 = c_arrL (cpc j c0) r0 /\ c_arrR (cpc' j c0) r0 = c_arrR (cpc j c0) r0)
          by (intros j c0; unfold cpc'; destruct (Nat.eqb_spec j k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; rewrite ?Epc; split; reflexivity).
        exists mbe0; split; [exact Embe0 | cbv zeta; split_and; try assumption].
        * intros c0 Hc0; rewrite (proj1 (Harr_same k0 c0)), (proj2 (Harr_same (1 - k0) c0)); exact (E7 c0 Hc0).
        * rewrite (proj1 (Harr_same k0 0)), (proj1 (Harr_same k0 1)), (proj2 (Harr_same (1 - k0) 0)), (proj2 (Harr_same (1 - k0) 1)); exact E8.
        * intros c0 Hc0 HarrL mbf0 Embf0 Hphf x0 Hx0; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0); rewrite (proj1 (Harr_same k0 c0)) in HarrL; exact (E13 c0 Hc0 HarrL mbf0 Embf0 Hphf x0 Hx0).
        * intros Hcl c0 Hc0 HarrR mbf0 Embf0 Hphf x0 Hx0; assert (Hk1 : 1 - k0 < NC) by (clear - Hk0 Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia);
            rewrite (Hsl_raw (1 - k0) r0 x0 Hk1 Hr0 Hx0); rewrite (proj2 (Harr_same (1 - k0) c0)) in HarrR; exact (E14 Hcl c0 Hc0 HarrR mbf0 Embf0 Hphf x0 Hx0).
        * intros p' cvc0 Hp' Hcvc0; destruct (E15 p' cvc0 Hp' Hcvc0) as (A1 & A2 & A3); split_and; [exact A1 | |].
          -- intros c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0).
             unfold cpc' in Hfen; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb] in Hfen;
               [|exact (A2 c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0) | exact (A2 c Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0) | exact (A2 c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0)].
             rewrite (Hfen_pc' r0 Hr0) in Hfen; destruct (Nat.eqb_spec r0 r) as [->|];
               [destruct (E7 c Hc) as [Hpe_le _]; rewrite Epc in Hpe_le; cbn [c_arrL] in Hpe_le; fold g in Hpe_le; rewrite Hrev_g in Hpe_le; lia
               |exact (A2 c Hc Hfen mbf0 Embf0 Hphf x0 Hx0)].
          -- intros Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; assert (Hk1 : 1 - k0 < NC) by (clear - Hk0 Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia);
               rewrite (Hsl_raw (1 - k0) r0 x0 Hk1 Hr0 Hx0).
             unfold cpc' in Hfen; destruct (Nat.eqb_spec (1 - k0) k) as [Ek1|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb] in Hfen;
               [|exact (A3 Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0) | exact (A3 Hcl c Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0) | exact (A3 Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0)].
             rewrite (Hfen_pc' r0 Hr0) in Hfen; destruct (Nat.eqb_spec r0 r) as [->|];
               [destruct (E7 c Hc) as (_ & _ & Hrr1); destruct (Hrr1 Hcl) as [Hpe_le _]; rewrite Ek1, Epc in Hpe_le; cbn [c_arrR] in Hpe_le; fold g in Hpe_le; rewrite Hrev_g in Hpe_le; lia
               |rewrite <- Ek1 in Hfen; exact (A3 Hcl c Hc Hfen mbf0 Embf0 Hphf x0 Hx0)].
      + intros k0 r0 Hk0 Hr0; destruct (Q6 k0 r0 Hk0 Hr0) as (mbf0 & Embf0 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18).
        exists mbf0; split; [exact Embf0 | cbv zeta; split_and; try assumption].
        intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [pose proof (F17 c Hc0) as Hf17; rewrite Epc in Hf17; exact Hf17 | exact (F17 c0 Hc0) | exact (F17 c Hc0) | exact (F17 c0 Hc0)].
      + (* Unfenced *)
        intros q0 s' Hin; apply unfenced_clear_in in Hin as [Hin0 Hneq].
        destruct (Q7 q0 s' Hin0) as (k0 & c0 & r0 & x0 & Hk0 & Hc0 & Hr0 & Eq0 & Es0 & Hx0 & Hrr).
        exists k0, c0, r0, x0; split_and; try assumption.
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [exfalso; apply Hneq; exact Eq0 | exact Hrr | exact Hrr | exact Hrr].
      + (* Raw slots *)
        intros k0 r0 x0 Hk0 Hr0 Hx0; cbv zeta; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0); destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [Hsf Hq8]; split; [|exact Hq8].
        unfold slot_store_fenced, role_env; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0), Mn; exact Hsf.
      + (* Operand slots *)
        intros k0 c0 s1 isB Hk0 Hc0 Hs1' ls s0' sl; unfold sl, s0'; clear sl s0'.
        destruct (Q9 k0 c0 s1 isB Hk0 Hc0 Hs1') as (A1 & A2 & A3 & A4 & A5 & A6); fold ls in A1, A2, A3, A4, A5, A6.
        assert (Hsl_op : es_slots st1 (tr_slot tp k0 ls) =
          if (k0 =? k) && (c0 =? c) && (s1 =? s) then
            let sl0 := es_slots st (tr_slot tp k0 ls) in
            mk_slot_record (sl_writer sl0) (sl_readers sl0) VisBoth (sl_owner sl0)
          else es_slots st (tr_slot tp k0 ls)).
        { rewrite Hslot1 by (apply Hslot_lt; [exact Hk0 | unfold ls; apply tr_op_slot_lt_S; assumption]); cbv zeta.
          destruct ((k0 =? k) && (c0 =? c)) eqn:Ekc; cbn [andb].
          - apply andb_prop in Ekc as [Ek0 Ec0]; apply Nat.eqb_eq in Ek0; apply Nat.eqb_eq in Ec0; subst k0 c0.
            destruct (Nat.eqb_spec s1 s) as [->|Hnes1].
            + assert (Hjw1 : op_just_written (cpc k c) isB s = true) by (rewrite Epc; cbn [op_just_written]; fold g s; rewrite Nat.eqb_refl; reflexivity).
              assert (Hfw1 : op_fenced_since_write (cpc k c) s = false) by (rewrite Epc; reflexivity).
              destruct (A4 Hjw1) as [(we & Ewr & Hle) Hpx]; rewrite Hfw1 in Hpx.
              rewrite Hpx, Ewr; fold rid in Hle |- *; rewrite Nat.eqb_refl; unfold vc_happens_after, vc; rewrite (proj2 (Nat.leb_le _ _) Hle); reflexivity.
            + assert (Hjw0 : op_just_written (cpc k c) isB s1 = false) by (rewrite Epc; cbn [op_just_written]; fold g s; rewrite (proj2 (Nat.eqb_neq s s1) ltac:(lia)); reflexivity).
              destruct (A5 Hjw0) as [Hng _]; destruct (sl_proxy (es_slots st (tr_slot tp k ls))); try reflexivity; contradiction.
          - destruct (sl_proxy (es_slots st (tr_slot tp k0 ls))); try reflexivity.
            destruct (sl_writer (es_slots st (tr_slot tp k0 ls))) as [[wr we]|] eqn:Ewr; [|reflexivity].
            destruct (A2 wr we eq_refl) as [-> _].
            assert (Hne_r : tr_role k0 c0 <> rid).
            { intro Heq; assert (Ekc' : k0 = k /\ c0 = c) by (clear - Hc Hc0 Heq; unfold rid, tr_role, tr_n_roles_cta in *; lia); destruct Ekc' as [-> ->]; rewrite (Nat.eqb_refl k), (Nat.eqb_refl c) in Ekc; discriminate. }
            rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) rid) Hne_r); reflexivity. }
        rewrite Hsl_op.
        assert (Hsame_op : op_just_written (cpc' k0 c0) isB s1 = op_just_written (cpc k0 c0) isB s1 /\
                           c_g_written (cpc' k0 c0) isB = c_g_written (cpc k0 c0) isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; rewrite ?Epc; split; reflexivity).
        rewrite (proj1 Hsame_op), (proj2 Hsame_op).
        assert (Hown_same : sl_owner (if (k0 =? k) && (c0 =? c) && (s1 =? s) then
            let sl0 := es_slots st (tr_slot tp k0 ls) in mk_slot_record (sl_writer sl0) (sl_readers sl0) VisBoth (sl_owner sl0)
          else es_slots st (tr_slot tp k0 ls)) = sl_owner (es_slots st (tr_slot tp k0 ls))) by (case ((k0 =? k) && (c0 =? c) && (s1 =? s)); reflexivity).
        assert (Hwr_same : sl_writer (if (k0 =? k) && (c0 =? c) && (s1 =? s) then
            let sl0 := es_slots st (tr_slot tp k0 ls) in mk_slot_record (sl_writer sl0) (sl_readers sl0) VisBoth (sl_owner sl0)
          else es_slots st (tr_slot tp k0 ls)) = sl_writer (es_slots st (tr_slot tp k0 ls))) by (case ((k0 =? k) && (c0 =? c) && (s1 =? s)); reflexivity).
        assert (Hrd_same : sl_readers (if (k0 =? k) && (c0 =? c) && (s1 =? s) then
            let sl0 := es_slots st (tr_slot tp k0 ls) in mk_slot_record (sl_writer sl0) (sl_readers sl0) VisBoth (sl_owner sl0)
          else es_slots st (tr_slot tp k0 ls)) = sl_readers (es_slots st (tr_slot tp k0 ls))) by (case ((k0 =? k) && (c0 =? c) && (s1 =? s)); reflexivity).
        split_and.
        * rewrite Hown_same; eapply owner_eq_wgmma_ext; [intros q0 _; rewrite Mro; reflexivity | exact A1].
        * rewrite Hwr_same; exact A2.
        * rewrite Hwr_same; exact A3.
        * intros Hj; rewrite Hwr_same; destruct (A4 Hj) as [Hw Hpx]; split; [exact Hw|].
          unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; destruct (Nat.eqb_spec s1 s) as [->|]; cbn [andb];
            try (unfold pc'; cbn [op_fenced_since_write]; fold g s; rewrite Nat.eqb_refl; reflexivity);
            try (unfold pc'; cbn [op_fenced_since_write]; fold g s; rewrite (proj2 (Nat.eqb_neq s s1) ltac:(lia)); rewrite Epc in Hpx; exact Hpx);
            exact Hpx.
        * intros Hj; rewrite Hwr_same; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; destruct (Nat.eqb_spec s1 s) as [->|]; cbn [andb];
            try (rewrite Epc in Hj; cbn [op_just_written] in Hj; fold g s in Hj; rewrite Nat.eqb_refl in Hj; discriminate); exact (A5 Hj).
        * rewrite Hrd_same; intros rr re Hin; destruct (A6 rr re Hin) as (c' & Hc' & Err & Hle & Hdisj); exists c'; split_and; [exact Hc' | exact Err | exact Hle|].
          assert (Hq_same : cons_wgmma_queued (cpc' k0 c') = cons_wgmma_queued (cpc k0 c') /\ op_just_retired (cpc' k0 c') s1 = op_just_retired (cpc k0 c') s1)
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn [andb]; rewrite ?Epc; split; reflexivity).
          rewrite (proj1 Hq_same), (proj2 Hq_same); exact Hdisj.
      + (* Vote slots *)
        intros k0 c0 p_par isB Hk0 Hc0 Hpp ls sl; unfold sl; clear sl.
        pose proof (Hsl_vote k0 c0 p_par isB Hk0 Hc0 Hpp) as Eslv; cbv zeta in Eslv; fold ls in Eslv; rewrite Eslv.
        pose proof (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp) as Q10'; cbv zeta in Q10'; fold ls in Q10'.
        assert (Hvg : vote_gen (cpc' k0 c0) p_par isB = vote_gen (cpc k0 c0) p_par isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; rewrite ?Epc; reflexivity).
        rewrite Hvg; destruct (vote_gen (cpc k0 c0) p_par isB) as [|t']; [exact Q10'|].
        destruct Q10' as (stmp & rds & Esl & Hstmp & Hpre & Hrds); exists stmp, rds; split_and; [exact Esl | exact Hstmp | |].
        * intros Hpb; apply Hpre; unfold cpc' in Hpb; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb] in Hpb; rewrite ?Epc; exact Hpb.
        * intros rr rsmp Hin; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [pose proof (Hrds rr rsmp Hin) as Hrd0; rewrite Epc in Hrd0; exact Hrd0 | exact (Hrds rr rsmp Hin) | exact (Hrds rr rsmp Hin) | exact (Hrds rr rsmp Hin)].
      + (* Consumer queues & bulk *)
        intros k0 c0 Hk0 Hc0; cbv zeta; rewrite (Hsl_bulk k0 c0 Hk0 Hc0).
        destruct (Q12 k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb].
        * rewrite Epc in C1, C2, C5, C8; split_and; try assumption.
          -- intros t0 ck0 sub0 Hpc0; unfold pc' in Hpc0; injection Hpc0 as <- <- <-; exact (C3 t ck TCCFenceProxy Epc).
          -- intros t0 ck0 rem0 Hpc0; unfold pc' in Hpc0; discriminate.
          -- intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (Hsl_raw k r0 x0 Hk Hr0 Hx0).
             rewrite (Hfen_pc' r0 Hr0) in Hfen; destruct (Nat.eqb_spec r0 r) as [->|];
               [assert (p' = q) by lia; subst p'; exact (Hdom_kc mbf0 Embf0 Hphf x0 Hx0) | rewrite <- Epc in C5; exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0)].
        * split_and; try assumption; intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (Hsl_raw k r0 x0 Hk Hr0 Hx0); exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
        * split_and; try assumption; intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0); exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
        * split_and; try assumption; intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0); exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
  Qed.

  (** Helper: [ActMbarArrive] (local 128 at [TCCArrL]) or [ActMbarArriveWarps] (remote 4 at [TCCArrR]). *)
  Lemma tr_inv_p1_cons_arr : forall st p ppc cpc k c t ck (is_remote : bool) rest,
    tr_inv_body st p ppc cpc 1 ->
    k < NC -> c < 2 -> t < T -> ck < C ->
    (is_remote = true -> tr_clustered tp = true) ->
    cpc k c = TCPChunk t ck (if is_remote then TCCArrR else TCCArrL) ->
    let g := t * C + ck in
    let r := g mod SR in
    let k_m := if is_remote then 1 - k else k in
    let act := if is_remote then ActMbarArriveWarps (tr_role k c) (tr_mempty tp k_m r)
               else ActMbarArrive (tr_role k c) (tr_mempty tp k_m r) 1 false in
    let pc' := TCPChunk t ck (if is_remote then TCCBar1Post else if tr_clustered tp then TCCArrR else TCCBar1Post) in
    cons_pc_acts k c pc' = rest ->
    epoch_step_outcome st act <> StepErr /\
    (forall st', epoch_step st act = Some st' ->
      tr_inv st' (set_prog p (tr_role k c) rest)).
  Proof.
    intros st p ppc cpc k c t ck is_remote rest Hinv Hk Hc Ht Hck Hrem_cl Epc g r k_m act pc' Hacts'.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    set (q := g / SR).
    assert (Hr : r < SR) by (unfold r; apply Nat.mod_upper_bound; pose proof (tr_HSR tp Hwf); unfold SR; lia).
    assert (Hkm : k_m < NC) by (unfold k_m; destruct is_remote; [pose proof (Hrem_cl eq_refl) as Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia | exact Hk]).
    set (rid := tr_role k c).
    assert (Hrid_lt : rid < NC * tr_n_roles_cta) by (clear - Hk Hc; unfold rid, tr_role, tr_n_roles_cta; lia).
    assert (Hwf_a : act_wf st act = true).
    { unfold act; destruct is_remote; apply tr_act_wf_simple with tp; try exact (ti_n_roles _ _ _ _ _ Hinv); try exact (ti_n_slots _ _ _ _ _ Hinv); try exact (ti_threads _ _ _ _ _ Hinv); exact Hrid_lt. }
    destruct (Q5 k_m r Hkm Hr) as (mbe & Embe & Eia & Efi & Etx & Eiss & Ecmp & Evis & Earrb & Earr_eq & Earr_lt & Est_le & Ecvcs & _ & EdomL & EdomR & EdomC).
    destruct (Q6 k r Hk Hr) as (mbf & Embf & _ & _ & _ & Fpf_le & _ & _ & _ & _ & _ & _ & Fpb_b & _ & _ & _ & _ & _ & Fent & _).
    assert (Hrev_g : rev_of SR g r = q) by (clear; unfold rev_of, r, q; rewrite Nat.ltb_irrefl; lia).
    assert (Hent_sq : c_entered (cpc k c) r = S q) by (rewrite Epc; destruct is_remote; cbn [c_entered]; fold g; rewrite (rev_of_succ SR g r (tr_HSR tp Hwf) Hr); fold r; rewrite Nat.eqb_refl, Hrev_g; lia).
    assert (Hfen_sq : c_fenced (cpc k c) r = S q) by (rewrite Epc; destruct is_remote; cbn [c_fenced]; fold g; rewrite (rev_of_succ SR g r (tr_HSR tp Hwf) Hr); fold r; rewrite Nat.eqb_refl, Hrev_g; lia).
    assert (Harr_before : (if is_remote then c_arrR (cpc k c) r else c_arrL (cpc k c) r) = q)
      by (rewrite Epc; destruct is_remote; cbn [c_arrL c_arrR]; fold g; exact Hrev_g).
    (* Deduce mb_phase mbe = q and mb_phase mbf = S q *)
    assert (Hpe_pf : mb_phase mbe = q /\ mb_phase mbf = S q).
    { pose proof (Fent c Hc) as Hent_le.
      destruct is_remote eqn:Erem.
      - pose proof (Hrem_cl eq_refl) as Hcl; unfold k_m in Earrb, Est_le.
        destruct (Earrb c Hc) as (_ & _ & Hrb); destruct (Hrb Hcl) as [Hpe_le _].
        replace (1 - (1 - k)) with k in Hpe_le by (clear - Hk Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia).
        destruct (Fpb_b Hcl) as [Hpf_pb _]; destruct (tpp_counters_order (ppc (1 - k)) r) as (O1 & O2 & O3 & O4).
        clear - Hent_sq Hent_le Harr_before Hpe_le Hpf_pb O1 O2 O3 O4 Est_le; lia.
      - unfold k_m in Earrb, Est_le; destruct (Earrb c Hc) as [Hpe_le _].
        destruct (tpp_counters_order (ppc k) r) as (_ & _ & _ & O4).
        clear - Hent_sq Hent_le Harr_before Hpe_le Fpf_le O4 Est_le; lia. }
    destruct Hpe_pf as [Hpe_q Hpf_sq].
    set (delta := if is_remote then 4 else 128).
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    assert (HarrL_pc' : forall r0, r0 < SR -> c_arrL pc' r0 = if negb is_remote && (r0 =? r) then S q else c_arrL (cpc k c) r0).
    { intros r0 Hr0; rewrite Epc; unfold pc'; destruct is_remote; cbn [negb andb c_arrL]; [reflexivity|].
      case (tr_clustered tp); cbn [c_arrL]; fold g; rewrite (rev_of_succ SR g r0 (tr_HSR tp Hwf) Hr0); fold r; (destruct (Nat.eqb_spec r0 r) as [->|]; [rewrite Hrev_g; lia | reflexivity]). }
    assert (HarrR_pc' : tr_clustered tp = true -> forall r0, r0 < SR -> c_arrR pc' r0 = if is_remote && (r0 =? r) then S q else c_arrR (cpc k c) r0).
    { intros Hcl r0 Hr0; rewrite Epc; unfold pc'; destruct is_remote; cbn [andb c_arrR].
      - fold g; rewrite (rev_of_succ SR g r0 (tr_HSR tp Hwf) Hr0); fold r; destruct (Nat.eqb_spec r0 r) as [->|]; [rewrite Hrev_g; lia | reflexivity].
      - rewrite Hcl; reflexivity. }
    assert (Harr_sum :
      mb_arrived mbe + delta =
        128 * (c_arrL (cpc' k_m 0) r - q) + 128 * (c_arrL (cpc' k_m 1) r - q) +
        (if tr_clustered tp then 4 * (c_arrR (cpc' (1 - k_m) 0) r - q) + 4 * (c_arrR (cpc' (1 - k_m) 1) r - q) else 0) /\
      mb_arrived mbe + delta <= tr_empty_arrivals tp).
    { assert (Hb0 := Earrb 0 ltac:(lia)); assert (Hb1 := Earrb 1 ltac:(lia)); rewrite Hpe_q in Earr_eq, Hb0, Hb1.
      assert (Hcl_km : tr_clustered tp = true -> 1 - (1 - k) = k) by (intro Hcl; clear - Hk Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia).
      assert (Hne_k : tr_clustered tp = true -> 1 - k <> k) by (intro Hcl; clear - Hk Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia).
      destruct is_remote eqn:Erem.
      - pose proof (Hrem_cl eq_refl) as Hcl; unfold k_m, delta in Earr_eq, Hb0, Hb1 |- *; rewrite Hcl in Earr_eq |- *; rewrite (Hcl_km Hcl) in Earr_eq, Hb0, Hb1 |- *.
        assert (HL0 : c_arrL (cpc' (1 - k) 0) r = c_arrL (cpc (1 - k) 0) r)
          by (unfold cpc'; rewrite (proj2 (Nat.eqb_neq (1 - k) k) (Hne_k Hcl)); reflexivity).
        assert (HL1 : c_arrL (cpc' (1 - k) 1) r = c_arrL (cpc (1 - k) 1) r)
          by (unfold cpc'; rewrite (proj2 (Nat.eqb_neq (1 - k) k) (Hne_k Hcl)); reflexivity).
        destruct c as [|[|?]]; [| |lia].
        + assert (HR0 : c_arrR (cpc' k 0) r = S q) by (unfold cpc'; rewrite (Nat.eqb_refl k), (Nat.eqb_refl 0); cbn [andb]; rewrite (HarrR_pc' Hcl r Hr), Nat.eqb_refl; reflexivity).
          assert (HR1 : c_arrR (cpc' k 1) r = c_arrR (cpc k 1) r) by (unfold cpc'; rewrite (Nat.eqb_refl k); reflexivity).
          rewrite HL0, HL1, HR0, HR1; unfold tr_empty_arrivals; rewrite Hcl; destruct Hb0 as (? & ? & H0r), Hb1 as (? & ? & H1r); destruct (H0r Hcl), (H1r Hcl); clear - Earr_eq Harr_before H H0 H1 H2 H3 H4 H5 H6; lia.
        + assert (HR0 : c_arrR (cpc' k 0) r = c_arrR (cpc k 0) r) by (unfold cpc'; rewrite (Nat.eqb_refl k); reflexivity).
          assert (HR1 : c_arrR (cpc' k 1) r = S q) by (unfold cpc'; rewrite (Nat.eqb_refl k), (Nat.eqb_refl 1); cbn [andb]; rewrite (HarrR_pc' Hcl r Hr), Nat.eqb_refl; reflexivity).
          rewrite HL0, HL1, HR0, HR1; unfold tr_empty_arrivals; rewrite Hcl; destruct Hb0 as (? & ? & H0r), Hb1 as (? & ? & H1r); destruct (H0r Hcl), (H1r Hcl); clear - Earr_eq Harr_before H H0 H1 H2 H3 H4 H5 H6; lia.
      - unfold k_m, delta in *.
        assert (HR_eq : tr_clustered tp = true -> c_arrR (cpc' (1 - k) 0) r = c_arrR (cpc (1 - k) 0) r /\ c_arrR (cpc' (1 - k) 1) r = c_arrR (cpc (1 - k) 1) r)
          by (intro Hcl; unfold cpc'; rewrite (proj2 (Nat.eqb_neq (1 - k) k) (Hne_k Hcl)); split; reflexivity).
        destruct c as [|[|?]]; [| |lia].
        + assert (HL0 : c_arrL (cpc' k 0) r = S q) by (unfold cpc'; rewrite (Nat.eqb_refl k), (Nat.eqb_refl 0); cbn [andb]; rewrite (HarrL_pc' r Hr), Nat.eqb_refl; reflexivity).
          assert (HL1 : c_arrL (cpc' k 1) r = c_arrL (cpc k 1) r) by (unfold cpc'; rewrite (Nat.eqb_refl k); reflexivity).
          rewrite HL0, HL1; unfold tr_empty_arrivals; case_eq (tr_clustered tp); intros Hcl; rewrite Hcl in Earr_eq;
            [destruct (HR_eq Hcl) as [-> ->]; destruct Hb0 as (? & ? & H0r), Hb1 as (? & ? & H1r); destruct (H0r Hcl), (H1r Hcl); clear - Earr_eq Harr_before H H0 H1 H2 H3 H4 H5 H6; lia
            |destruct Hb0 as (? & ? & _), Hb1 as (? & ? & _); clear - Earr_eq Harr_before H H0 H1 H2; lia].
        + assert (HL0 : c_arrL (cpc' k 0) r = c_arrL (cpc k 0) r) by (unfold cpc'; rewrite (Nat.eqb_refl k); reflexivity).
          assert (HL1 : c_arrL (cpc' k 1) r = S q) by (unfold cpc'; rewrite (Nat.eqb_refl k), (Nat.eqb_refl 1); cbn [andb]; rewrite (HarrL_pc' r Hr), Nat.eqb_refl; reflexivity).
          rewrite HL0, HL1; unfold tr_empty_arrivals; case_eq (tr_clustered tp); intros Hcl; rewrite Hcl in Earr_eq;
            [destruct (HR_eq Hcl) as [-> ->]; destruct Hb0 as (? & ? & H0r), Hb1 as (? & ? & H1r); destruct (H0r Hcl), (H1r Hcl); clear - Earr_eq Harr_before H H0 H1 H2 H3 H4 H5 H6; lia
            |destruct Hb0 as (? & ? & _), Hb1 as (? & ? & _); clear - Earr_eq Harr_before H H0 H1 H2; lia]. }
    destruct Harr_sum as [Harr_eq' Harr_le'].
    set (mb1 := mk_mbar_record (mb_init_arrivals mbe) (mb_init_role mbe) (mb_init_vc mbe) (mb_fenced_init mbe)
                  (mb_phase mbe) (mb_arrived mbe + delta) (mb_pending_tx mbe)
                  (mb_issued_tmas mbe) (mb_completed_tmas mbe)
                  (vc_join (mb_phase_vc mbe) (rs_vc (es_roles st rid)))
                  (mb_phase_slots mbe) (mb_completed_vcs mbe)).
    assert (Hs1 : epoch_step st act = Some (mbar_maybe_complete st (tr_mempty tp k_m r) mb1)).
    { rewrite epoch_step_unfold_wf by exact Hwf_a; unfold act; destruct is_remote;
        cbn [epoch_step_core]; fold rid; rewrite Embe, (ti_threads _ _ _ _ _ Hinv); unfold tr_threads;
        rewrite (Evis rid Hrid_lt);
        [replace (128 / 32) with 4 by reflexivity | replace (128 * 1) with 128 by reflexivity];
        fold delta;
        assert (Hdnz : negb (delta =? 0) = true) by (unfold delta; reflexivity);
        assert (Hle_mb : (mb_arrived mbe + delta <=? mb_init_arrivals mbe) = true) by (rewrite Eia; apply Nat.leb_le; exact Harr_le');
        rewrite Hdnz, Hle_mb; reflexivity. }
    destruct (epoch_step_outcome_of_some _ _ _ Hs1) as [Hne Huniq].
    split; [exact Hne | intros st' Hs'; rewrite (Huniq st' Hs')].
    clear Hwf_a Hs1 Hne Huniq Hs'.
    (* Consumer (k, c) already has raw_slot_vc_dom from C5! *)
    destruct (Q12 k c Hk Hc) as (_ & _ & _ & _ & C5kc & _).
    assert (Hdom_kc : forall mbf0, es_mbars st (tr_mfull tp k r) = Some mbf0 -> mb_phase mbf0 = S q ->
      forall x0, In x0 (tr_raw_stage_slots tp r) ->
        raw_slot_vc_dom (rs_vc (es_roles st rid)) (es_slots st (tr_slot tp k x0)) rid env_r).
    { intros mbf0 Embf0 Hphf x0 Hx0; exact (C5kc r q Hr Hfen_sq mbf0 Embf0 Hphf x0 Hx0). }
    assert (Hpc_same :
      bar1_epoch pc' = bar1_epoch (cpc k c) /\
      (forall r0, c_entered pc' r0 = c_entered (cpc k c) r0 /\ c_fenced pc' r0 = c_fenced (cpc k c) r0 /\
        cons_reading_raw pc' r0 = cons_reading_raw (cpc k c) r0) /\
      cons_wgmma_queued pc' = cons_wgmma_queued (cpc k c) /\ cons_wgmma_pending pc' = cons_wgmma_pending (cpc k c) /\
      (forall s', op_just_retired pc' s' = op_just_retired (cpc k c) s') /\
      (forall isB s', op_just_written pc' isB s' = op_just_written (cpc k c) isB s') /\
      (forall s', op_fenced_since_write pc' s' = op_fenced_since_write (cpc k c) s') /\
      (forall isB, c_g_written pc' isB = c_g_written (cpc k c) isB) /\
      (forall p_par isB, vote_gen pc' p_par isB = vote_gen (cpc k c) p_par isB) /\
      (forall t' isB, vote_pre_bar1 pc' t' isB = vote_pre_bar1 (cpc k c) t' isB) /\
      cons_bulk_stage pc' = cons_bulk_stage (cpc k c)).
    { rewrite Epc; unfold pc'; destruct is_remote; [repeat split | case (tr_clustered tp); repeat split]. }
    destruct Hpc_same as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11).
    (* Helper: unchanged other empty mbarriers *)
    assert (Hother_arr : forall k0 r0, k0 < NC -> r0 < SR -> (k0 <> k_m \/ r0 <> r) ->
      (forall c0, c0 < 2 -> c_arrL (cpc' k0 c0) r0 = c_arrL (cpc k0 c0) r0) /\
      (tr_clustered tp = true -> forall c0, c0 < 2 -> c_arrR (cpc' (1 - k0) c0) r0 = c_arrR (cpc (1 - k0) c0) r0)).
    { intros k0 r0 Hk0 Hr0 Hne_kr; split.
      - intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; try reflexivity.
        rewrite (HarrL_pc' r0 Hr0); destruct is_remote; [reflexivity|]; destruct Hne_kr as [Hk_ne | Hr_ne];
          [exfalso; apply Hk_ne; reflexivity | rewrite (proj2 (Nat.eqb_neq r0 r) Hr_ne); reflexivity].
      - intros Hcl c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec (1 - k0) k) as [Ek1|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; try reflexivity.
        rewrite (HarrR_pc' Hcl r0 Hr0); destruct is_remote; [|rewrite Ek1; reflexivity]; destruct Hne_kr as [Hk_ne | Hr_ne];
          [exfalso; apply Hk_ne; unfold k_m; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia
          |rewrite (proj2 (Nat.eqb_neq r0 r) Hr_ne), Ek1; reflexivity]. }
    (* Now split on mbar_maybe_complete: mb_arrived mbe + delta =? tr_empty_arrivals tp *)
    assert (Hcond_eq : (mb_arrived mb1 =? mb_init_arrivals mb1) && (mb_pending_tx mb1 =? 0) && (mb_completed_tmas mb1 =? mb_issued_tmas mb1) =
                       (mb_arrived mbe + delta =? tr_empty_arrivals tp))
      by (unfold mb1; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_issued_tmas mb_completed_tmas]; rewrite Eia, Etx, Eiss, Ecmp; cbn [Nat.eqb andb]; rewrite !Bool.andb_true_r; reflexivity).
    unfold mbar_maybe_complete; rewrite Hcond_eq.
    destruct (Nat.eqb_spec (mb_arrived mbe + delta) (tr_empty_arrivals tp)) as [Hcomp | Hncomp].
    - (* Case 1: mempty completes! Phase advances q -> S q. *)
      assert (Hall_arr :
        c_arrL (cpc' k_m 0) r = S q /\ c_arrL (cpc' k_m 1) r = S q /\
        (tr_clustered tp = true -> c_arrR (cpc' (1 - k_m) 0) r = S q /\ c_arrR (cpc' (1 - k_m) 1) r = S q)).
      { assert (Hb0 := Earrb 0 ltac:(lia)); assert (Hb1 := Earrb 1 ltac:(lia)); rewrite Hpe_q in Hb0, Hb1.
        assert (Hcl_km : tr_clustered tp = true -> 1 - (1 - k) = k) by (intro Hcl; clear - Hk Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia).
        assert (HleL0 : c_arrL (cpc' k_m 0) r <= S q).
        { unfold cpc'; destruct (Nat.eqb_spec k_m k) as [Ek|]; destruct (Nat.eqb_spec 0 c) as [<-|]; cbn [andb]; try lia.
          rewrite (HarrL_pc' r Hr); destruct is_remote; cbn [negb andb]; [rewrite <- Ek; lia | rewrite Nat.eqb_refl; lia]. }
        assert (HleL1 : c_arrL (cpc' k_m 1) r <= S q).
        { unfold cpc'; destruct (Nat.eqb_spec k_m k) as [Ek|]; destruct (Nat.eqb_spec 1 c) as [<-|]; cbn [andb]; try lia.
          rewrite (HarrL_pc' r Hr); destruct is_remote; cbn [negb andb]; [rewrite <- Ek; lia | rewrite Nat.eqb_refl; lia]. }
        assert (HleR0 : tr_clustered tp = true -> c_arrR (cpc' (1 - k_m) 0) r <= S q).
        { intro Hcl; unfold cpc'; destruct (Nat.eqb_spec (1 - k_m) k) as [Ek1|]; destruct (Nat.eqb_spec 0 c) as [<-|]; cbn [andb];
            try (destruct Hb0 as (_ & _ & H0r); destruct (H0r Hcl); lia).
          rewrite (HarrR_pc' Hcl r Hr); destruct is_remote; cbn [andb]; [rewrite Nat.eqb_refl; lia | rewrite <- Ek1; destruct Hb0 as (_ & _ & H0r); destruct (H0r Hcl); lia]. }
        assert (HleR1 : tr_clustered tp = true -> c_arrR (cpc' (1 - k_m) 1) r <= S q).
        { intro Hcl; unfold cpc'; destruct (Nat.eqb_spec (1 - k_m) k) as [Ek1|]; destruct (Nat.eqb_spec 1 c) as [<-|]; cbn [andb];
            try (destruct Hb1 as (_ & _ & H1r); destruct (H1r Hcl); lia).
          rewrite (HarrR_pc' Hcl r Hr); destruct is_remote; cbn [andb]; [rewrite Nat.eqb_refl; lia | rewrite <- Ek1; destruct Hb1 as (_ & _ & H1r); destruct (H1r Hcl); lia]. }
        unfold tr_empty_arrivals in Hcomp; case_eq (tr_clustered tp); intros Hcl; rewrite Hcl in Hcomp, Harr_eq'.
        - pose proof (HleR0 Hcl); pose proof (HleR1 Hcl); split_and; [clear - Hcomp Harr_eq' HleL0 HleL1 H H0; lia | clear - Hcomp Harr_eq' HleL0 HleL1 H H0; lia | intros _; split; clear - Hcomp Harr_eq' HleL0 HleL1 H H0; lia].
        - split_and; [clear - Hcomp Harr_eq' HleL0 HleL1; lia | clear - Hcomp Harr_eq' HleL0 HleL1; lia | discriminate]. }
      destruct Hall_arr as (Hal0 & Hal1 & Har_all).
      set (e_env := role_env st).
      assert (He_env : e_env = env_r) by (unfold e_env, role_env, env_r; exact (ti_n_roles _ _ _ _ _ Hinv)).
      set (env_rs := es_roles st e_env).
      set (env_epoch := S (rs_vc env_rs e_env)).
      set (env_rs' := set_role_vc env_rs (vc_set e_env env_epoch (rs_vc env_rs))).
      set (st_env := upd_role st e_env env_rs').
      set (completed_vc := vc_set e_env env_epoch (mb_phase_vc mb1)).
      set (completed_vcs' := fun p0 => if p0 =? mb_phase mb1 then Some completed_vc else mb_completed_vcs mb1 p0).
      set (mb2 := mk_mbar_record (mb_init_arrivals mb1) (mb_init_role mb1) (mb_init_vc mb1) (mb_fenced_init mb1)
                    (S (mb_phase mb1)) 0 0 0 0 vc_empty [] completed_vcs').
      set (st_m := upd_mbar st_env (tr_mempty tp k_m r) mb2).
      set (st2 := fold_left (fun acc s0 =>
                    let sl := es_slots acc s0 in
                    match sl_owner sl with
                    | OwnerTma m' p' =>
                        if (m' =? tr_mempty tp k_m r) && (p' =? mb_phase mb1) then
                          upd_slot acc s0 (mk_slot_record (Some (e_env, env_epoch)) [] VisBoth OwnerNone)
                        else acc
                    | _ => acc
                    end) (mb_phase_slots mb1) st_m).
      change (tr_inv (let p := mb_phase mb1 in
                      let env_r := role_env st in
                      let env_rs := es_roles st env_r in
                      let env_epoch := S (rs_vc env_rs env_r) in
                      let env_rs' := set_role_vc env_rs (vc_set env_r env_epoch (rs_vc env_rs)) in
                      let completed_vc := vc_set env_r env_epoch (mb_phase_vc mb1) in
                      let completed_vcs' := fun p' => if p' =? p then Some completed_vc else mb_completed_vcs mb1 p' in
                      let mb' := mk_mbar_record (mb_init_arrivals mb1) (mb_init_role mb1) (mb_init_vc mb1) (mb_fenced_init mb1)
                                   (S p) 0 0 0 0 vc_empty [] completed_vcs' in
                      let st1 := upd_mbar (upd_role st env_r env_rs') (tr_mempty tp k_m r) mb' in
                      fold_left (fun acc s => let sl := es_slots acc s in match sl_owner sl with
                        | OwnerTma m' p' => if (m' =? tr_mempty tp k_m r) && (p' =? p)
                            then upd_slot acc s (mk_slot_record (Some (env_r, env_epoch)) [] VisBoth OwnerNone)
                            else acc
                        | _ => acc end) (mb_phase_slots mb1) st1) (set_prog p rid rest))
        with (tr_inv st2 (set_prog p rid rest)).
      destruct (fold_left_tma_complete_meta e_env env_epoch (tr_mempty tp k_m r) (mb_phase mb1) (mb_phase_slots mb1) st_m) as (Mn & Ms & Mth & Mro & Mmb & _ & Mba & Msyn & Munf).
      fold st2 in Mn, Ms, Mth, Mro, Mmb, Mba, Msyn, Munf.
      assert (Hro_user : forall q0, q0 < NC * tr_n_roles_cta -> es_roles st2 q0 = es_roles st q0).
      { intros q0 Hq0; rewrite Mro; unfold st_m, st_env; cbn [es_roles upd_mbar upd_role]; rewrite He_env; rewrite (proj2 (Nat.eqb_neq q0 env_r) ltac:(unfold env_r; lia)); reflexivity. }
      assert (Hro_env : rs_vc (es_roles st2 env_r) env_r = S (rs_vc (es_roles st env_r) env_r)).
      { rewrite Mro; unfold st_m, st_env, env_rs', env_epoch, env_rs; cbn [es_roles upd_mbar upd_role]; rewrite He_env, Nat.eqb_refl; unfold set_role_vc; cbn [rs_vc]; unfold vc_set; rewrite Nat.eqb_refl; reflexivity. }
      assert (Hsl_noop : forall s0, (forall p0, sl_owner (es_slots st s0) <> OwnerTma (tr_mempty tp k_m r) p0) -> es_slots st2 s0 = es_slots st s0).
      { intros s0 Hno; unfold st2; etransitivity; [apply fold_left_tma_complete_noop_slot; exact Hno | reflexivity]. }
      assert (Hsl_raw : forall k0 r0 x0, k0 < NC -> r0 < SR -> In x0 (tr_raw_stage_slots tp r0) -> es_slots st2 (tr_slot tp k0 x0) = es_slots st (tr_slot tp k0 x0)).
      { intros k0 r0 x0 Hk0 Hr0 Hx0; apply Hsl_noop; intros p0 Hown.
        destruct (Q6 k0 r0 Hk0 Hr0) as (mbf0 & Embf0 & _); destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [_ Hq8]; destruct (Hq8 mbf0 Embf0) as [H1 H2].
        destruct (Nat.eq_dec (raw_leg_of ppc k0 r0 x0) (mb_phase mbf0)) as [Eeq | Hne0].
        - destruct (H2 Eeq) as [H20 H2s]; destruct (mb_phase mbf0) as [|p']; [rewrite (H20 eq_refl) in Hown; discriminate | rewrite (proj1 (proj2 (H2s p' eq_refl))) in Hown; discriminate].
        - assert (Hleg_s : raw_leg_of ppc k0 r0 x0 = S (mb_phase mbf0)).
          { destruct (Q6 k0 r0 Hk0 Hr0) as (mbf1 & Embf1 & _ & _ & _ & _ & _ & _ & Fra_le & Fra_hi & Fob_le & Fob_hi & Fpb_b0 & _);
            rewrite Embf0 in Embf1; injection Embf1 as <-; unfold raw_leg_of in *.
            destruct (x0 =? tr_rawA_loc tp r0); [lia|]; case_eq (tr_clustered tp); intros Hcl; rewrite Hcl in Hne0;
              [destruct (x0 =? tr_rawB_of_loc tp k0 r0); [lia | destruct (Fpb_b0 Hcl); lia] | lia]. }
          rewrite (proj1 (H1 Hleg_s)) in Hown; injection Hown as Em _; exact (tr_mfull_neq_mempty k0 r0 k_m r Hr0 Hr Em). }
      assert (Hsl_op : forall k0 c0 s1 (isB : bool), k0 < NC -> c0 < 2 -> s1 < OP ->
        let ls := if isB then tr_opB_loc tp c0 s1 else tr_opA_loc tp c0 s1 in
        es_slots st2 (tr_slot tp k0 ls) = es_slots st (tr_slot tp k0 ls)).
      { intros k0 c0 s1 isB Hk0 Hc0 Hs1' ls; apply Hsl_noop; intros p0 Hown.
        destruct (Q9 k0 c0 s1 isB Hk0 Hc0 Hs1') as (A1 & _); fold ls in A1; rewrite Hown in A1; exact A1. }
      assert (Hsl_vote : forall k0 c0 p_par (isB : bool), k0 < NC -> c0 < 2 -> p_par < 2 ->
        let ls := if isB then tr_voteB_loc tp c0 p_par else tr_voteA_loc tp c0 p_par in
        es_slots st2 (tr_slot tp k0 ls) = es_slots st (tr_slot tp k0 ls)).
      { intros k0 c0 p_par isB Hk0 Hc0 Hpp ls; apply Hsl_noop; intros p0 Hown.
        pose proof (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp) as Q10'; cbv zeta in Q10'; fold ls in Q10'.
        destruct (vote_gen (cpc k0 c0) p_par isB) as [|t']; [rewrite Q10' in Hown; discriminate | destruct Q10' as (stmp & rds & Esl & _); rewrite Esl in Hown; discriminate]. }
      assert (Hsl_bulk : forall k0 c0, k0 < NC -> c0 < 2 -> es_slots st2 (tr_bulk_slot tp k0 c0) = es_slots st (tr_bulk_slot tp k0 c0)).
      { intros k0 c0 Hk0 Hc0; apply Hsl_noop; intros p0 Hown.
        destruct (Q12 k0 c0 Hk0 Hc0) as (_ & _ & _ & _ & _ & _ & _ & C8).
        destruct (cons_bulk_stage (cpc k0 c0)) as [|[|[|[|?]]]].
        - destruct C8 as [_ [[_ [Ho _]] | [_ [Ho _]]]]; rewrite Ho in Hown; discriminate.
        - destruct C8 as (_ & _ & Ho & _); rewrite Ho in Hown; discriminate.
        - destruct C8 as (_ & _ & Ho & _); rewrite Ho in Hown; discriminate.
        - destruct C8 as (_ & _ & Ho & _); rewrite Ho in Hown; discriminate.
        - destruct C8 as (_ & _ & Ho & _); rewrite Ho in Hown; discriminate. }
      (* Universal env_r writer bound for any raw slot *)
      assert (Hraw_wr_env : forall k0 r0 x0 e0, k0 < NC -> r0 < SR -> In x0 (tr_raw_stage_slots tp r0) ->
        sl_writer (es_slots st (tr_slot tp k0 x0)) = Some (env_r, e0) -> e0 <= rs_vc (es_roles st env_r) env_r).
      { intros k0 r0 x0 e0 Hk0 Hr0 Hx0 Ewr0.
        destruct (Q6 k0 r0 Hk0 Hr0) as (mbf0 & Embf0 & _ & _ & _ & _ & _ & _ & Fra_le & Fra_hi & Fob_le & Fob_hi & Fpb_b0 & _).
        destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [_ Hq8]; destruct (Hq8 mbf0 Embf0) as [H1 H2].
        destruct (Nat.eq_dec (raw_leg_of ppc k0 r0 x0) (mb_phase mbf0)) as [Eeq | Hne0].
        - destruct (H2 Eeq) as [H20 H2s]; destruct (mb_phase mbf0) as [|p'];
            [rewrite (H20 eq_refl) in Ewr0; discriminate
            |destruct (H2s p' eq_refl) as (_ & _ & (e1 & Ew1 & He1 & _) & _); rewrite Ewr0 in Ew1; injection Ew1 as <-; exact He1].
        - assert (Hleg_s : raw_leg_of ppc k0 r0 x0 = S (mb_phase mbf0)).
          { unfold raw_leg_of in *; destruct (x0 =? tr_rawA_loc tp r0); [lia|]; case_eq (tr_clustered tp); intros Hcl; rewrite Hcl in Hne0;
              [destruct (x0 =? tr_rawB_of_loc tp k0 r0); [lia | destruct (Fpb_b0 Hcl); lia] | lia]. }
          exact (proj2 (proj2 (H1 Hleg_s)) e0 Ewr0). }
      (* Key lemmas for completed_vc domination of all raw slots at phase S q *)
      assert (Hcvc_domL : forall c0, c0 < 2 ->
        forall mbf0, es_mbars st (tr_mfull tp k_m r) = Some mbf0 -> mb_phase mbf0 = S q ->
        forall x0, In x0 (tr_raw_stage_slots tp r) ->
          raw_slot_vc_dom completed_vc (es_slots st (tr_slot tp k_m x0)) (tr_role k_m c0) env_r).
      { intros c0 Hc0 mbf0 Embf0 Hphf x0 Hx0.
        assert (Hbase : raw_slot_vc_dom (mb_phase_vc mb1) (es_slots st (tr_slot tp k_m x0)) (tr_role k_m c0) env_r).
        { destruct (Nat.eq_dec (tr_role k_m c0) rid) as [Eeq | Hne_r].
          - assert (Ekc : k_m = k /\ c0 = c) by (clear - Hc Hc0 Eeq; unfold rid, tr_role, tr_n_roles_cta in *; lia); destruct Ekc as [Ek0 ->].
            rewrite Ek0 in Embf0 |- *; eapply raw_slot_vc_dom_mono; [intros q0; unfold mb1; cbn [mb_phase_vc]; apply vc_join_ge_r | exact (Hdom_kc mbf0 Embf0 Hphf x0 Hx0)].
          - assert (Harr0 : c_arrL (cpc k_m c0) r = S q).
            { assert (Hal_c0 : c_arrL (cpc' k_m c0) r = S q) by (destruct c0 as [|[|?]]; [exact Hal0 | exact Hal1 | lia]).
              unfold cpc' in Hal_c0; destruct (Nat.eqb_spec k_m k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb] in Hal_c0; [exfalso; exact (Hne_r eq_refl) | exact Hal_c0 | exact Hal_c0 | exact Hal_c0]. }
            eapply raw_slot_vc_dom_mono; [intros q0; unfold mb1; cbn [mb_phase_vc]; apply vc_join_ge_l | rewrite <- Hpe_q in Harr0, Hphf; exact (EdomL c0 Hc0 Harr0 mbf0 Embf0 Hphf x0 Hx0)]. }
        destruct Hbase as [_ Hdr]; split.
        - intros e0 Ewr0; unfold completed_vc, vc_set; rewrite He_env, Nat.eqb_refl; unfold env_epoch, env_rs; rewrite He_env; pose proof (Hraw_wr_env k_m r x0 e0 Hkm Hr Hx0 Ewr0); lia.
        - intros e0 Hin0; unfold completed_vc, vc_set; rewrite He_env; rewrite (proj2 (Nat.eqb_neq (tr_role k_m c0) env_r) ltac:(clear - Hkm Hc0; unfold env_r, tr_role, tr_n_roles_cta; lia)); exact (Hdr e0 Hin0). }
      assert (Hcvc_domR : tr_clustered tp = true -> forall c0, c0 < 2 ->
        forall mbf0, es_mbars st (tr_mfull tp (1 - k_m) r) = Some mbf0 -> mb_phase mbf0 = S q ->
        forall x0, In x0 (tr_raw_stage_slots tp r) ->
          raw_slot_vc_dom completed_vc (es_slots st (tr_slot tp (1 - k_m) x0)) (tr_role (1 - k_m) c0) env_r).
      { intros Hcl c0 Hc0 mbf0 Embf0 Hphf x0 Hx0.
        assert (Hk1 : 1 - k_m < NC) by (clear - Hkm Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia).
        assert (Hbase : raw_slot_vc_dom (mb_phase_vc mb1) (es_slots st (tr_slot tp (1 - k_m) x0)) (tr_role (1 - k_m) c0) env_r).
        { destruct (Nat.eq_dec (tr_role (1 - k_m) c0) rid) as [Eeq | Hne_r].
          - assert (Ekc : 1 - k_m = k /\ c0 = c) by (clear - Hc Hc0 Eeq; unfold rid, tr_role, tr_n_roles_cta in *; lia); destruct Ekc as [Ek1 ->].
            rewrite Ek1 in Embf0 |- *; eapply raw_slot_vc_dom_mono; [intros q0; unfold mb1; cbn [mb_phase_vc]; apply vc_join_ge_r | exact (Hdom_kc mbf0 Embf0 Hphf x0 Hx0)].
          - assert (Harr0 : c_arrR (cpc (1 - k_m) c0) r = S q).
            { destruct (Har_all Hcl) as [Hr0 Hr1]; assert (Har_c0 : c_arrR (cpc' (1 - k_m) c0) r = S q) by (destruct c0 as [|[|?]]; [exact Hr0 | exact Hr1 | lia]).
              unfold cpc' in Har_c0; destruct (Nat.eqb_spec (1 - k_m) k) as [Ek1|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb] in Har_c0; [exfalso; apply Hne_r; unfold rid; rewrite Ek1; reflexivity | exact Har_c0 | exact Har_c0 | exact Har_c0]. }
            eapply raw_slot_vc_dom_mono; [intros q0; unfold mb1; cbn [mb_phase_vc]; apply vc_join_ge_l | rewrite <- Hpe_q in Harr0, Hphf; exact (EdomR Hcl c0 Hc0 Harr0 mbf0 Embf0 Hphf x0 Hx0)]. }
        destruct Hbase as [_ Hdr]; split.
        - intros e0 Ewr0; unfold completed_vc, vc_set; rewrite He_env, Nat.eqb_refl; unfold env_epoch, env_rs; rewrite He_env; pose proof (Hraw_wr_env (1 - k_m) r x0 e0 Hk1 Hr Hx0 Ewr0); lia.
        - intros e0 Hin0; unfold completed_vc, vc_set; rewrite He_env; rewrite (proj2 (Nat.eqb_neq (tr_role (1 - k_m) c0) env_r) ltac:(clear - Hk1 Hc0; unfold env_r, tr_role, tr_n_roles_cta; lia)); exact (Hdr e0 Hin0). }
      assert (Emb_st2 : forall m0, es_mbars st2 m0 = if m0 =? tr_mempty tp k_m r then Some mb2 else es_mbars st m0).
      { intros m0; rewrite Mmb; unfold st_m; cbn [es_mbars upd_mbar]; reflexivity. }
      clearbody st2.
      exists ppc, cpc', 1; constructor;
        try (rewrite Mn; exact (ti_n_roles _ _ _ _ _ Hinv)); try (rewrite Ms; exact (ti_n_slots _ _ _ _ _ Hinv));
        try (rewrite Mth; exact (ti_threads _ _ _ _ _ Hinv)); try exact (ti_ppc_wf _ _ _ _ _ Hinv);
        try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
      + intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq (tr_prod k0) rid) ltac:(clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
      + intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [->|Hnek]; destruct (Nat.eqb_spec c0 c) as [->|Hnec]; cbn;
          [rewrite Nat.eqb_refl; symmetry; exact Hacts'
          |rewrite (proj2 (Nat.eqb_neq (tr_role k c0) rid) ltac:(clear - Hc Hc0 Hnec; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k c0 Hk0 Hc0)
          |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c Hk0 Hc0)
          |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
      + intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 rid) ltac:(clear - Hrid_lt Hr0; lia)); exact (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn;
          [split_and; [exact Ht | exact Hck | destruct is_remote; [exact I | case_eq (tr_clustered tp); intros Hcl; [reflexivity | exact I]]]
          |exact (ti_cpc_wf _ _ _ _ _ Hinv k c0 Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
      + intros _; rewrite Mba, Msyn, Munf; split_and; try exact Q1; try exact Q13.
        * intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [destruct is_remote; [|case (tr_clustered tp)]; (split; [reflexivity | discriminate]) | exact (Q2 k c0 Hk0 Hc0) | exact (Q2 k0 c Hk0 Hc0) | exact (Q2 k0 c0 Hk0 Hc0)].
        * intros k0 Hk0; assert (Hb1 : forall c0, bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0))
            by (intro c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [exact S1 | reflexivity | reflexivity | reflexivity]);
          rewrite !Hb1; exact (Q3 k0 Hk0).
        * intros m0 Hm0; rewrite Emb_st2; rewrite (proj2 (Nat.eqb_neq m0 (tr_mempty tp k_m r)) (proj2 (Hm0 k_m r Hkm Hr))); exact (Q4 m0 Hm0).
        * (* Empty mbarriers *)
          intros k0 r0 Hk0 Hr0; rewrite Emb_st2.
          destruct (Nat.eqb_spec (tr_mempty tp k0 r0) (tr_mempty tp k_m r)) as [Em_eq | Em_ne].
          -- apply tr_mempty_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [-> ->].
             exists mb2; split; [reflexivity | unfold mb2, mb1; cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs]; rewrite Hpe_q; split_and; try assumption; try reflexivity].
             ++ intros q0 Hq0; rewrite Hro_user by exact Hq0; exact (Evis q0 Hq0).
             ++ intros c0 Hc0; assert (Hal_c0 : c_arrL (cpc' k_m c0) r = S q) by (destruct c0 as [|[|?]]; [exact Hal0 | exact Hal1 | lia]); split_and; [lia | lia|].
                intro Hcl; destruct (Har_all Hcl) as [Har0 Har1]; assert (Har_c0 : c_arrR (cpc' (1 - k_m) c0) r = S q) by (destruct c0 as [|[|?]]; [exact Har0 | exact Har1 | lia]); lia.
             ++ rewrite Hal0, Hal1; case_eq (tr_clustered tp); intros Hcl; [destruct (Har_all Hcl) as [-> ->] |]; lia.
             ++ unfold tr_empty_arrivals; case (tr_clustered tp); lia.
             ++ clear - Est_le Hpe_q; lia.
             ++ intros p' Hp'; unfold completed_vcs', mb1; cbn [mb_phase mb_completed_vcs]; rewrite Hpe_q; destruct (Nat.eqb_spec p' q) as [->|]; [exists completed_vc; reflexivity | apply Ecvcs; lia].
             ++ intros c0 Hc0 HarrL; assert (Hal_c0 : c_arrL (cpc' k_m c0) r = S q) by (destruct c0 as [|[|?]]; [exact Hal0 | exact Hal1 | lia]); lia.
             ++ intros Hcl c0 Hc0 HarrR; destruct (Har_all Hcl) as [Har0 Har1]; assert (Har_c0 : c_arrR (cpc' (1 - k_m) c0) r = S q) by (destruct c0 as [|[|?]]; [exact Har0 | exact Har1 | lia]); lia.
             ++ intros p' cvc0 Hp' Hcvc0; unfold completed_vcs', mb1 in Hcvc0; cbn [mb_phase mb_completed_vcs] in Hcvc0; rewrite Hpe_q in Hcvc0.
                destruct (Nat.eqb_spec p' q) as [->|Hnep].
                ** injection Hcvc0 as <-; split_and.
                   --- intros Hst0 _; clear - Hst0 Est_le Hpe_q; lia.
                   --- intros c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Emb_st2, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k_m r k_m r Hr Hr)) in Embf0; rewrite (Hsl_raw k_m r x0 Hkm Hr Hx0); exact (Hcvc_domL c0 Hc0 mbf0 Embf0 Hphf x0 Hx0).
                   --- intros Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; assert (Hk1 : 1 - k_m < NC) by (clear - Hkm Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia);
                       rewrite Emb_st2, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty (1 - k_m) r k_m r Hr Hr)) in Embf0; rewrite (Hsl_raw (1 - k_m) r x0 Hk1 Hr Hx0); exact (Hcvc_domR Hcl c0 Hc0 mbf0 Embf0 Hphf x0 Hx0).
                ** assert (Hp'_lt : p' < mb_phase mbe) by lia; destruct (EdomC p' cvc0 Hp'_lt Hcvc0) as (A1 & A2 & A3); split_and.
                   --- intros _ Hsp; clear - Hsp Hnep; lia.
                   --- intros c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Emb_st2, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k_m r k_m r Hr Hr)) in Embf0; rewrite (Hsl_raw k_m r x0 Hkm Hr Hx0).
                       assert (Hfen0 : c_fenced (cpc k_m c0) r = S p') by (unfold cpc' in Hfen; destruct (Nat.eqb_spec k_m k) as [Ek|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb] in Hfen; [rewrite (proj1 (proj2 (S2 r))) in Hfen; rewrite Ek; exact Hfen | exact Hfen | exact Hfen | exact Hfen]).
                       exact (A2 c0 Hc0 Hfen0 mbf0 Embf0 Hphf x0 Hx0).
                   --- intros Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; assert (Hk1 : 1 - k_m < NC) by (clear - Hkm Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia);
                       rewrite Emb_st2, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty (1 - k_m) r k_m r Hr Hr)) in Embf0; rewrite (Hsl_raw (1 - k_m) r x0 Hk1 Hr Hx0).
                       assert (Hfen0 : c_fenced (cpc (1 - k_m) c0) r = S p') by (unfold cpc' in Hfen; destruct (Nat.eqb_spec (1 - k_m) k) as [Ek1|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb] in Hfen; [rewrite (proj1 (proj2 (S2 r))) in Hfen; rewrite Ek1; exact Hfen | exact Hfen | exact Hfen | exact Hfen]).
                       exact (A3 Hcl c0 Hc0 Hfen0 mbf0 Embf0 Hphf x0 Hx0).
          -- assert (Hne_kr : k0 <> k_m \/ r0 <> r) by (destruct (Nat.eq_dec k0 k_m) as [->|]; [right; intro Hr'; subst; exact (Em_ne eq_refl) | left; assumption]).
             destruct (Hother_arr k0 r0 Hk0 Hr0 Hne_kr) as [HoL HoR].
             destruct (Q5 k0 r0 Hk0 Hr0) as (mbe0 & Embe0 & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
             exists mbe0; split; [exact Embe0 | cbv zeta; split_and; try assumption].
             ++ intros q0 Hq0; rewrite Hro_user by exact Hq0; exact (E6 q0 Hq0).
             ++ intros c0 Hc0; rewrite (HoL c0 Hc0); destruct (E7 c0 Hc0) as (B1 & B2 & B3); split_and; [exact B1 | exact B2 | intro Hcl; rewrite (HoR Hcl c0 Hc0); exact (B3 Hcl)].
             ++ rewrite (HoL 0 ltac:(lia)), (HoL 1 ltac:(lia)); case_eq (tr_clustered tp); intros Hcl; rewrite Hcl in E8; [rewrite (HoR Hcl 0 ltac:(lia)), (HoR Hcl 1 ltac:(lia))|]; exact E8.
             ++ intros c0 Hc0 HarrL mbf0 Embf0 Hphf x0 Hx0; rewrite Emb_st2, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k0 r0 k_m r Hr0 Hr)) in Embf0; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0); rewrite (HoL c0 Hc0) in HarrL; exact (E13 c0 Hc0 HarrL mbf0 Embf0 Hphf x0 Hx0).
             ++ intros Hcl c0 Hc0 HarrR mbf0 Embf0 Hphf x0 Hx0; assert (Hk1 : 1 - k0 < NC) by (clear - Hk0 Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia);
                rewrite Emb_st2, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty (1 - k0) r0 k_m r Hr0 Hr)) in Embf0; rewrite (Hsl_raw (1 - k0) r0 x0 Hk1 Hr0 Hx0); rewrite (HoR Hcl c0 Hc0) in HarrR; exact (E14 Hcl c0 Hc0 HarrR mbf0 Embf0 Hphf x0 Hx0).
             ++ intros p' cvc0 Hp' Hcvc0; destruct (E15 p' cvc0 Hp' Hcvc0) as (A1 & A2 & A3); split_and.
                ** intros Hst0 Hsp q0; rewrite Hro_user by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact (A1 Hst0 Hsp q0).
                ** intros c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Emb_st2, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k0 r0 k_m r Hr0 Hr)) in Embf0; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0).
                   assert (Hfen0 : c_fenced (cpc k0 c0) r0 = S p') by (unfold cpc' in Hfen; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb] in Hfen; [rewrite (proj1 (proj2 (S2 r0))) in Hfen | | |]; exact Hfen).
                   exact (A2 c0 Hc0 Hfen0 mbf0 Embf0 Hphf x0 Hx0).
                ** intros Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; assert (Hk1 : 1 - k0 < NC) by (clear - Hk0 Hcl; unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia);
                   rewrite Emb_st2, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty (1 - k0) r0 k_m r Hr0 Hr)) in Embf0; rewrite (Hsl_raw (1 - k0) r0 x0 Hk1 Hr0 Hx0).
                   assert (Hfen0 : c_fenced (cpc (1 - k0) c0) r0 = S p') by (unfold cpc' in Hfen; destruct (Nat.eqb_spec (1 - k0) k) as [Ek1|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb] in Hfen; [rewrite (proj1 (proj2 (S2 r0))) in Hfen; rewrite Ek1; exact Hfen | exact Hfen | exact Hfen | exact Hfen]).
                   exact (A3 Hcl c0 Hc0 Hfen0 mbf0 Embf0 Hphf x0 Hx0).
        * (* Full mbarriers *)
          intros k0 r0 Hk0 Hr0; rewrite Emb_st2, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k0 r0 k_m r Hr0 Hr)).
          destruct (Q6 k0 r0 Hk0 Hr0) as (mbf0 & Embf0 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18).
          exists mbf0; split; [exact Embf0 | cbv zeta; split_and; try assumption].
          -- intros q0 Hq0; rewrite Hro_user by exact Hq0; exact (F3 q0 Hq0).
          -- intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite (proj1 (S2 r0)) | | |]; exact (F17 _ Hc0).
        * (* Unfenced *)
          intros q0 s' Hin; destruct (Q7 q0 s' Hin) as (k0 & c0 & r0 & x0 & Hk0 & Hc0 & Hr0 & Eq0 & Es0 & Hx0 & Hrr).
          exists k0, c0, r0, x0; split_and; try assumption.
          unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite (proj2 (proj2 (S2 r0))) | | |]; exact Hrr.
        * (* Raw slots *)
          intros k0 r0 x0 Hk0 Hr0 Hx0; cbv zeta; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0), Emb_st2, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k0 r0 k_m r Hr0 Hr)).
          destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [Hsf Hq8]; split.
          -- unfold slot_store_fenced, role_env; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0), Mn; exact Hsf.
          -- intros mbf0 Embf0; cbv zeta; destruct (Hq8 mbf0 Embf0) as [A1 A2]; split.
             ++ intros Hlc0; destruct (A1 Hlc0) as (B1 & B2 & B3); split_and; [exact B1 | exact B2 | intros e0 He0; rewrite Hro_env; pose proof (B3 e0 He0); lia].
             ++ intro Hlc; destruct (A2 Hlc) as [A2a A2b]; split; [exact A2a|].
                intros p' Ep'; destruct (A2b p' Ep') as (B1 & B2 & (e0 & B3a & B3b & B3c) & B4); split_and; [exact B1 | exact B2 | |].
                ** exists e0; rewrite Hro_env; split_and; [exact B3a | lia | exact B3c].
                ** intros rr re Hin; destruct (B4 rr re Hin) as (c' & Hc' & Err & Hle); exists c'; rewrite Hro_user by (subst; unfold tr_role, tr_n_roles_cta; lia); split_and; assumption.
        * (* Operand slots *)
          intros k0 c0 s1 isB Hk0 Hc0 Hs1' ls s0' sl; unfold sl, s0'; clear sl s0'.
          pose proof (Hsl_op k0 c0 s1 isB Hk0 Hc0 Hs1') as Eslo; cbv zeta in Eslo; fold ls in Eslo; rewrite Eslo.
          destruct (Q9 k0 c0 s1 isB Hk0 Hc0 Hs1') as (A1 & A2 & A3 & A4 & A5 & A6); fold ls in A1, A2, A3, A4, A5, A6.
          assert (Hsame_op : op_just_written (cpc' k0 c0) isB s1 = op_just_written (cpc k0 c0) isB s1 /\
                             op_fenced_since_write (cpc' k0 c0) s1 = op_fenced_since_write (cpc k0 c0) s1 /\
                             c_g_written (cpc' k0 c0) isB = c_g_written (cpc k0 c0) isB)
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [split_and; [apply S6 | apply S7 | apply S8] | repeat split | repeat split | repeat split]).
          rewrite (proj1 Hsame_op), (proj1 (proj2 Hsame_op)), (proj2 (proj2 Hsame_op)); split_and; try exact A3.
          -- eapply owner_eq_wgmma_ext; [intros q0 Hq0; rewrite Hro_user by exact Hq0; reflexivity | exact A1].
          -- intros wr we Hw; destruct (A2 wr we Hw) as [Ewr0 Hle]; rewrite Hro_user by (subst; unfold tr_role, tr_n_roles_cta; lia); split; assumption.
          -- intros Hj; destruct (A4 Hj) as [(we & Ew & Hle) Hp]; split; [exists we; rewrite Hro_user by (unfold tr_role, tr_n_roles_cta; lia); split; assumption | exact Hp].
          -- intros Hj; destruct (A5 Hj) as [Hp Hw]; split; [exact Hp | intros we Ew; destruct (Hw we Ew) as [Hp2 Hle]; split; [exact Hp2 | intros c' Hc'; rewrite Hro_user by (unfold tr_role, tr_n_roles_cta; lia); exact (Hle c' Hc')]].
          -- intros rr re Hin; destruct (A6 rr re Hin) as (c' & Hc' & Err & Hle & Hdisj); exists c'; rewrite Hro_user by (subst; unfold tr_role, tr_n_roles_cta; lia); split_and; [exact Hc' | exact Err | exact Hle|].
             assert (Hq_same : cons_wgmma_queued (cpc' k0 c') = cons_wgmma_queued (cpc k0 c') /\ op_just_retired (cpc' k0 c') s1 = op_just_retired (cpc k0 c') s1)
               by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn [andb]; [split; [exact S3 | apply S5] | split; reflexivity | split; reflexivity | split; reflexivity]).
             rewrite (proj1 Hq_same), (proj2 Hq_same); destruct Hdisj as [H1 | [H2 | H3]]; [left; exact H1 | right; left; exact H2 | right; right; intros c2 Hc2; rewrite Hro_user by (unfold tr_role, tr_n_roles_cta; lia); exact (H3 c2 Hc2)].
        * (* Vote slots *)
          intros k0 c0 p_par isB Hk0 Hc0 Hpp ls sl; unfold sl; clear sl.
          pose proof (Hsl_vote k0 c0 p_par isB Hk0 Hc0 Hpp) as Eslv; cbv zeta in Eslv; fold ls in Eslv; rewrite Eslv.
          pose proof (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp) as Q10'; cbv zeta in Q10'; fold ls in Q10'.
          assert (Hvg : vote_gen (cpc' k0 c0) p_par isB = vote_gen (cpc k0 c0) p_par isB)
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [apply S9 | reflexivity | reflexivity | reflexivity]).
          rewrite Hvg; destruct (vote_gen (cpc k0 c0) p_par isB) as [|t']; [exact Q10'|].
          destruct Q10' as (stmp & rds & Esl & Hstmp & Hpre & Hrds); exists stmp, rds; split_and; [exact Esl | exact Hstmp | |].
          -- intros Hpb; apply Hpre; unfold cpc' in Hpb; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb] in Hpb; [rewrite S10 in Hpb | | |]; exact Hpb.
          -- intros rr rsmp Hin; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite S1 | | |]; exact (Hrds rr rsmp Hin).
        * (* Producer queues *)
          intros k0 Hk0; cbv zeta; rewrite Hro_user by (unfold tr_prod, tr_role, tr_n_roles_cta; lia); exact (Q11 k0 Hk0).
        * (* Consumer queues & bulk *)
          intros k0 c0 Hk0 Hc0; cbv zeta; rewrite (Hsl_bulk k0 c0 Hk0 Hc0), Hro_user by (unfold tr_role, tr_n_roles_cta; lia).
          destruct (Q12 k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
          unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb];
            [rewrite S3, S4, S11; split_and; try assumption | split_and; try assumption | split_and; try assumption | split_and; try assumption].
          -- intros t0 ck0 sub0 Hpc0; unfold pc' in Hpc0; injection Hpc0 as <- <- <-;
               pose proof (C3 t ck _ Epc) as C3'; destruct is_remote; [|case (tr_clustered tp)];
               intros mbf0 cvc0 Embf0 Hcvc0 q0; fold g r in Embf0; rewrite Emb_st2, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k r k_m r Hr Hr)) in Embf0; exact (C3' mbf0 cvc0 Embf0 Hcvc0 q0).
          -- intros t0 ck0 rem0 Hpc0; unfold pc' in Hpc0; destruct is_remote; [discriminate | case_eq (tr_clustered tp); intros Hcl; rewrite Hcl in Hpc0; discriminate].
          -- intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Emb_st2, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k r0 k_m r Hr0 Hr)) in Embf0; rewrite (Hsl_raw k r0 x0 Hk Hr0 Hx0); rewrite (proj1 (proj2 (S2 r0))) in Hfen; exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
          -- intros t0 ck0 sub0 Hpc0; destruct sub0; try exact I; intros mbf0 cvc0 Embf0 Hcvc0 q0;
               rewrite Emb_st2, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k _ k_m r ltac:(apply Nat.mod_upper_bound; pose proof (tr_HSR tp Hwf); unfold SR; lia) Hr)) in Embf0;
               exact (C3 t0 ck0 _ Hpc0 mbf0 cvc0 Embf0 Hcvc0 q0).
          -- intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Emb_st2, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k r0 k_m r Hr0 Hr)) in Embf0; rewrite (Hsl_raw k r0 x0 Hk Hr0 Hx0); exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
          -- intros t0 ck0 sub0 Hpc0; destruct sub0; try exact I; intros mbf0 cvc0 Embf0 Hcvc0 q0;
               rewrite Emb_st2, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k0 _ k_m r ltac:(apply Nat.mod_upper_bound; pose proof (tr_HSR tp Hwf); unfold SR; lia) Hr)) in Embf0;
               exact (C3 t0 ck0 _ Hpc0 mbf0 cvc0 Embf0 Hcvc0 q0).
          -- intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Emb_st2, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k0 r0 k_m r Hr0 Hr)) in Embf0; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0); exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
          -- intros t0 ck0 sub0 Hpc0; destruct sub0; try exact I; intros mbf0 cvc0 Embf0 Hcvc0 q0;
               rewrite Emb_st2, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k0 _ k_m r ltac:(apply Nat.mod_upper_bound; pose proof (tr_HSR tp Hwf); unfold SR; lia) Hr)) in Embf0;
               exact (C3 t0 ck0 _ Hpc0 mbf0 cvc0 Embf0 Hcvc0 q0).
          -- intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Emb_st2, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k0 r0 k_m r Hr0 Hr)) in Embf0; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0); exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
    - (* Case 2: mempty does NOT complete! Only es_mbars (tr_mempty tp k_m r) changes to mb1. *)
      set (st1 := upd_mbar st (tr_mempty tp k_m r) mb1).
      assert (Emb_st1 : forall m0, es_mbars st1 m0 = if m0 =? tr_mempty tp k_m r then Some mb1 else es_mbars st m0)
        by (intro m0; unfold st1; cbn [es_mbars upd_mbar]; reflexivity).
      assert (Hmeta1 : es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
                       es_role_threads st1 = es_role_threads st /\ es_roles st1 = es_roles st /\
                       es_slots st1 = es_slots st /\ es_bars st1 = es_bars st /\
                       es_syncs st1 = es_syncs st /\ es_unfenced st1 = es_unfenced st)
        by (unfold st1; repeat split).
      destruct Hmeta1 as (Mn & Ms & Mth & Mro & Msl & Mba & Msyn & Munf).
      clearbody st1.
      exists ppc, cpc', 1; constructor;
        try (rewrite Mn; exact (ti_n_roles _ _ _ _ _ Hinv)); try (rewrite Ms; exact (ti_n_slots _ _ _ _ _ Hinv));
        try (rewrite Mth; exact (ti_threads _ _ _ _ _ Hinv)); try exact (ti_ppc_wf _ _ _ _ _ Hinv);
        try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
      + intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq (tr_prod k0) rid) ltac:(clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
      + intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [->|Hnek]; destruct (Nat.eqb_spec c0 c) as [->|Hnec]; cbn;
          [rewrite Nat.eqb_refl; symmetry; exact Hacts'
          |rewrite (proj2 (Nat.eqb_neq (tr_role k c0) rid) ltac:(clear - Hc Hc0 Hnec; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k c0 Hk0 Hc0)
          |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c Hk0 Hc0)
          |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
      + intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 rid) ltac:(clear - Hrid_lt Hr0; lia)); exact (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn;
          [split_and; [exact Ht | exact Hck | destruct is_remote; [exact I | case_eq (tr_clustered tp); intros Hcl; [reflexivity | exact I]]]
          |exact (ti_cpc_wf _ _ _ _ _ Hinv k c0 Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
      + intros _; rewrite Mro, Msl, Mba, Msyn, Munf; split_and; try exact Q1; try exact Q11; try exact Q13.
        * intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [destruct is_remote; [|case (tr_clustered tp)]; (split; [reflexivity | discriminate]) | exact (Q2 k c0 Hk0 Hc0) | exact (Q2 k0 c Hk0 Hc0) | exact (Q2 k0 c0 Hk0 Hc0)].
        * intros k0 Hk0; assert (Hb1 : forall c0, bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0))
            by (intro c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [exact S1 | reflexivity | reflexivity | reflexivity]);
          rewrite !Hb1; exact (Q3 k0 Hk0).
        * intros m0 Hm0; rewrite Emb_st1; rewrite (proj2 (Nat.eqb_neq m0 (tr_mempty tp k_m r)) (proj2 (Hm0 k_m r Hkm Hr))); exact (Q4 m0 Hm0).
        * (* Empty mbarriers *)
          intros k0 r0 Hk0 Hr0; rewrite Emb_st1.
          destruct (Nat.eqb_spec (tr_mempty tp k0 r0) (tr_mempty tp k_m r)) as [Em_eq | Em_ne].
          -- apply tr_mempty_inj in Em_eq; [|exact Hr0 | exact Hr]; destruct Em_eq as [-> ->].
             exists mb1; split; [reflexivity | unfold mb1; cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs]; rewrite Hpe_q; split_and; try assumption].
             ++ intros c0 Hc0; destruct (Earrb c0 Hc0) as (B1 & B2 & B3); rewrite Hpe_q in B1, B2, B3; split_and.
                ** unfold cpc'; destruct (Nat.eqb_spec k_m k) as [Ek|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; try lia; rewrite (HarrL_pc' r Hr); destruct is_remote; cbn [negb andb]; [rewrite <- Ek; lia | rewrite Nat.eqb_refl; lia].
                ** unfold cpc'; destruct (Nat.eqb_spec k_m k) as [Ek|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; try lia; rewrite (HarrL_pc' r Hr); destruct is_remote; cbn [negb andb]; [rewrite <- Ek; lia | rewrite Nat.eqb_refl; lia].
                ** intro Hcl; destruct (B3 Hcl) as [B3a B3b]; unfold cpc'; destruct (Nat.eqb_spec (1 - k_m) k) as [Ek1|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; try lia; rewrite (HarrR_pc' Hcl r Hr); destruct is_remote; cbn [andb]; [rewrite Nat.eqb_refl; lia | rewrite <- Ek1; lia].
             ++ clear - Harr_le' Hncomp; lia.
             ++ clear - Est_le Hpe_q; lia.
             ++ rewrite <- Hpe_q; exact Ecvcs.
             ++ exact I.
             ++ intros c0 Hc0 HarrL mbf0 Embf0 Hphf x0 Hx0; rewrite Emb_st1, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k_m r k_m r Hr Hr)) in Embf0.
                destruct (Nat.eq_dec (tr_role k_m c0) rid) as [Eeq | Hne_r].
                ** assert (Ekc : k_m = k /\ c0 = c) by (clear - Hc Hc0 Eeq; unfold rid, tr_role, tr_n_roles_cta in *; lia); destruct Ekc as [Ek0 ->].
                   rewrite Ek0 in Embf0 |- *; eapply raw_slot_vc_dom_mono; [intros q0; apply vc_join_ge_r | exact (Hdom_kc mbf0 Embf0 Hphf x0 Hx0)].
                ** assert (Harr0 : c_arrL (cpc k_m c0) r = S q) by (unfold cpc' in HarrL; destruct (Nat.eqb_spec k_m k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb] in HarrL; [exfalso; exact (Hne_r eq_refl) | exact HarrL | exact HarrL | exact HarrL]).
                   eapply raw_slot_vc_dom_mono; [intros q0; apply vc_join_ge_l | rewrite <- Hpe_q in Harr0, Hphf; exact (EdomL c0 Hc0 Harr0 mbf0 Embf0 Hphf x0 Hx0)].
             ++ intros Hcl c0 Hc0 HarrR mbf0 Embf0 Hphf x0 Hx0; rewrite Emb_st1, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty (1 - k_m) r k_m r Hr Hr)) in Embf0.
                destruct (Nat.eq_dec (tr_role (1 - k_m) c0) rid) as [Eeq | Hne_r].
                ** assert (Ekc : 1 - k_m = k /\ c0 = c) by (clear - Hc Hc0 Eeq; unfold rid, tr_role, tr_n_roles_cta in *; lia); destruct Ekc as [Ek1 ->].
                   rewrite Ek1 in Embf0 |- *; eapply raw_slot_vc_dom_mono; [intros q0; apply vc_join_ge_r | exact (Hdom_kc mbf0 Embf0 Hphf x0 Hx0)].
                ** assert (Harr0 : c_arrR (cpc (1 - k_m) c0) r = S q) by (unfold cpc' in HarrR; destruct (Nat.eqb_spec (1 - k_m) k) as [Ek1|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb] in HarrR; [exfalso; apply Hne_r; unfold rid; rewrite Ek1; reflexivity | exact HarrR | exact HarrR | exact HarrR]).
                   eapply raw_slot_vc_dom_mono; [intros q0; apply vc_join_ge_l | rewrite <- Hpe_q in Harr0, Hphf; exact (EdomR Hcl c0 Hc0 Harr0 mbf0 Embf0 Hphf x0 Hx0)].
             ++ intros p' cvc0 Hp' Hcvc0; rewrite <- Hpe_q in Hp'; destruct (EdomC p' cvc0 Hp' Hcvc0) as (A1 & A2 & A3); split_and.
                ** rewrite <- Hpe_q; exact A1.
                ** intros c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Emb_st1, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k_m r k_m r Hr Hr)) in Embf0.
                   assert (Hfen0 : c_fenced (cpc k_m c0) r = S p') by (unfold cpc' in Hfen; destruct (Nat.eqb_spec k_m k) as [Ek|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb] in Hfen; [rewrite (proj1 (proj2 (S2 r))) in Hfen; rewrite Ek; exact Hfen | exact Hfen | exact Hfen | exact Hfen]).
                   exact (A2 c0 Hc0 Hfen0 mbf0 Embf0 Hphf x0 Hx0).
                ** intros Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Emb_st1, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty (1 - k_m) r k_m r Hr Hr)) in Embf0.
                   assert (Hfen0 : c_fenced (cpc (1 - k_m) c0) r = S p') by (unfold cpc' in Hfen; destruct (Nat.eqb_spec (1 - k_m) k) as [Ek1|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb] in Hfen; [rewrite (proj1 (proj2 (S2 r))) in Hfen; rewrite Ek1; exact Hfen | exact Hfen | exact Hfen | exact Hfen]).
                   exact (A3 Hcl c0 Hc0 Hfen0 mbf0 Embf0 Hphf x0 Hx0).
          -- assert (Hne_kr : k0 <> k_m \/ r0 <> r) by (destruct (Nat.eq_dec k0 k_m) as [->|]; [right; intro Hr'; subst; exact (Em_ne eq_refl) | left; assumption]).
             destruct (Hother_arr k0 r0 Hk0 Hr0 Hne_kr) as [HoL HoR].
             destruct (Q5 k0 r0 Hk0 Hr0) as (mbe0 & Embe0 & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
             exists mbe0; split; [exact Embe0 | cbv zeta; split_and; try assumption].
             ++ intros c0 Hc0; rewrite (HoL c0 Hc0); destruct (E7 c0 Hc0) as (B1 & B2 & B3); split_and; [exact B1 | exact B2 | intro Hcl; rewrite (HoR Hcl c0 Hc0); exact (B3 Hcl)].
             ++ rewrite (HoL 0 ltac:(lia)), (HoL 1 ltac:(lia)); case_eq (tr_clustered tp); intros Hcl; rewrite Hcl in E8; [rewrite (HoR Hcl 0 ltac:(lia)), (HoR Hcl 1 ltac:(lia))|]; exact E8.
             ++ intros c0 Hc0 HarrL mbf0 Embf0 Hphf x0 Hx0; rewrite Emb_st1, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k0 r0 k_m r Hr0 Hr)) in Embf0; rewrite (HoL c0 Hc0) in HarrL; exact (E13 c0 Hc0 HarrL mbf0 Embf0 Hphf x0 Hx0).
             ++ intros Hcl c0 Hc0 HarrR mbf0 Embf0 Hphf x0 Hx0; rewrite Emb_st1, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty (1 - k0) r0 k_m r Hr0 Hr)) in Embf0; rewrite (HoR Hcl c0 Hc0) in HarrR; exact (E14 Hcl c0 Hc0 HarrR mbf0 Embf0 Hphf x0 Hx0).
             ++ intros p' cvc0 Hp' Hcvc0; destruct (E15 p' cvc0 Hp' Hcvc0) as (A1 & A2 & A3); split_and; [exact A1 | |].
                ** intros c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Emb_st1, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k0 r0 k_m r Hr0 Hr)) in Embf0.
                   assert (Hfen0 : c_fenced (cpc k0 c0) r0 = S p') by (unfold cpc' in Hfen; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb] in Hfen; [rewrite (proj1 (proj2 (S2 r0))) in Hfen | | |]; exact Hfen).
                   exact (A2 c0 Hc0 Hfen0 mbf0 Embf0 Hphf x0 Hx0).
                ** intros Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Emb_st1, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty (1 - k0) r0 k_m r Hr0 Hr)) in Embf0.
                   assert (Hfen0 : c_fenced (cpc (1 - k0) c0) r0 = S p') by (unfold cpc' in Hfen; destruct (Nat.eqb_spec (1 - k0) k) as [Ek1|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb] in Hfen; [rewrite (proj1 (proj2 (S2 r0))) in Hfen; rewrite Ek1; exact Hfen | exact Hfen | exact Hfen | exact Hfen]).
                   exact (A3 Hcl c0 Hc0 Hfen0 mbf0 Embf0 Hphf x0 Hx0).
        * (* Full mbarriers *)
          intros k0 r0 Hk0 Hr0; rewrite Emb_st1, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k0 r0 k_m r Hr0 Hr)).
          destruct (Q6 k0 r0 Hk0 Hr0) as (mbf0 & Embf0 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18).
          exists mbf0; split; [exact Embf0 | cbv zeta; split_and; try assumption].
          intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite (proj1 (S2 r0)) | | |]; exact (F17 _ Hc0).
        * (* Unfenced *)
          intros q0 s' Hin; destruct (Q7 q0 s' Hin) as (k0 & c0 & r0 & x0 & Hk0 & Hc0 & Hr0 & Eq0 & Es0 & Hx0 & Hrr).
          exists k0, c0, r0, x0; split_and; try assumption.
          unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite (proj2 (proj2 (S2 r0))) | | |]; exact Hrr.
        * (* Raw slots *)
          intros k0 r0 x0 Hk0 Hr0 Hx0; cbv zeta; rewrite Emb_st1, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k0 r0 k_m r Hr0 Hr)).
          destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [Hsf Hq8]; split; [unfold slot_store_fenced, role_env; rewrite Msl, Mn; exact Hsf | exact Hq8].
        * (* Operand slots *)
          intros k0 c0 s1 isB Hk0 Hc0 Hs1' ls s0' sl; unfold sl, s0'; clear sl s0'.
          destruct (Q9 k0 c0 s1 isB Hk0 Hc0 Hs1') as (A1 & A2 & A3 & A4 & A5 & A6); fold ls in A1, A2, A3, A4, A5, A6.
          assert (Hsame_op : op_just_written (cpc' k0 c0) isB s1 = op_just_written (cpc k0 c0) isB s1 /\
                             op_fenced_since_write (cpc' k0 c0) s1 = op_fenced_since_write (cpc k0 c0) s1 /\
                             c_g_written (cpc' k0 c0) isB = c_g_written (cpc k0 c0) isB)
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [split_and; [apply S6 | apply S7 | apply S8] | repeat split | repeat split | repeat split]).
          rewrite (proj1 Hsame_op), (proj1 (proj2 Hsame_op)), (proj2 (proj2 Hsame_op)); split_and; try assumption.
          -- eapply owner_eq_wgmma_ext; [intros q0 _; rewrite Mro; reflexivity | exact A1].
          -- intros rr re Hin; destruct (A6 rr re Hin) as (c' & Hc' & Err & Hle & Hdisj); exists c'; split_and; [exact Hc' | exact Err | exact Hle|].
             assert (Hq_same : cons_wgmma_queued (cpc' k0 c') = cons_wgmma_queued (cpc k0 c') /\ op_just_retired (cpc' k0 c') s1 = op_just_retired (cpc k0 c') s1)
               by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn [andb]; [split; [exact S3 | apply S5] | split; reflexivity | split; reflexivity | split; reflexivity]).
             rewrite (proj1 Hq_same), (proj2 Hq_same); exact Hdisj.
        * (* Vote slots *)
          intros k0 c0 p_par isB Hk0 Hc0 Hpp ls sl; unfold sl; clear sl.
          pose proof (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp) as Q10'; cbv zeta in Q10'; fold ls in Q10'.
          assert (Hvg : vote_gen (cpc' k0 c0) p_par isB = vote_gen (cpc k0 c0) p_par isB)
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [apply S9 | reflexivity | reflexivity | reflexivity]).
          rewrite Hvg; destruct (vote_gen (cpc k0 c0) p_par isB) as [|t']; [exact Q10'|].
          destruct Q10' as (stmp & rds & Esl & Hstmp & Hpre & Hrds); exists stmp, rds; split_and; [exact Esl | exact Hstmp | |].
          -- intros Hpb; apply Hpre; unfold cpc' in Hpb; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb] in Hpb; [rewrite S10 in Hpb | | |]; exact Hpb.
          -- intros rr rsmp Hin; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite S1 | | |]; exact (Hrds rr rsmp Hin).
        * (* Consumer queues & bulk *)
          intros k0 c0 Hk0 Hc0; cbv zeta; destruct (Q12 k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
          unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb];
            [rewrite S3, S4, S11; split_and; try assumption | split_and; try assumption | split_and; try assumption | split_and; try assumption].
          -- intros t0 ck0 sub0 Hpc0; unfold pc' in Hpc0; injection Hpc0 as <- <- <-;
               pose proof (C3 t ck _ Epc) as C3'; destruct is_remote; [|case (tr_clustered tp)];
               intros mbf0 cvc0 Embf0 Hcvc0 q0; fold g r in Embf0; rewrite Emb_st1, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k r k_m r Hr Hr)) in Embf0; exact (C3' mbf0 cvc0 Embf0 Hcvc0 q0).
          -- intros t0 ck0 rem0 Hpc0; unfold pc' in Hpc0; destruct is_remote; [discriminate | case_eq (tr_clustered tp); intros Hcl; rewrite Hcl in Hpc0; discriminate].
          -- intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Emb_st1, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k r0 k_m r Hr0 Hr)) in Embf0; rewrite (proj1 (proj2 (S2 r0))) in Hfen; exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
          -- intros t0 ck0 sub0 Hpc0; destruct sub0; try exact I; intros mbf0 cvc0 Embf0 Hcvc0 q0;
               rewrite Emb_st1, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k _ k_m r ltac:(apply Nat.mod_upper_bound; pose proof (tr_HSR tp Hwf); unfold SR; lia) Hr)) in Embf0;
               exact (C3 t0 ck0 _ Hpc0 mbf0 cvc0 Embf0 Hcvc0 q0).
          -- intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Emb_st1, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k r0 k_m r Hr0 Hr)) in Embf0; exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
          -- intros t0 ck0 sub0 Hpc0; destruct sub0; try exact I; intros mbf0 cvc0 Embf0 Hcvc0 q0;
               rewrite Emb_st1, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k0 _ k_m r ltac:(apply Nat.mod_upper_bound; pose proof (tr_HSR tp Hwf); unfold SR; lia) Hr)) in Embf0;
               exact (C3 t0 ck0 _ Hpc0 mbf0 cvc0 Embf0 Hcvc0 q0).
          -- intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Emb_st1, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k0 r0 k_m r Hr0 Hr)) in Embf0; exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
          -- intros t0 ck0 sub0 Hpc0; destruct sub0; try exact I; intros mbf0 cvc0 Embf0 Hcvc0 q0;
               rewrite Emb_st1, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k0 _ k_m r ltac:(apply Nat.mod_upper_bound; pose proof (tr_HSR tp Hwf); unfold SR; lia) Hr)) in Embf0;
               exact (C3 t0 ck0 _ Hpc0 mbf0 cvc0 Embf0 Hcvc0 q0).
          -- intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Emb_st1, (proj2 (Nat.eqb_neq _ _) (tr_mfull_neq_mempty k0 r0 k_m r Hr0 Hr)) in Embf0; exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
  Qed.

  (** Helper: [ActWgmmaFence] at [TCCWgFence]. *)
  Lemma tr_inv_p1_cons_wg_fence : forall st p ppc cpc k c t ck rest,
    tr_inv_body st p ppc cpc 1 ->
    k < NC -> c < 2 -> t < T -> ck < C ->
    cpc k c = TCPChunk t ck TCCWgFence ->
    let pc' := TCPChunk t ck (TCCWgIss (trp_cons_chunk_iss P k c t ck)) in
    cons_pc_acts k c pc' = rest ->
    epoch_step_outcome st (ActWgmmaFence (tr_role k c)) <> StepErr /\
    (forall st', epoch_step st (ActWgmmaFence (tr_role k c)) = Some st' ->
      tr_inv st' (set_prog p (tr_role k c) rest)).
  Proof.
    intros st p ppc cpc k c t ck rest Hinv Hk Hc Ht Hck Epc pc' Hacts'.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    set (rid := tr_role k c).
    assert (Hrid_lt : rid < NC * tr_n_roles_cta) by (unfold rid, tr_role, tr_n_roles_cta; lia).
    assert (Hwf_act : act_wf st (ActWgmmaFence rid) = true)
      by (apply (tr_act_wf_simple tp st (ActWgmmaFence rid) (ti_n_roles _ _ _ _ _ Hinv) (ti_n_slots _ _ _ _ _ Hinv) (ti_threads _ _ _ _ _ Hinv)); exact Hrid_lt).
    set (rs := es_roles st rid).
    set (rs' := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs)
                  (rs_wgmma_queue rs) (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs) []
                  (rs_bulk_queue rs) (rs_bulk_pending rs)).
    set (st1 := upd_role st rid rs').
    assert (Hstep : epoch_step st (ActWgmmaFence rid) = Some st1) by (unfold epoch_step; rewrite Hwf_act; reflexivity).
    split; [apply (epoch_step_outcome_of_some _ _ st1 Hstep)|].
    intros st' Hst'; rewrite Hstep in Hst'; injection Hst' as <-.
    assert (Hmeta1 : es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
                     es_role_threads st1 = es_role_threads st /\ es_slots st1 = es_slots st /\
                     es_mbars st1 = es_mbars st /\ es_bars st1 = es_bars st /\
                     es_syncs st1 = es_syncs st /\ es_unfenced st1 = es_unfenced st)
      by (unfold st1; repeat split).
    destruct Hmeta1 as (Mn & Ms & Mth & Msl & Mmb & Mba & Msyn & Munf).
    assert (Hro_eq : forall q,
      rs_vc (es_roles st1 q) = rs_vc (es_roles st q) /\
      rs_wgmma_queue (es_roles st1 q) = rs_wgmma_queue (es_roles st q) /\
      rs_wgmma_pending_smem (es_roles st1 q) = rs_wgmma_pending_smem (es_roles st q) /\
      rs_wgmma_pending_regs (es_roles st1 q) = rs_wgmma_pending_regs (es_roles st q) /\
      rs_bulk_queue (es_roles st1 q) = rs_bulk_queue (es_roles st q) /\
      rs_bulk_pending (es_roles st1 q) = rs_bulk_pending (es_roles st q) /\
      wgq_of (es_roles st1 q) = wgq_of (es_roles st q) /\
      (q <> rid -> es_roles st1 q = es_roles st q)).
    { intro q; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q rid) as [->|Hne];
        [unfold rs', rs, wgq_of; repeat split; intro H; exfalso; exact (H eq_refl) | repeat split]. }
    assert (Htr_rid : rs_wgmma_touched_regs (es_roles st1 rid) = [])
      by (unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity).
    clearbody st1.
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    exists ppc, cpc', 1; constructor;
      try (rewrite Mn; exact (ti_n_roles _ _ _ _ _ Hinv)); try (rewrite Ms; exact (ti_n_slots _ _ _ _ _ Hinv));
      try (rewrite Mth; exact (ti_threads _ _ _ _ _ Hinv)); try exact (ti_ppc_wf _ _ _ _ _ Hinv);
      try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq (tr_prod k0) rid) ltac:(clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [->|Hnek]; destruct (Nat.eqb_spec c0 c) as [->|Hnec]; cbn;
        [rewrite Nat.eqb_refl; symmetry; exact Hacts'
        |rewrite (proj2 (Nat.eqb_neq (tr_role k c0) rid) ltac:(clear - Hc Hc0 Hnec; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k c0 Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 rid) ltac:(clear - Hrid_lt Hr0; lia)); exact (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn;
        [split_and; [exact Ht | exact Hck | exact (trp_Hcons_chunk_iss tp P Hpok k c t ck Hk Hc Ht Hck)]
        |exact (ti_cpc_wf _ _ _ _ _ Hinv k c0 Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros _; rewrite Msl, Mmb, Mba, Msyn, Munf; split_and; try exact Q1; try exact Q4; try exact Q13.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [split; [reflexivity | discriminate] | exact (Q2 k c0 Hk0 Hc0) | exact (Q2 k0 c Hk0 Hc0) | exact (Q2 k0 c0 Hk0 Hc0)].
      + intros k0 Hk0; assert (Hb1 : forall c0, bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0))
          by (intro c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc; reflexivity | reflexivity | reflexivity | reflexivity]);
        rewrite !Hb1; exact (Q3 k0 Hk0).
      + intros k0 r0 Hk0 Hr0; destruct (Q5 k0 r0 Hk0 Hr0) as (mbe & Embe & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
        assert (Hsame : forall k1 c1, c_arrL (cpc' k1 c1) r0 = c_arrL (cpc k1 c1) r0 /\ c_arrR (cpc' k1 c1) r0 = c_arrR (cpc k1 c1) r0 /\ c_fenced (cpc' k1 c1) r0 = c_fenced (cpc k1 c1) r0)
          by (intros k1 c1; unfold cpc'; destruct (Nat.eqb_spec k1 k) as [->|]; destruct (Nat.eqb_spec c1 c) as [->|]; cbn [andb]; [rewrite Epc; repeat split | repeat split | repeat split | repeat split]).
        exists mbe; split; [exact Embe | cbv zeta; split_and; try assumption].
        * intros q0 Hq0; rewrite (proj1 (Hro_eq q0)); exact (E6 q0 Hq0).
        * intros c0 Hc0; rewrite (proj1 (Hsame k0 c0)), (proj1 (proj2 (Hsame (1 - k0) c0))); exact (E7 c0 Hc0).
        * rewrite (proj1 (Hsame k0 0)), (proj1 (Hsame k0 1)), (proj1 (proj2 (Hsame (1 - k0) 0))), (proj1 (proj2 (Hsame (1 - k0) 1))); exact E8.
        * intros c0 Hc0 Harr; rewrite (proj1 (Hsame k0 c0)) in Harr; exact (E13 c0 Hc0 Harr).
        * intros Hcl c0 Hc0 Harr; rewrite (proj1 (proj2 (Hsame (1 - k0) c0))) in Harr; exact (E14 Hcl c0 Hc0 Harr).
        * intros p' cvc0 Hp' Hcvc0; destruct (E15 p' cvc0 Hp' Hcvc0) as (A1 & A2 & A3); split_and.
          -- intros Hst0 Hsp q0; rewrite (proj1 (Hro_eq (tr_prod k0))); exact (A1 Hst0 Hsp q0).
          -- intros c0 Hc0 Hfen; rewrite (proj2 (proj2 (Hsame k0 c0))) in Hfen; exact (A2 c0 Hc0 Hfen).
          -- intros Hcl c0 Hc0 Hfen; rewrite (proj2 (proj2 (Hsame (1 - k0) c0))) in Hfen; exact (A3 Hcl c0 Hc0 Hfen).
      + intros k0 r0 Hk0 Hr0; destruct (Q6 k0 r0 Hk0 Hr0) as (mbf & Embf & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18).
        exists mbf; split; [exact Embf | cbv zeta; split_and; try assumption].
        * intros q0 Hq0; rewrite (proj1 (Hro_eq q0)); exact (F3 q0 Hq0).
        * intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [replace (c_entered pc' r0) with (c_entered (cpc k c) r0) by (rewrite Epc; reflexivity) | | |]; exact (F17 _ Hc0).
      + intros q0 s0 Hin; destruct (Q7 q0 s0 Hin) as (k0 & c0 & r0 & x0 & Hk0 & Hc0 & Hr0 & Eq0 & Es0 & Hx0 & Hrr).
        exists k0, c0, r0, x0; split_and; try assumption.
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc in Hrr; exact Hrr | exact Hrr | exact Hrr | exact Hrr].
      + intros k0 r0 x0 Hk0 Hr0 Hx0; cbv zeta; destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [Hsf Hq8]; split.
        * unfold slot_store_fenced, role_env; rewrite Msl, Mn; exact Hsf.
        * intros mbf Embf; cbv zeta; destruct (Hq8 mbf Embf) as [A1 A2]; split.
          -- intros Hlc; destruct (A1 Hlc) as (B1 & B2 & B3); split_and; [exact B1 | exact B2 | intros e0 He0; rewrite (proj1 (Hro_eq env_r)); exact (B3 e0 He0)].
          -- intros Hlc; destruct (A2 Hlc) as [A2a A2b]; split; [exact A2a|].
             intros p' Ep'; destruct (A2b p' Ep') as (B1 & B2 & (e0 & B3a & B3b & B3c) & B4); split_and; [exact B1 | exact B2 | |].
             ++ exists e0; rewrite (proj1 (Hro_eq env_r)); split_and; assumption.
             ++ intros rr re Hin; destruct (B4 rr re Hin) as (c' & Hc' & Err & Hle); exists c'; rewrite (proj1 (Hro_eq rr)); split_and; assumption.
      + intros k0 c0 s1 isB Hk0 Hc0 Hs1 ls s0 sl; unfold sl, s0; clear sl s0.
        destruct (Q9 k0 c0 s1 isB Hk0 Hc0 Hs1) as (A1 & A2 & A3 & A4 & A5 & A6); fold ls in A1, A2, A3, A4, A5, A6.
        assert (Hsame : op_just_written (cpc' k0 c0) isB s1 = op_just_written (cpc k0 c0) isB s1 /\
                        op_fenced_since_write (cpc' k0 c0) s1 = op_fenced_since_write (cpc k0 c0) s1 /\
                        c_g_written (cpc' k0 c0) isB = c_g_written (cpc k0 c0) isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc; repeat split | repeat split | repeat split | repeat split]).
        rewrite (proj1 Hsame), (proj1 (proj2 Hsame)), (proj2 (proj2 Hsame)); split_and; try exact A3.
        * eapply owner_eq_wgmma_ext; [|exact A1]; intros q0 _; rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (Hro_eq q0)))))))); reflexivity.
        * intros wr we0 Hw; rewrite (proj1 (Hro_eq wr)); exact (A2 wr we0 Hw).
        * intros Hj; destruct (A4 Hj) as [(we & Ew & Hle) Hp]; split; [exists we; rewrite (proj1 (Hro_eq (tr_role k0 c0))); split; assumption | exact Hp].
        * intros Hj; destruct (A5 Hj) as [Hp Hw]; split; [exact Hp | intros we Ew; destruct (Hw we Ew) as [Hp2 Hle]; split; [exact Hp2 | intros c' Hc'; rewrite (proj1 (Hro_eq (tr_role k0 c'))); exact (Hle c' Hc')]].
        * intros rr re Hin; destruct (A6 rr re Hin) as (c' & Hc' & Err & Hle & Hdisj); exists c'; rewrite (proj1 (Hro_eq rr)); split_and; [exact Hc' | exact Err | exact Hle|].
          assert (Hq : cons_wgmma_queued (cpc' k0 c') = cons_wgmma_queued (cpc k0 c') /\ op_just_retired (cpc' k0 c') s1 = op_just_retired (cpc k0 c') s1)
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn [andb]; [rewrite Epc; split; reflexivity | split; reflexivity | split; reflexivity | split; reflexivity]).
          rewrite (proj1 Hq), (proj2 Hq); destruct Hdisj as [H1 | [H2 | H3]]; [left; exact H1 | right; left; exact H2 | right; right; intros c2 Hc2; rewrite (proj1 (Hro_eq (tr_role k0 c2))); exact (H3 c2 Hc2)].
      + intros k0 c0 p_par isB Hk0 Hc0 Hpp ls sl; unfold sl; clear sl.
        pose proof (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp) as Q10'; cbv zeta in Q10'; fold ls in Q10'.
        assert (Hsame : vote_gen (cpc' k0 c0) p_par isB = vote_gen (cpc k0 c0) p_par isB /\
                        bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0) /\
                        forall t', vote_pre_bar1 (cpc' k0 c0) t' isB = vote_pre_bar1 (cpc k0 c0) t' isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc; repeat split | repeat split | repeat split | repeat split]).
        rewrite (proj1 Hsame); destruct (vote_gen (cpc k0 c0) p_par isB) as [|t']; [exact Q10'|].
        destruct Q10' as (stmp & rds & Esl & Hstmp & Hpre & Hrds); exists stmp, rds; split_and; [exact Esl | exact Hstmp | rewrite (proj2 (proj2 Hsame)); exact Hpre | rewrite (proj1 (proj2 Hsame)); exact Hrds].
      + intros k0 Hk0; cbv zeta; rewrite (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (Hro_eq (tr_prod k0))))))))) by (unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia); exact (Q11 k0 Hk0).
      + intros k0 c0 Hk0 Hc0; cbv zeta; destruct (Q12 k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        destruct (Hro_eq (tr_role k0 c0)) as (R1 & R2 & R3 & R4 & R5 & R6 & _ & Roth).
        rewrite R1, R2, R3, R4, R5, R6.
        destruct (Nat.eq_dec (tr_role k0 c0) rid) as [Eeq | Hne0].
        * assert (Ekc : k0 = k /\ c0 = c) by (clear - Hc Hc0 Eeq; unfold rid, tr_role, tr_n_roles_cta in *; lia); destruct Ekc as [-> ->].
          assert (Epc' : cpc' k c = pc') by (unfold cpc'; rewrite !Nat.eqb_refl; reflexivity).
          rewrite Epc'; split_and; try assumption.
          -- unfold pc'; rewrite Epc in C1; exact C1.
          -- unfold pc'; cbn [cons_wgmma_pending]; rewrite Epc in C2; cbn [cons_wgmma_pending] in C2; destruct C2 as [-> ->]; split; constructor.
          -- intros t0 ck0 sub0 Hpc0; unfold pc' in Hpc0; injection Hpc0 as <- <- <-; exact (C3 t ck TCCWgFence Epc).
          -- intros t0 ck0 rem0 _; fold rid; rewrite Htr_rid; constructor.
          -- intros r0 p' Hr0 Hfen; replace (c_fenced pc' r0) with (c_fenced (cpc k c) r0) in Hfen by (rewrite Epc; reflexivity); exact (C5 r0 p' Hr0 Hfen).
          -- unfold pc'; rewrite Epc in C8; exact C8.
        * assert (Epc' : cpc' k0 c0 = cpc k0 c0) by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; try reflexivity; exfalso; apply Hne0; unfold rid; congruence).
          rewrite Epc', Roth by exact Hne0; split_and; try assumption.
  Qed.

  (** Helper: [ActWgmmaIssue] inside [TCCWgIss (ActWgmmaIssue rid ss regs :: rem)]. *)
  Lemma tr_inv_p1_cons_wg_iss : forall st p ppc cpc k c t ck ss regs rem rest,
    tr_inv_body st p ppc cpc 1 ->
    k < NC -> c < 2 -> t < T -> ck < C ->
    cpc k c = TCPChunk t ck (TCCWgIss (ActWgmmaIssue (tr_role k c) ss regs :: rem)) ->
    let pc' := TCPChunk t ck (TCCWgIss rem) in
    cons_pc_acts k c pc' = rest ->
    epoch_step_outcome st (ActWgmmaIssue (tr_role k c) ss regs) <> StepErr /\
    (forall st', epoch_step st (ActWgmmaIssue (tr_role k c) ss regs) = Some st' ->
      tr_inv st' (set_prog p (tr_role k c) rest)).
  Proof.
    intros st p ppc cpc k c t ck ss regs rem rest Hinv Hk Hc Ht Hck Epc pc' Hacts'.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    set (rid := tr_role k c). set (g := t * C + ck). set (s := g mod OP).
    assert (HOP_pos : 0 < OP) by (unfold OP; rewrite (tr_HOP tp Hwf); case (tr_split tp); lia).
    assert (Hs_lt : s < OP) by (unfold s; apply Nat.mod_upper_bound; lia).
    assert (Hrid_lt : rid < NC * tr_n_roles_cta) by (unfold rid, tr_role, tr_n_roles_cta; lia).
    pose proof (ti_cpc_wf _ _ _ _ _ Hinv k c Hk Hc) as Hwf_kc; rewrite Epc in Hwf_kc; cbn [cpc_wf] in Hwf_kc.
    destruct Hwf_kc as (_ & _ & Hiss_all); fold g s in Hiss_all.
    cbn [forallb] in Hiss_all; apply andb_prop in Hiss_all as [Hiss_a Hiss_rem].
    unfold tr_is_iss in Hiss_a; cbn [is_scx_r orb] in Hiss_a; fold rid in Hiss_a.
    apply andb_prop in Hiss_a as [Hiss_a Hregs_ok].
    apply andb_prop in Hiss_a as [Hiss_a Hsmem_in].
    apply andb_prop in Hiss_a as [Hiss_a _].
    assert (Hss_elem : forall s0, In s0 ss -> exists x, s0 = tr_slot tp k x /\ In x (tr_op_wgmma_slots tp c s)).
    { intros s0 Hs0; rewrite forallb_forall in Hsmem_in; specialize (Hsmem_in s0 Hs0);
        apply nat_in_list_true_iff in Hsmem_in; apply in_map_iff in Hsmem_in as (x & <- & Hx); exists x; split; [reflexivity | exact Hx]. }
    assert (Hss_lt : Forall (fun s0 => s0 < NC * S_) ss).
    { rewrite Forall_forall; intros s0 Hs0; destruct (Hss_elem s0 Hs0) as (x & -> & Hx).
      pose proof (tr_op_wgmma_slots_bounds c s x Hc Hs_lt Hx) as Hb.
      assert (Hx_lt : x < S_) by (unfold S_, tr_S, SR, OP in *; lia).
      unfold tr_slot; fold S_; nia. }
    assert (Hwf_act : act_wf st (ActWgmmaIssue rid ss regs) = true)
      by (apply (tr_act_wf_simple tp st (ActWgmmaIssue rid ss regs) (ti_n_roles _ _ _ _ _ Hinv) (ti_n_slots _ _ _ _ _ Hinv) (ti_threads _ _ _ _ _ Hinv)); split; [exact Hrid_lt | exact Hss_lt]).
    destruct (Q12 k c Hk Hc) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8); fold rid in C1, C2, C3, C4, C5, C6, C7, C8.
    pose proof (C4 t ck _ Epc) as Htr_disj.
    assert (Hregs_chk : forallb (fun rg => negb (nat_in_list rg (rs_wgmma_touched_regs (es_roles st rid)))) regs = true).
    { rewrite forallb_forall; intros rg Hrg; rewrite forallb_forall in Hregs_ok; specialize (Hregs_ok rg Hrg); apply nat_in_list_true_iff in Hregs_ok.
      apply negb_true_iff; destruct (nat_in_list rg (rs_wgmma_touched_regs (es_roles st rid))) eqn:Ein; [|reflexivity].
      apply nat_in_list_true_iff in Ein; rewrite Forall_forall in Htr_disj; exfalso; exact (Htr_disj rg Ein Hregs_ok). }
    assert (Hsmem_chk : forallb (fun s0 =>
        let sl := es_slots st s0 in
        proxy_async_ok (sl_proxy sl) && slot_owner_allows_wgmma (sl_owner sl) && slot_has_visible_writer (rs_vc (es_roles st rid)) sl) ss = true).
    { rewrite forallb_forall; intros s0 Hs0; destruct (Hss_elem s0 Hs0) as (x & -> & Hx).
      destruct (tr_op_wgmma_slots_mem c s x Hc Hs_lt Hx) as (c' & isB & Hc' & ->).
      assert (Hb1 : bar1_epoch (cpc k c') = bar1_epoch (TCPChunk t ck (TCCWgIss []))).
      { pose proof (Q3 k Hk) as Hb01.
        assert (Hcc : bar1_epoch (cpc k c') = bar1_epoch (cpc k c)) by (destruct c as [|[|?]], c' as [|[|?]]; try lia; try reflexivity; congruence).
        rewrite Hcc, Epc; reflexivity. }
      destruct (bar1_epoch_op_ready k c' (cpc k c') t ck isB (ti_cpc_wf _ _ _ _ _ Hinv k c' Hk Hc') Ht Hck Hb1) as [Hnjw Hltw]; fold g s in Hnjw, Hltw.
      destruct (Q9 k c' s isB Hk Hc' Hs_lt) as (A1 & A2 & A3 & A4 & A5 & A6).
      set (ls := if isB then tr_opB_loc tp c' s else tr_opA_loc tp c' s) in *.
      set (sl := es_slots st (tr_slot tp k ls)) in *.
      specialize (A3 Hltw); destruct (A5 Hnjw) as [_ A5w].
      destruct (sl_writer sl) as [[wr we]|] eqn:Ewr; [|exfalso; exact (A3 eq_refl)].
      destruct (A2 wr we eq_refl) as [-> _]; destruct (A5w we eq_refl) as [Hpx Hle].
      apply andb_true_intro; split; [apply andb_true_intro; split |].
      - rewrite Hpx; reflexivity.
      - exact (owner_wgmma_allows wrp st (tr_slot tp k ls) (sl_owner sl) A1).
      - unfold slot_has_visible_writer; rewrite Ewr; unfold vc_happens_after; apply Nat.leb_le; exact (Hle c Hc). }
    set (rs := es_roles st rid).
    set (rs' := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs)
                  (rs_wgmma_queue rs) (ss ++ rs_wgmma_pending_smem rs)
                  (regs ++ rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs)
                  (rs_bulk_queue rs) (rs_bulk_pending rs)).
    set (st1 := upd_role st rid rs').
    set (st2 := fold_left (fun acc s0 => let sl := es_slots acc s0 in
                  upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner rid (sl_owner sl)))) ss st1).
    assert (Hstep : epoch_step st (ActWgmmaIssue rid ss regs) = Some st2).
    { unfold epoch_step; rewrite Hwf_act; cbn [epoch_step_core]; match goal with |- (if ?b then _ else _) = _ => replace b with true by (symmetry; apply andb_true_intro; split; [exact Hregs_chk | exact Hsmem_chk]) end; reflexivity. }
    split; [apply (epoch_step_outcome_of_some _ _ st2 Hstep)|].
    intros st' Hst'; rewrite Hstep in Hst'; injection Hst' as <-.
    assert (Hfold_meta : forall xs acc,
      let acc' := fold_left (fun a s0 => let sl := es_slots a s0 in
                    upd_slot a s0 (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner rid (sl_owner sl)))) xs acc in
      es_n_roles acc' = es_n_roles acc /\ es_n_slots acc' = es_n_slots acc /\
      es_role_threads acc' = es_role_threads acc /\ es_roles acc' = es_roles acc /\
      es_mbars acc' = es_mbars acc /\ es_bars acc' = es_bars acc /\
      es_syncs acc' = es_syncs acc /\ es_unfenced acc' = es_unfenced acc /\
      (forall s0, ~ In s0 xs -> es_slots acc' s0 = es_slots acc s0)).
    { induction xs as [|y xs IH]; intros acc; [repeat split|].
      cbn [fold_left]; destruct (IH (upd_slot acc y (mk_slot_record (sl_writer (es_slots acc y)) (sl_readers (es_slots acc y)) (sl_proxy (es_slots acc y)) (add_wgmma_owner rid (sl_owner (es_slots acc y)))))) as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9);
        repeat split; try assumption.
      intros s0 Hni; rewrite I9 by (intro H; apply Hni; right; exact H); cbn [es_slots upd_slot];
        rewrite (proj2 (Nat.eqb_neq s0 y) ltac:(intro H; apply Hni; left; congruence)); reflexivity. }
    destruct (Hfold_meta ss st1) as (Mn & Ms & Mth & Mro & Mmb & Mba & Msyn & Munf & Hsl_out); fold st2 in Mn, Ms, Mth, Mro, Mmb, Mba, Msyn, Munf, Hsl_out.
    assert (Hmeta1 : es_n_roles st2 = es_n_roles st /\ es_n_slots st2 = es_n_slots st /\
                     es_role_threads st2 = es_role_threads st /\ es_mbars st2 = es_mbars st /\
                     es_bars st2 = es_bars st /\ es_syncs st2 = es_syncs st /\ es_unfenced st2 = es_unfenced st)
      by (rewrite Mn, Ms, Mth, Mmb, Mba, Msyn, Munf; unfold st1; repeat split).
    destruct Hmeta1 as (Mn2 & Ms2 & Mth2 & Mmb2 & Mba2 & Msyn2 & Munf2).
    assert (Hro_eq : forall q,
      rs_vc (es_roles st2 q) = rs_vc (es_roles st q) /\
      rs_wgmma_queue (es_roles st2 q) = rs_wgmma_queue (es_roles st q) /\
      rs_wgmma_touched_regs (es_roles st2 q) = rs_wgmma_touched_regs (es_roles st q) /\
      rs_bulk_queue (es_roles st2 q) = rs_bulk_queue (es_roles st q) /\
      rs_bulk_pending (es_roles st2 q) = rs_bulk_pending (es_roles st q) /\
      (q <> rid -> es_roles st2 q = es_roles st q)).
    { intro q; rewrite Mro; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q rid) as [->|Hne];
        [unfold rs', rs; repeat split; intro H; exfalso; exact (H eq_refl) | repeat split]. }
    assert (Hpnd_rid : rs_wgmma_pending_smem (es_roles st2 rid) = ss ++ rs_wgmma_pending_smem (es_roles st rid) /\
                       rs_wgmma_pending_regs (es_roles st2 rid) = regs ++ rs_wgmma_pending_regs (es_roles st rid))
      by (rewrite Mro; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; split; reflexivity).
    assert (Hwg_add : (forall s0, owner_eq_wgmma wrp st s0 (sl_owner (es_slots st s0)) ->
                                  owner_eq_wgmma wrp st2 s0 (sl_owner (es_slots st2 s0))) /\
                      (forall s0, sl_writer (es_slots st2 s0) = sl_writer (es_slots st s0) /\
                                  sl_readers (es_slots st2 s0) = sl_readers (es_slots st s0) /\
                                  sl_proxy (es_slots st2 s0) = sl_proxy (es_slots st s0))).
    { apply (tr_fold_wgmma_add ss rid st st1 Hrid_lt).
      - intros s0 Hs0; destruct (Hss_elem s0 Hs0) as (x & -> & Hx); destruct (tr_op_wgmma_slots_mem c s x Hc Hs_lt Hx) as (c' & isB & Hc' & ->); exact (proj1 (Q9 k c' s isB Hk Hc' Hs_lt)).
      - intros q Hne; unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq q rid) Hne); reflexivity.
      - intros s0; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbv iota; unfold wgq_of, rs', rs, occ; cbn [rs_wgmma_queue rs_wgmma_pending_smem]; rewrite !count_occ_app; change slot_id with nat; lia.
      - reflexivity. }
    destruct Hwg_add as [Hown2 Hsl2_parts].
    assert (Hsl_non_op : forall k0 x0, k0 < NC -> x0 < S_ -> (x0 < 3 * SR \/ 3 * SR + 4 * OP <= x0) ->
      es_slots st2 (tr_slot tp k0 x0) = es_slots st (tr_slot tp k0 x0)).
    { intros k0 x0 Hk0 Hx0 Hout; transitivity (es_slots st1 (tr_slot tp k0 x0)); [|reflexivity]; apply Hsl_out; intro Hin.
      destruct (Hss_elem _ Hin) as (x1 & Eeq & Hx1); pose proof (tr_op_wgmma_slots_bounds c s x1 Hc Hs_lt Hx1) as Hb1.
      assert (Hx1_lt : x1 < S_) by (unfold S_, tr_S, SR, OP in *; lia).
      destruct (tr_slot_inj k0 x0 k x1 Hx0 Hx1_lt Eeq) as [_ ->]; lia. }
    clearbody st2.
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    exists ppc, cpc', 1; constructor;
      try (rewrite Mn2; exact (ti_n_roles _ _ _ _ _ Hinv)); try (rewrite Ms2; exact (ti_n_slots _ _ _ _ _ Hinv));
      try (rewrite Mth2; exact (ti_threads _ _ _ _ _ Hinv)); try exact (ti_ppc_wf _ _ _ _ _ Hinv);
      try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq (tr_prod k0) rid) ltac:(clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [->|Hnek]; destruct (Nat.eqb_spec c0 c) as [->|Hnec]; cbn;
        [rewrite Nat.eqb_refl; symmetry; exact Hacts'
        |rewrite (proj2 (Nat.eqb_neq (tr_role k c0) rid) ltac:(clear - Hc Hc0 Hnec; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k c0 Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 rid) ltac:(clear - Hrid_lt Hr0; lia)); exact (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn;
        [split_and; [exact Ht | exact Hck | exact Hiss_rem]
        |exact (ti_cpc_wf _ _ _ _ _ Hinv k c0 Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros _; rewrite Mmb2, Mba2, Msyn2, Munf2; split_and; try exact Q1; try exact Q4; try exact Q13.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [split; [reflexivity | discriminate] | exact (Q2 k c0 Hk0 Hc0) | exact (Q2 k0 c Hk0 Hc0) | exact (Q2 k0 c0 Hk0 Hc0)].
      + intros k0 Hk0; assert (Hb1 : forall c0, bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0))
          by (intro c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc; reflexivity | reflexivity | reflexivity | reflexivity]);
        rewrite !Hb1; exact (Q3 k0 Hk0).
      + intros k0 r0 Hk0 Hr0; destruct (Q5 k0 r0 Hk0 Hr0) as (mbe & Embe & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
        assert (Hsame : forall k1 c1, c_arrL (cpc' k1 c1) r0 = c_arrL (cpc k1 c1) r0 /\ c_arrR (cpc' k1 c1) r0 = c_arrR (cpc k1 c1) r0 /\ c_fenced (cpc' k1 c1) r0 = c_fenced (cpc k1 c1) r0)
          by (intros k1 c1; unfold cpc'; destruct (Nat.eqb_spec k1 k) as [->|]; destruct (Nat.eqb_spec c1 c) as [->|]; cbn [andb]; [rewrite Epc; repeat split | repeat split | repeat split | repeat split]).
        assert (Hsl_r : forall k1 x0, k1 < NC -> In x0 (tr_raw_stage_slots tp r0) -> es_slots st2 (tr_slot tp k1 x0) = es_slots st (tr_slot tp k1 x0))
          by (intros k1 x0 Hk1 Hx0; apply Hsl_non_op; [exact Hk1 | exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0) | left; exact (tr_raw_slot_bounds r0 x0 Hr0 Hx0)]).
        exists mbe; split; [exact Embe | cbv zeta; split_and; try assumption].
        * intros q0 Hq0; rewrite (proj1 (Hro_eq q0)); exact (E6 q0 Hq0).
        * intros c0 Hc0; rewrite (proj1 (Hsame k0 c0)), (proj1 (proj2 (Hsame (1 - k0) c0))); exact (E7 c0 Hc0).
        * rewrite (proj1 (Hsame k0 0)), (proj1 (Hsame k0 1)), (proj1 (proj2 (Hsame (1 - k0) 0))), (proj1 (proj2 (Hsame (1 - k0) 1))); exact E8.
        * intros c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0; rewrite (proj1 (Hsame k0 c0)) in Harr; rewrite (Hsl_r k0 x0 Hk0 Hx0); exact (E13 c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0).
        * intros Hcl c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0; assert (Hk1 : 1 - k0 < NC) by (unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia); rewrite (proj1 (proj2 (Hsame (1 - k0) c0))) in Harr; rewrite (Hsl_r (1 - k0) x0 Hk1 Hx0); exact (E14 Hcl c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0).
        * intros p' cvc0 Hp' Hcvc0; destruct (E15 p' cvc0 Hp' Hcvc0) as (A1 & A2 & A3); split_and.
          -- intros Hst0 Hsp q0; rewrite (proj1 (Hro_eq (tr_prod k0))); exact (A1 Hst0 Hsp q0).
          -- intros c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (proj2 (proj2 (Hsame k0 c0))) in Hfen; rewrite (Hsl_r k0 x0 Hk0 Hx0); exact (A2 c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0).
          -- intros Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; assert (Hk1 : 1 - k0 < NC) by (unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia); rewrite (proj2 (proj2 (Hsame (1 - k0) c0))) in Hfen; rewrite (Hsl_r (1 - k0) x0 Hk1 Hx0); exact (A3 Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0).
      + intros k0 r0 Hk0 Hr0; destruct (Q6 k0 r0 Hk0 Hr0) as (mbf & Embf & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18).
        exists mbf; split; [exact Embf | cbv zeta; split_and; try assumption].
        * intros q0 Hq0; rewrite (proj1 (Hro_eq q0)); exact (F3 q0 Hq0).
        * intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [replace (c_entered pc' r0) with (c_entered (cpc k c) r0) by (rewrite Epc; reflexivity) | | |]; exact (F17 _ Hc0).
      + intros q0 s0 Hin; destruct (Q7 q0 s0 Hin) as (k0 & c0 & r0 & x0 & Hk0 & Hc0 & Hr0 & Eq0 & Es0 & Hx0 & Hrr).
        exists k0, c0, r0, x0; split_and; try assumption.
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc in Hrr; exact Hrr | exact Hrr | exact Hrr | exact Hrr].
      + intros k0 r0 x0 Hk0 Hr0 Hx0; cbv zeta.
        assert (Esl_r : es_slots st2 (tr_slot tp k0 x0) = es_slots st (tr_slot tp k0 x0))
          by (apply Hsl_non_op; [exact Hk0 | exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0) | left; exact (tr_raw_slot_bounds r0 x0 Hr0 Hx0)]).
        rewrite Esl_r; destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [Hsf Hq8]; split.
        * unfold slot_store_fenced, role_env; rewrite Esl_r, Mn2; exact Hsf.
        * intros mbf Embf; cbv zeta; destruct (Hq8 mbf Embf) as [A1 A2]; split.
          -- intros Hlc; destruct (A1 Hlc) as (B1 & B2 & B3); split_and; [exact B1 | exact B2 | intros e0 He0; rewrite (proj1 (Hro_eq env_r)); exact (B3 e0 He0)].
          -- intros Hlc; destruct (A2 Hlc) as [A2a A2b]; split; [exact A2a|].
             intros p' Ep'; destruct (A2b p' Ep') as (B1 & B2 & (e0 & B3a & B3b & B3c) & B4); split_and; [exact B1 | exact B2 | |].
             ++ exists e0; rewrite (proj1 (Hro_eq env_r)); split_and; assumption.
             ++ intros rr re Hin; destruct (B4 rr re Hin) as (c' & Hc' & Err & Hle); exists c'; rewrite (proj1 (Hro_eq rr)); split_and; assumption.
      + intros k0 c0 s1 isB Hk0 Hc0 Hs1 ls s0 sl; unfold sl, s0; clear sl s0.
        destruct (Q9 k0 c0 s1 isB Hk0 Hc0 Hs1) as (A1 & A2 & A3 & A4 & A5 & A6); fold ls in A1, A2, A3, A4, A5, A6.
        destruct (Hsl2_parts (tr_slot tp k0 ls)) as (W2 & R2 & P2).
        assert (Hsame : op_just_written (cpc' k0 c0) isB s1 = op_just_written (cpc k0 c0) isB s1 /\
                        op_fenced_since_write (cpc' k0 c0) s1 = op_fenced_since_write (cpc k0 c0) s1 /\
                        c_g_written (cpc' k0 c0) isB = c_g_written (cpc k0 c0) isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc; repeat split | repeat split | repeat split | repeat split]).
        rewrite W2, R2, P2, (proj1 Hsame), (proj1 (proj2 Hsame)), (proj2 (proj2 Hsame)); split_and; try exact A3.
        * exact (Hown2 _ A1).
        * intros wr we0 Hw; rewrite (proj1 (Hro_eq wr)); exact (A2 wr we0 Hw).
        * intros Hj; destruct (A4 Hj) as [(we & Ew & Hle) Hp]; split; [exists we; rewrite (proj1 (Hro_eq (tr_role k0 c0))); split; assumption | exact Hp].
        * intros Hj; destruct (A5 Hj) as [Hp Hw]; split; [exact Hp | intros we Ew; destruct (Hw we Ew) as [Hp2 Hle]; split; [exact Hp2 | intros c' Hc'; rewrite (proj1 (Hro_eq (tr_role k0 c'))); exact (Hle c' Hc')]].
        * intros rr re Hin; destruct (A6 rr re Hin) as (c' & Hc' & Err & Hle & Hdisj); exists c'; rewrite (proj1 (Hro_eq rr)); split_and; [exact Hc' | exact Err | exact Hle|].
          assert (Hq : cons_wgmma_queued (cpc' k0 c') = cons_wgmma_queued (cpc k0 c') /\ op_just_retired (cpc' k0 c') s1 = op_just_retired (cpc k0 c') s1)
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn [andb]; [rewrite Epc; split; reflexivity | split; reflexivity | split; reflexivity | split; reflexivity]).
          rewrite (proj1 Hq), (proj2 Hq); destruct Hdisj as [H1 | [H2 | H3]]; [left; exact H1 | right; left; exact H2 | right; right; intros c2 Hc2; rewrite (proj1 (Hro_eq (tr_role k0 c2))); exact (H3 c2 Hc2)].
      + intros k0 c0 p_par isB Hk0 Hc0 Hpp ls sl; unfold sl; clear sl.
        assert (Eslv : es_slots st2 (tr_slot tp k0 ls) = es_slots st (tr_slot tp k0 ls)).
        { apply Hsl_non_op; [exact Hk0 | exact (tr_vote_slot_lt_S c0 p_par isB Hc0 Hpp) | right; pose proof (tr_vote_slot_bounds c0 p_par isB Hc0 Hpp) as Hb; cbv zeta in Hb; lia]. }
        rewrite Eslv; pose proof (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp) as Q10'; cbv zeta in Q10'; fold ls in Q10'.
        assert (Hsame : vote_gen (cpc' k0 c0) p_par isB = vote_gen (cpc k0 c0) p_par isB /\
                        bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0) /\
                        forall t', vote_pre_bar1 (cpc' k0 c0) t' isB = vote_pre_bar1 (cpc k0 c0) t' isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc; repeat split | repeat split | repeat split | repeat split]).
        rewrite (proj1 Hsame); destruct (vote_gen (cpc k0 c0) p_par isB) as [|t']; [exact Q10'|].
        destruct Q10' as (stmp & rds & Esl & Hstmp & Hpre & Hrds); exists stmp, rds; split_and; [exact Esl | exact Hstmp | rewrite (proj2 (proj2 Hsame)); exact Hpre | rewrite (proj1 (proj2 Hsame)); exact Hrds].
      + intros k0 Hk0; cbv zeta; rewrite (proj2 (proj2 (proj2 (proj2 (proj2 (Hro_eq (tr_prod k0))))))) by (unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia); exact (Q11 k0 Hk0).
      + intros k0 c0 Hk0 Hc0; cbv zeta.
        assert (Eslb : es_slots st2 (tr_bulk_slot tp k0 c0) = es_slots st (tr_bulk_slot tp k0 c0)).
        { unfold tr_bulk_slot; apply Hsl_non_op; [exact Hk0 | pose proof (tr_bulk_slot_bounds c0 Hc0); unfold S_, tr_S, SR, OP in *; lia | right; pose proof (tr_bulk_slot_bounds c0 Hc0); lia]. }
        rewrite Eslb; destruct (Q12 k0 c0 Hk0 Hc0) as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8).
        destruct (Hro_eq (tr_role k0 c0)) as (R1 & R2 & R3 & R4 & R5 & Roth).
        rewrite R1, R2, R3, R4, R5.
        destruct (Nat.eq_dec (tr_role k0 c0) rid) as [Eeq | Hne0].
        * assert (Ekc : k0 = k /\ c0 = c) by (clear - Hc Hc0 Eeq; unfold rid, tr_role, tr_n_roles_cta in *; lia); destruct Ekc as [-> ->].
          assert (Epc' : cpc' k c = pc') by (unfold cpc'; rewrite !Nat.eqb_refl; reflexivity).
          rewrite Epc'; split_and; try assumption.
          -- unfold pc'; rewrite Epc in D1; exact D1.
          -- unfold pc'; cbn [cons_wgmma_pending]; fold g s rid; rewrite (proj1 Hpnd_rid), (proj2 Hpnd_rid); rewrite Epc in D2; cbn [cons_wgmma_pending] in D2; fold g s in D2; destruct D2 as [D2a D2b]; split; apply Forall_app; split; try assumption.
             ++ rewrite Forall_forall; exact Hss_elem.
             ++ rewrite Forall_forall; intros rg Hrg; rewrite forallb_forall in Hregs_ok; apply nat_in_list_true_iff; exact (Hregs_ok rg Hrg).
          -- intros t0 ck0 sub0 Hpc0; unfold pc' in Hpc0; injection Hpc0 as <- <- <-; exact (D3 t ck _ Epc).
          -- intros t0 ck0 rem0 _; exact (D4 t ck _ Epc).
          -- intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; replace (c_fenced pc' r0) with (c_fenced (cpc k c) r0) in Hfen by (rewrite Epc; reflexivity).
             rewrite Hsl_non_op by (try exact Hk; try exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0); left; exact (tr_raw_slot_bounds r0 x0 Hr0 Hx0)); exact (D5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
          -- unfold pc'; rewrite Epc in D8; exact D8.
        * assert (Epc' : cpc' k0 c0 = cpc k0 c0) by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; try reflexivity; exfalso; apply Hne0; unfold rid; congruence).
          rewrite Epc', Roth by exact Hne0; split_and; try assumption.
          intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Hsl_non_op by (try exact Hk0; try exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0); left; exact (tr_raw_slot_bounds r0 x0 Hr0 Hx0)); exact (D5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
  Qed.

  (** Helper: [ActWgmmaCommit] at [TCCWgComm]. *)
  Lemma tr_inv_p1_cons_wg_comm : forall st p ppc cpc k c t ck rest,
    tr_inv_body st p ppc cpc 1 ->
    k < NC -> c < 2 -> t < T -> ck < C ->
    cpc k c = TCPChunk t ck TCCWgComm ->
    let pc' := TCPChunk t ck (TCCPostWg (trp_cons_chunk_post_wg P k c t ck)) in
    cons_pc_acts k c pc' = rest ->
    epoch_step_outcome st (ActWgmmaCommit (tr_role k c)) <> StepErr /\
    (forall st', epoch_step st (ActWgmmaCommit (tr_role k c)) = Some st' ->
      tr_inv st' (set_prog p (tr_role k c) rest)).
  Proof.
    intros st p ppc cpc k c t ck rest Hinv Hk Hc Ht Hck Epc pc' Hacts'.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    set (rid := tr_role k c). set (g := t * C + ck). set (s := g mod OP).
    assert (Hrid_lt : rid < NC * tr_n_roles_cta) by (unfold rid, tr_role, tr_n_roles_cta; lia).
    assert (Hwf_act : act_wf st (ActWgmmaCommit rid) = true)
      by (apply (tr_act_wf_simple tp st (ActWgmmaCommit rid) (ti_n_roles _ _ _ _ _ Hinv) (ti_n_slots _ _ _ _ _ Hinv) (ti_threads _ _ _ _ _ Hinv)); exact Hrid_lt).
    set (rs := es_roles st rid).
    set (grp := mk_wgmma_group (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs)).
    set (rs' := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs)
                  (rs_wgmma_queue rs ++ [grp]) [] [] (rs_wgmma_touched_regs rs)
                  (rs_bulk_queue rs) (rs_bulk_pending rs)).
    set (st1 := upd_role st rid rs').
    assert (Hstep : epoch_step st (ActWgmmaCommit rid) = Some st1) by (unfold epoch_step; rewrite Hwf_act; reflexivity).
    split; [apply (epoch_step_outcome_of_some _ _ st1 Hstep)|].
    intros st' Hst'; rewrite Hstep in Hst'; injection Hst' as <-.
    assert (Hmeta1 : es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
                     es_role_threads st1 = es_role_threads st /\ es_slots st1 = es_slots st /\
                     es_mbars st1 = es_mbars st /\ es_bars st1 = es_bars st /\
                     es_syncs st1 = es_syncs st /\ es_unfenced st1 = es_unfenced st)
      by (unfold st1; repeat split).
    destruct Hmeta1 as (Mn & Ms & Mth & Msl & Mmb & Mba & Msyn & Munf).
    assert (Hro_eq : forall q,
      rs_vc (es_roles st1 q) = rs_vc (es_roles st q) /\
      rs_wgmma_touched_regs (es_roles st1 q) = rs_wgmma_touched_regs (es_roles st q) /\
      rs_bulk_queue (es_roles st1 q) = rs_bulk_queue (es_roles st q) /\
      rs_bulk_pending (es_roles st1 q) = rs_bulk_pending (es_roles st q) /\
      (q <> rid -> es_roles st1 q = es_roles st q)).
    { intro q; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q rid) as [->|Hne];
        [unfold rs', rs; repeat split; intro H; exfalso; exact (H eq_refl) | repeat split]. }
    assert (Hocc_eq : forall q s0, occ (wgq_of (es_roles st1 q)) s0 = occ (wgq_of (es_roles st q)) s0).
    { intros q s0; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q rid) as [->|]; [|reflexivity].
      unfold wgq_of, rs', rs, grp; cbn [rs_wgmma_queue rs_wgmma_pending_smem];
        rewrite map_app, concat_app; cbn [map concat wg_smem_slots]; rewrite !app_nil_r; reflexivity. }
    assert (Hwg_rid : rs_wgmma_queue (es_roles st1 rid) = rs_wgmma_queue rs ++ [grp] /\
                      rs_wgmma_pending_smem (es_roles st1 rid) = [] /\
                      rs_wgmma_pending_regs (es_roles st1 rid) = [])
      by (unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; repeat split).
    clearbody st1.
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    exists ppc, cpc', 1; constructor;
      try (rewrite Mn; exact (ti_n_roles _ _ _ _ _ Hinv)); try (rewrite Ms; exact (ti_n_slots _ _ _ _ _ Hinv));
      try (rewrite Mth; exact (ti_threads _ _ _ _ _ Hinv)); try exact (ti_ppc_wf _ _ _ _ _ Hinv);
      try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq (tr_prod k0) rid) ltac:(clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [->|Hnek]; destruct (Nat.eqb_spec c0 c) as [->|Hnec]; cbn;
        [rewrite Nat.eqb_refl; symmetry; exact Hacts'
        |rewrite (proj2 (Nat.eqb_neq (tr_role k c0) rid) ltac:(clear - Hc Hc0 Hnec; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k c0 Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 rid) ltac:(clear - Hrid_lt Hr0; lia)); exact (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn;
        [split_and; [exact Ht | exact Hck | exact (trp_Hcons_chunk_post_wg tp P Hpok k c t ck Hk Hc Ht Hck)]
        |exact (ti_cpc_wf _ _ _ _ _ Hinv k c0 Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros _; rewrite Msl, Mmb, Mba, Msyn, Munf; split_and; try exact Q1; try exact Q4; try exact Q13.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [split; [reflexivity | discriminate] | exact (Q2 k c0 Hk0 Hc0) | exact (Q2 k0 c Hk0 Hc0) | exact (Q2 k0 c0 Hk0 Hc0)].
      + intros k0 Hk0; assert (Hb1 : forall c0, bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0))
          by (intro c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc; reflexivity | reflexivity | reflexivity | reflexivity]);
        rewrite !Hb1; exact (Q3 k0 Hk0).
      + intros k0 r0 Hk0 Hr0; destruct (Q5 k0 r0 Hk0 Hr0) as (mbe & Embe & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
        assert (Hsame : forall k1 c1, c_arrL (cpc' k1 c1) r0 = c_arrL (cpc k1 c1) r0 /\ c_arrR (cpc' k1 c1) r0 = c_arrR (cpc k1 c1) r0 /\ c_fenced (cpc' k1 c1) r0 = c_fenced (cpc k1 c1) r0)
          by (intros k1 c1; unfold cpc'; destruct (Nat.eqb_spec k1 k) as [->|]; destruct (Nat.eqb_spec c1 c) as [->|]; cbn [andb]; [rewrite Epc; repeat split | repeat split | repeat split | repeat split]).
        exists mbe; split; [exact Embe | cbv zeta; split_and; try assumption].
        * intros q0 Hq0; rewrite (proj1 (Hro_eq q0)); exact (E6 q0 Hq0).
        * intros c0 Hc0; rewrite (proj1 (Hsame k0 c0)), (proj1 (proj2 (Hsame (1 - k0) c0))); exact (E7 c0 Hc0).
        * rewrite (proj1 (Hsame k0 0)), (proj1 (Hsame k0 1)), (proj1 (proj2 (Hsame (1 - k0) 0))), (proj1 (proj2 (Hsame (1 - k0) 1))); exact E8.
        * intros c0 Hc0 Harr; rewrite (proj1 (Hsame k0 c0)) in Harr; exact (E13 c0 Hc0 Harr).
        * intros Hcl c0 Hc0 Harr; rewrite (proj1 (proj2 (Hsame (1 - k0) c0))) in Harr; exact (E14 Hcl c0 Hc0 Harr).
        * intros p' cvc0 Hp' Hcvc0; destruct (E15 p' cvc0 Hp' Hcvc0) as (A1 & A2 & A3); split_and.
          -- intros Hst0 Hsp q0; rewrite (proj1 (Hro_eq (tr_prod k0))); exact (A1 Hst0 Hsp q0).
          -- intros c0 Hc0 Hfen; rewrite (proj2 (proj2 (Hsame k0 c0))) in Hfen; exact (A2 c0 Hc0 Hfen).
          -- intros Hcl c0 Hc0 Hfen; rewrite (proj2 (proj2 (Hsame (1 - k0) c0))) in Hfen; exact (A3 Hcl c0 Hc0 Hfen).
      + intros k0 r0 Hk0 Hr0; destruct (Q6 k0 r0 Hk0 Hr0) as (mbf & Embf & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18).
        exists mbf; split; [exact Embf | cbv zeta; split_and; try assumption].
        * intros q0 Hq0; rewrite (proj1 (Hro_eq q0)); exact (F3 q0 Hq0).
        * intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [replace (c_entered pc' r0) with (c_entered (cpc k c) r0) by (rewrite Epc; reflexivity) | | |]; exact (F17 _ Hc0).
      + intros q0 s0 Hin; destruct (Q7 q0 s0 Hin) as (k0 & c0 & r0 & x0 & Hk0 & Hc0 & Hr0 & Eq0 & Es0 & Hx0 & Hrr).
        exists k0, c0, r0, x0; split_and; try assumption.
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc in Hrr; exact Hrr | exact Hrr | exact Hrr | exact Hrr].
      + intros k0 r0 x0 Hk0 Hr0 Hx0; cbv zeta; destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [Hsf Hq8]; split.
        * unfold slot_store_fenced, role_env; rewrite Msl, Mn; exact Hsf.
        * intros mbf Embf; cbv zeta; destruct (Hq8 mbf Embf) as [A1 A2]; split.
          -- intros Hlc; destruct (A1 Hlc) as (B1 & B2 & B3); split_and; [exact B1 | exact B2 | intros e0 He0; rewrite (proj1 (Hro_eq env_r)); exact (B3 e0 He0)].
          -- intros Hlc; destruct (A2 Hlc) as [A2a A2b]; split; [exact A2a|].
             intros p' Ep'; destruct (A2b p' Ep') as (B1 & B2 & (e0 & B3a & B3b & B3c) & B4); split_and; [exact B1 | exact B2 | |].
             ++ exists e0; rewrite (proj1 (Hro_eq env_r)); split_and; assumption.
             ++ intros rr re Hin; destruct (B4 rr re Hin) as (c' & Hc' & Err & Hle); exists c'; rewrite (proj1 (Hro_eq rr)); split_and; assumption.
      + intros k0 c0 s1 isB Hk0 Hc0 Hs1 ls s0 sl; unfold sl, s0; clear sl s0.
        destruct (Q9 k0 c0 s1 isB Hk0 Hc0 Hs1) as (A1 & A2 & A3 & A4 & A5 & A6); fold ls in A1, A2, A3, A4, A5, A6.
        assert (Hsame : op_just_written (cpc' k0 c0) isB s1 = op_just_written (cpc k0 c0) isB s1 /\
                        op_fenced_since_write (cpc' k0 c0) s1 = op_fenced_since_write (cpc k0 c0) s1 /\
                        c_g_written (cpc' k0 c0) isB = c_g_written (cpc k0 c0) isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc; repeat split | repeat split | repeat split | repeat split]).
        rewrite (proj1 Hsame), (proj1 (proj2 Hsame)), (proj2 (proj2 Hsame)); split_and; try exact A3.
        * eapply owner_eq_wgmma_ext; [|exact A1]; intros q0 _; exact (Hocc_eq q0 _).
        * intros wr we0 Hw; rewrite (proj1 (Hro_eq wr)); exact (A2 wr we0 Hw).
        * intros Hj; destruct (A4 Hj) as [(we & Ew & Hle) Hp]; split; [exists we; rewrite (proj1 (Hro_eq (tr_role k0 c0))); split; assumption | exact Hp].
        * intros Hj; destruct (A5 Hj) as [Hp Hw]; split; [exact Hp | intros we Ew; destruct (Hw we Ew) as [Hp2 Hle]; split; [exact Hp2 | intros c' Hc'; rewrite (proj1 (Hro_eq (tr_role k0 c'))); exact (Hle c' Hc')]].
        * intros rr re Hin; destruct (A6 rr re Hin) as (c' & Hc' & Err & Hle & Hdisj); exists c'; rewrite (proj1 (Hro_eq rr)); split_and; [exact Hc' | exact Err | exact Hle|].
          assert (Hret : op_just_retired (cpc' k0 c') s1 = op_just_retired (cpc k0 c') s1)
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn [andb]; [rewrite Epc; reflexivity | reflexivity | reflexivity | reflexivity]).
          rewrite Hret; destruct Hdisj as [H1 | [H2 | H3]]; [left | right; left; exact H2 | right; right; intros c2 Hc2; rewrite (proj1 (Hro_eq (tr_role k0 c2))); exact (H3 c2 Hc2)].
          unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn [andb]; [rewrite Epc in H1; unfold pc'; cbn [cons_wgmma_queued] in H1 |- *; apply in_or_app; left; exact H1 | exact H1 | exact H1 | exact H1].
      + intros k0 c0 p_par isB Hk0 Hc0 Hpp ls sl; unfold sl; clear sl.
        pose proof (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp) as Q10'; cbv zeta in Q10'; fold ls in Q10'.
        assert (Hsame : vote_gen (cpc' k0 c0) p_par isB = vote_gen (cpc k0 c0) p_par isB /\
                        bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0) /\
                        forall t', vote_pre_bar1 (cpc' k0 c0) t' isB = vote_pre_bar1 (cpc k0 c0) t' isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc; repeat split | repeat split | repeat split | repeat split]).
        rewrite (proj1 Hsame); destruct (vote_gen (cpc k0 c0) p_par isB) as [|t']; [exact Q10'|].
        destruct Q10' as (stmp & rds & Esl & Hstmp & Hpre & Hrds); exists stmp, rds; split_and; [exact Esl | exact Hstmp | rewrite (proj2 (proj2 Hsame)); exact Hpre | rewrite (proj1 (proj2 Hsame)); exact Hrds].
      + intros k0 Hk0; cbv zeta; rewrite (proj2 (proj2 (proj2 (proj2 (Hro_eq (tr_prod k0)))))) by (unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia); exact (Q11 k0 Hk0).
      + intros k0 c0 Hk0 Hc0; cbv zeta; destruct (Q12 k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        destruct (Hro_eq (tr_role k0 c0)) as (R1 & R2 & R3 & R4 & Roth).
        rewrite R1, R2, R3, R4.
        destruct (Nat.eq_dec (tr_role k0 c0) rid) as [Eeq | Hne0].
        * assert (Ekc : k0 = k /\ c0 = c) by (clear - Hc Hc0 Eeq; unfold rid, tr_role, tr_n_roles_cta in *; lia); destruct Ekc as [-> ->].
          assert (Epc' : cpc' k c = pc') by (unfold cpc'; rewrite !Nat.eqb_refl; reflexivity).
          rewrite Epc'; fold rid; destruct Hwg_rid as (Wq & Wps & Wpr); rewrite Wq, Wps, Wpr; split_and; try assumption.
          -- unfold pc'; rewrite Epc in C1, C2; cbn [cons_wgmma_queued cons_wgmma_pending] in C1, C2 |- *; apply Forall2_app; [exact C1 | constructor; [exact C2 | constructor]].
          -- unfold pc'; cbn [cons_wgmma_pending]; split; reflexivity.
          -- intros t0 ck0 sub0 Hpc0; unfold pc' in Hpc0; injection Hpc0 as <- <- <-; exact (C3 t ck TCCWgComm Epc).
          -- intros t0 ck0 rem0 Hpc0; unfold pc' in Hpc0; discriminate.
          -- intros r0 p' Hr0 Hfen; replace (c_fenced pc' r0) with (c_fenced (cpc k c) r0) in Hfen by (rewrite Epc; reflexivity); exact (C5 r0 p' Hr0 Hfen).
          -- unfold pc'; rewrite Epc in C8; exact C8.
        * assert (Epc' : cpc' k0 c0 = cpc k0 c0) by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; try reflexivity; exfalso; apply Hne0; unfold rid; congruence).
          rewrite Epc', Roth by exact Hne0; split_and; try assumption.
  Qed.

  (** Helper: [ActVoteStore] at [TCVStA] ([isB_v = false]) or [TCVStB] ([isB_v = true]). *)
  Lemma tr_inv_p1_cons_vote_store : forall st p ppc cpc k c t (isB_v : bool) rest,
    tr_inv_body st p ppc cpc 1 ->
    k < NC -> c < 2 -> t < T ->
    cpc k c = TCPVote t (if isB_v then TCVStB else TCVStA) ->
    let p_par := t mod 2 in
    let ls_v := if isB_v then tr_voteB_loc tp c p_par else tr_voteA_loc tp c p_par in
    let pc' := TCPVote t (if isB_v then TCVBar1 else TCVStB) in
    cons_pc_acts k c pc' = rest ->
    epoch_step_outcome st (ActVoteStore (tr_role k c) (tr_slot tp k ls_v) 4 (S t) false) <> StepErr /\
    (forall st', epoch_step st (ActVoteStore (tr_role k c) (tr_slot tp k ls_v) 4 (S t) false) = Some st' ->
      tr_inv st' (set_prog p (tr_role k c) rest)).
  Proof.
    intros st p ppc cpc k c t isB_v rest Hinv Hk Hc Ht Epc p_par ls_v pc' Hacts'.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    set (rid := tr_role k c). set (s_v := tr_slot tp k ls_v).
    assert (Hpp : p_par < 2) by (unfold p_par; apply Nat.mod_upper_bound; lia).
    assert (Hrid_lt : rid < NC * tr_n_roles_cta) by (unfold rid, tr_role, tr_n_roles_cta; lia).
    assert (Hls_lt : ls_v < S_) by (unfold ls_v; exact (tr_vote_slot_lt_S c p_par isB_v Hc Hpp)).
    assert (Hsv_lt : s_v < NC * S_) by (unfold s_v, tr_slot; fold S_; nia).
    assert (Hwf_act : act_wf st (ActVoteStore rid s_v 4 (S t) false) = true)
      by (apply (tr_act_wf_simple tp st (ActVoteStore rid s_v 4 (S t) false) (ti_n_roles _ _ _ _ _ Hinv) (ti_n_slots _ _ _ _ _ Hinv) (ti_threads _ _ _ _ _ Hinv)); repeat split; assumption).
    pose proof (Q10 k c p_par isB_v Hk Hc Hpp) as Qv; cbv zeta in Qv; fold ls_v s_v in Qv.
    assert (Hvg_cur : vote_gen (cpc k c) p_par isB_v = prev_vote_gen t p_par)
      by (rewrite Epc; cbn [vote_gen]; destruct isB_v; rewrite Bool.andb_false_r; reflexivity).
    rewrite Hvg_cur in Qv; unfold p_par in Qv; rewrite prev_vote_gen_cur_parity in Qv.
    assert (Hvok : exists rds_new,
      vote_store_ok (es_syncs st) rid (S t) (es_slots st s_v) = Some rds_new /\
      forall rr rsmp, In (rr, rsmp) rds_new ->
        rsmp <= length (es_syncs st) /\ (exists c', c' < 2 /\ rr = tr_role k c') /\
        synced_since (es_syncs st) rsmp rr rid = true).
    { destruct (Nat.ltb_spec t 2) as [Ht2 | Ht2].
      - exists []; rewrite Qv; split; [reflexivity | intros rr rsmp []].
      - destruct (t - 1) as [|t'] eqn:Et1; [lia|].
        destruct Qv as (stmp & rds & Esl & Hstmp & _ & Hrds).
        assert (Hb1_gt : S t' * B_per_tile < bar1_epoch (cpc k c)).
        { rewrite Epc; destruct isB_v; cbn [bar1_epoch]; unfold B_per_tile; pose proof (trp_HC tp P Hpok) as HC0; fold C in HC0; case (tr_split tp); nia. }
        exists rds; split.
        + unfold vote_store_ok; rewrite Esl; cbn [flag_slot sl_owner sl_writer sl_readers fb_role fb_gen fb_readers].
          rewrite Nat.eqb_refl, (proj2 (Nat.ltb_lt (S t') (S t)) ltac:(lia)); cbn [andb].
          assert (Hfa : forallb (fun '(rr, k0) => synced_since (es_syncs st) k0 rr rid) rds = true)
            by (rewrite forallb_forall; intros [rr rsmp] Hin; exact (proj2 (proj2 (Hrds rr rsmp Hin)) Hb1_gt)).
          rewrite Hfa; reflexivity.
        + intros rr rsmp Hin; destruct (Hrds rr rsmp Hin) as (H1 & H2 & H3); split_and; [exact H1 | exact H2 | exact (H3 Hb1_gt)]. }
    destruct Hvok as (rds_new & Hvok & Hrds_new).
    set (sl_new := flag_slot (mk_flag_bank rid (S t) (length (es_syncs st)) rds_new)).
    set (st1 := upd_slot st s_v sl_new).
    assert (Hstep : epoch_step st (ActVoteStore rid s_v 4 (S t) false) = Some st1)
      by (unfold epoch_step; rewrite Hwf_act; cbn [epoch_step_core]; rewrite Hvok; reflexivity).
    split; [apply (epoch_step_outcome_of_some _ _ st1 Hstep)|].
    intros st' Hst'; rewrite Hstep in Hst'; injection Hst' as <-.
    assert (Hmeta1 : es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
                     es_role_threads st1 = es_role_threads st /\ es_roles st1 = es_roles st /\
                     es_mbars st1 = es_mbars st /\ es_bars st1 = es_bars st /\
                     es_syncs st1 = es_syncs st /\ es_unfenced st1 = es_unfenced st)
      by (unfold st1; repeat split).
    destruct Hmeta1 as (Mn & Ms & Mth & Mro & Mmb & Mba & Msyn & Munf).
    assert (Hsl_st1 : forall s0, es_slots st1 s0 = if s0 =? s_v then sl_new else es_slots st s0)
      by (intro s0; unfold st1; cbn [es_slots upd_slot]; reflexivity).
    assert (Hsv_bnd : 3 * SR + 4 * OP <= ls_v /\ ls_v < 3 * SR + 4 * OP + 8)
      by (pose proof (tr_vote_slot_bounds c p_par isB_v Hc Hpp) as Hb; cbv zeta in Hb; exact Hb).
    assert (Hsl_other_kind : forall k0 x0, k0 < NC -> x0 < S_ ->
      (x0 < 3 * SR + 4 * OP \/ 3 * SR + 4 * OP + 8 <= x0) ->
      es_slots st1 (tr_slot tp k0 x0) = es_slots st (tr_slot tp k0 x0)).
    { intros k0 x0 Hk0 Hx0 Hout; rewrite Hsl_st1; destruct (Nat.eqb_spec (tr_slot tp k0 x0) s_v) as [Heq|]; [|reflexivity].
      destruct (tr_slot_inj k0 x0 k ls_v Hx0 Hls_lt Heq) as [_ ->]; lia. }
    clearbody st1.
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    exists ppc, cpc', 1; constructor;
      try (rewrite Mn; exact (ti_n_roles _ _ _ _ _ Hinv)); try (rewrite Ms; exact (ti_n_slots _ _ _ _ _ Hinv));
      try (rewrite Mth; exact (ti_threads _ _ _ _ _ Hinv)); try exact (ti_ppc_wf _ _ _ _ _ Hinv);
      try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq (tr_prod k0) rid) ltac:(clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [->|Hnek]; destruct (Nat.eqb_spec c0 c) as [->|Hnec]; cbn;
        [rewrite Nat.eqb_refl; symmetry; exact Hacts'
        |rewrite (proj2 (Nat.eqb_neq (tr_role k c0) rid) ltac:(clear - Hc Hc0 Hnec; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k c0 Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 rid) ltac:(clear - Hrid_lt Hr0; lia)); exact (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn;
        [split; [exact Ht | destruct isB_v; exact I]
        |exact (ti_cpc_wf _ _ _ _ _ Hinv k c0 Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros _; rewrite Mro, Mmb, Mba, Msyn, Munf; split_and; try exact Q1; try exact Q4; try exact Q11; try exact Q13.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [split; [reflexivity | discriminate] | exact (Q2 k c0 Hk0 Hc0) | exact (Q2 k0 c Hk0 Hc0) | exact (Q2 k0 c0 Hk0 Hc0)].
      + intros k0 Hk0; assert (Hb1 : forall c0, bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0))
          by (intro c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc; destruct isB_v; reflexivity | reflexivity | reflexivity | reflexivity]);
        rewrite !Hb1; exact (Q3 k0 Hk0).
      + intros k0 r0 Hk0 Hr0; destruct (Q5 k0 r0 Hk0 Hr0) as (mbe & Embe & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
        assert (Hsame : forall k1 c1, c_arrL (cpc' k1 c1) r0 = c_arrL (cpc k1 c1) r0 /\ c_arrR (cpc' k1 c1) r0 = c_arrR (cpc k1 c1) r0 /\ c_fenced (cpc' k1 c1) r0 = c_fenced (cpc k1 c1) r0)
          by (intros k1 c1; unfold cpc'; destruct (Nat.eqb_spec k1 k) as [->|]; destruct (Nat.eqb_spec c1 c) as [->|]; cbn [andb]; [rewrite Epc; repeat split | repeat split | repeat split | repeat split]).
        assert (Hsl_r : forall k1 x0, k1 < NC -> In x0 (tr_raw_stage_slots tp r0) -> es_slots st1 (tr_slot tp k1 x0) = es_slots st (tr_slot tp k1 x0))
          by (intros k1 x0 Hk1 Hx0; apply Hsl_other_kind; [exact Hk1 | exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0) | left; pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); lia]).
        exists mbe; split; [exact Embe | cbv zeta; split_and; try assumption].
        * intros c0 Hc0; rewrite (proj1 (Hsame k0 c0)), (proj1 (proj2 (Hsame (1 - k0) c0))); exact (E7 c0 Hc0).
        * rewrite (proj1 (Hsame k0 0)), (proj1 (Hsame k0 1)), (proj1 (proj2 (Hsame (1 - k0) 0))), (proj1 (proj2 (Hsame (1 - k0) 1))); exact E8.
        * intros c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0; rewrite (proj1 (Hsame k0 c0)) in Harr; rewrite (Hsl_r k0 x0 Hk0 Hx0); exact (E13 c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0).
        * intros Hcl c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0; assert (Hk1 : 1 - k0 < NC) by (unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia); rewrite (proj1 (proj2 (Hsame (1 - k0) c0))) in Harr; rewrite (Hsl_r (1 - k0) x0 Hk1 Hx0); exact (E14 Hcl c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0).
        * intros p' cvc0 Hp' Hcvc0; destruct (E15 p' cvc0 Hp' Hcvc0) as (A1 & A2 & A3); split_and; [exact A1 | |].
          -- intros c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (proj2 (proj2 (Hsame k0 c0))) in Hfen; rewrite (Hsl_r k0 x0 Hk0 Hx0); exact (A2 c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0).
          -- intros Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; assert (Hk1 : 1 - k0 < NC) by (unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia); rewrite (proj2 (proj2 (Hsame (1 - k0) c0))) in Hfen; rewrite (Hsl_r (1 - k0) x0 Hk1 Hx0); exact (A3 Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0).
      + intros k0 r0 Hk0 Hr0; destruct (Q6 k0 r0 Hk0 Hr0) as (mbf & Embf & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18).
        exists mbf; split; [exact Embf | cbv zeta; split_and; try assumption].
        intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [replace (c_entered pc' r0) with (c_entered (cpc k c) r0) by (rewrite Epc; reflexivity) | | |]; exact (F17 _ Hc0).
      + intros q0 s0 Hin; destruct (Q7 q0 s0 Hin) as (k0 & c0 & r0 & x0 & Hk0 & Hc0 & Hr0 & Eq0 & Es0 & Hx0 & Hrr).
        exists k0, c0, r0, x0; split_and; try assumption.
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc in Hrr; exact Hrr | exact Hrr | exact Hrr | exact Hrr].
      + intros k0 r0 x0 Hk0 Hr0 Hx0; cbv zeta.
        assert (Esl_r : es_slots st1 (tr_slot tp k0 x0) = es_slots st (tr_slot tp k0 x0))
          by (apply Hsl_other_kind; [exact Hk0 | exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0) | left; pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); lia]).
        rewrite Esl_r; destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [Hsf Hq8]; split; [unfold slot_store_fenced, role_env; rewrite Esl_r, Mn; exact Hsf | exact Hq8].
      + intros k0 c0 s1 isB Hk0 Hc0 Hs1 ls s0 sl; unfold sl, s0; clear sl s0.
        assert (Eslo : es_slots st1 (tr_slot tp k0 ls) = es_slots st (tr_slot tp k0 ls))
          by (apply Hsl_other_kind; [exact Hk0 | exact (tr_op_slot_lt_S c0 s1 isB Hc0 Hs1) | left; pose proof (tr_op_slot_bounds c0 s1 isB Hc0 Hs1) as Hb; cbv zeta in Hb; lia]).
        rewrite Eslo; destruct (Q9 k0 c0 s1 isB Hk0 Hc0 Hs1) as (A1 & A2 & A3 & A4 & A5 & A6); fold ls in A1, A2, A3, A4, A5, A6.
        assert (Hsame : op_just_written (cpc' k0 c0) isB s1 = op_just_written (cpc k0 c0) isB s1 /\
                        op_fenced_since_write (cpc' k0 c0) s1 = op_fenced_since_write (cpc k0 c0) s1 /\
                        c_g_written (cpc' k0 c0) isB = c_g_written (cpc k0 c0) isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc; repeat split | repeat split | repeat split | repeat split]).
        rewrite (proj1 Hsame), (proj1 (proj2 Hsame)), (proj2 (proj2 Hsame)); split_and; try assumption.
        * eapply owner_eq_wgmma_ext; [intros q0 _; rewrite Mro; reflexivity | exact A1].
        * intros rr re Hin; destruct (A6 rr re Hin) as (c' & Hc' & Err & Hle & Hdisj); exists c'; split_and; [exact Hc' | exact Err | exact Hle|].
          assert (Hq : cons_wgmma_queued (cpc' k0 c') = cons_wgmma_queued (cpc k0 c') /\ op_just_retired (cpc' k0 c') s1 = op_just_retired (cpc k0 c') s1)
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn [andb]; [rewrite Epc; destruct isB_v; split; reflexivity | split; reflexivity | split; reflexivity | split; reflexivity]).
          rewrite (proj1 Hq), (proj2 Hq); exact Hdisj.
      + (* Vote slots *)
        intros k0 c0 p0 isB0 Hk0 Hc0 Hp0 ls sl; unfold sl; clear sl; rewrite Hsl_st1.
        destruct (Nat.eqb_spec (tr_slot tp k0 ls) s_v) as [Eeq | Hne_s].
        * destruct (tr_slot_inj k0 ls k ls_v (tr_vote_slot_lt_S c0 p0 isB0 Hc0 Hp0) Hls_lt Eeq) as [-> Eeq_l].
          destruct (tr_vote_slot_inj c0 p0 isB0 c p_par isB_v Hc0 Hp0 Hc Hpp Eeq_l) as (-> & -> & ->).
          unfold cpc'; rewrite !Nat.eqb_refl; cbn [andb]; unfold pc', p_par; cbn [vote_gen]; rewrite Nat.eqb_refl; destruct isB_v; cbn [andb negb].
          -- exists (length (es_syncs st)), rds_new; split_and; [reflexivity | lia | cbn [vote_pre_bar1]; rewrite Nat.eqb_refl; discriminate|].
             intros rr rsmp Hin; destruct (Hrds_new rr rsmp Hin) as (H1 & H2 & H3); split_and; [exact H1 | exact H2 | intros _; exact H3].
          -- exists (length (es_syncs st)), rds_new; split_and; [reflexivity | lia | cbn [vote_pre_bar1]; rewrite Nat.eqb_refl; discriminate|].
             intros rr rsmp Hin; destruct (Hrds_new rr rsmp Hin) as (H1 & H2 & H3); split_and; [exact H1 | exact H2 | intros _; exact H3].
        * pose proof (Q10 k0 c0 p0 isB0 Hk0 Hc0 Hp0) as Q10'; cbv zeta in Q10'; fold ls in Q10'.
          assert (Hvg : vote_gen (cpc' k0 c0) p0 isB0 = vote_gen (cpc k0 c0) p0 isB0 /\
                        bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0)).
          { unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [|split; reflexivity | split; reflexivity | split; reflexivity].
            rewrite Epc; split; [|destruct isB_v; reflexivity].
            unfold pc'; cbn [vote_gen]; destruct (Nat.eqb_spec (t mod 2) p0) as [Ep|]; [|cbn [andb]; reflexivity].
            destruct isB_v, isB0; try reflexivity; exfalso; apply Hne_s; unfold s_v, ls, ls_v, p_par; rewrite Ep; reflexivity. }
          rewrite (proj1 Hvg); destruct (vote_gen (cpc k0 c0) p0 isB0) as [|t'] eqn:Evg; [exact Q10'|].
          destruct Q10' as (stmp & rds & Esl & Hstmp & Hpre & Hrds); exists stmp, rds; split_and; [exact Esl | exact Hstmp | | rewrite (proj2 Hvg); exact Hrds].
          intros Hpb; apply Hpre; unfold cpc' in Hpb; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb] in Hpb; [|exact Hpb | exact Hpb | exact Hpb].
          rewrite Epc; unfold pc' in Hpb; cbn [vote_pre_bar1] in Hpb |- *; destruct isB_v, isB0; cbn [negb andb] in Hpb |- *; first [reflexivity | exact Hpb].
      + intros k0 c0 Hk0 Hc0; cbv zeta.
        assert (Eslb : es_slots st1 (tr_bulk_slot tp k0 c0) = es_slots st (tr_bulk_slot tp k0 c0))
          by (unfold tr_bulk_slot; apply Hsl_other_kind; [exact Hk0 | pose proof (tr_bulk_slot_bounds c0 Hc0); unfold S_, tr_S, SR, OP in *; lia | right; pose proof (tr_bulk_slot_bounds c0 Hc0); lia]).
        rewrite Eslb; destruct (Q12 k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb];
          [rewrite Epc in C1, C2, C5, C8; split_and; try assumption
          |split_and; try assumption | split_and; try assumption | split_and; try assumption].
        * intros t0 ck0 sub0 Hpc0; unfold pc' in Hpc0; discriminate.
        * intros t0 ck0 rem0 Hpc0; unfold pc' in Hpc0; discriminate.
        * intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Hsl_other_kind by (try exact Hk; try exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0); left; pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); lia); exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
        * intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Hsl_other_kind by (try exact Hk; try exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0); left; pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); lia); exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
        * intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Hsl_other_kind by (try exact Hk0; try exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0); left; pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); lia); exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
        * intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Hsl_other_kind by (try exact Hk0; try exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0); left; pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); lia); exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
  Qed.

  (** Helper: [ActVoteRead] at [TCVRdA], [TCVRdB0], or [TCVRdB1]. *)
  Lemma tr_inv_p1_cons_vote_read : forall st p ppc cpc k c t owner_c (isB_v : bool) sub sub' rest,
    tr_inv_body st p ppc cpc 1 ->
    k < NC -> c < 2 -> owner_c < 2 -> t < T ->
    cpc k c = TCPVote t sub ->
    (sub = TCVRdA \/ sub = TCVRdB0 \/ sub = TCVRdB1) ->
    (sub' = TCVRdB0 \/ sub' = TCVRdB1 \/ sub' = TCVPost (trp_cons_vote_post P k c t)) ->
    let p_par := t mod 2 in
    let ls_v := if isB_v then tr_voteB_loc tp owner_c p_par else tr_voteA_loc tp owner_c p_par in
    let pc' := TCPVote t sub' in
    cons_pc_acts k c pc' = rest ->
    epoch_step_outcome st (ActVoteRead (tr_role k c) (tr_slot tp k ls_v) 4 (S t)) <> StepErr /\
    (forall st', epoch_step st (ActVoteRead (tr_role k c) (tr_slot tp k ls_v) 4 (S t)) = Some st' ->
      tr_inv st' (set_prog p (tr_role k c) rest)).
  Proof.
    intros st p ppc cpc k c t owner_c isB_v sub sub' rest Hinv Hk Hc Hoc Ht Epc Hsub Hsub' p_par ls_v pc' Hacts'.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    set (rid := tr_role k c). set (s_v := tr_slot tp k ls_v).
    assert (Hpp : p_par < 2) by (unfold p_par; apply Nat.mod_upper_bound; lia).
    assert (Hrid_lt : rid < NC * tr_n_roles_cta) by (unfold rid, tr_role, tr_n_roles_cta; lia).
    assert (Hls_lt : ls_v < S_) by (unfold ls_v; exact (tr_vote_slot_lt_S owner_c p_par isB_v Hoc Hpp)).
    assert (Hsv_lt : s_v < NC * S_) by (unfold s_v, tr_slot; fold S_; nia).
    assert (Hwf_act : act_wf st (ActVoteRead rid s_v 4 (S t)) = true)
      by (apply (tr_act_wf_simple tp st (ActVoteRead rid s_v 4 (S t)) (ti_n_roles _ _ _ _ _ Hinv) (ti_n_slots _ _ _ _ _ Hinv) (ti_threads _ _ _ _ _ Hinv)); split; assumption).
    assert (Hb1_oc : bar1_epoch (cpc k owner_c) = S t * B_per_tile).
    { pose proof (Q3 k Hk) as Hb01.
      assert (Hcc : bar1_epoch (cpc k owner_c) = bar1_epoch (cpc k c)) by (destruct c as [|[|?]], owner_c as [|[|?]]; try lia; try reflexivity; congruence).
      rewrite Hcc, Epc; destruct Hsub as [-> | [-> | ->]]; reflexivity. }
    destruct (bar1_epoch_vote_ready k owner_c (cpc k owner_c) t isB_v (ti_cpc_wf _ _ _ _ _ Hinv k owner_c Hk Hoc) Ht Hb1_oc) as [Hvg_oc Hvpb_oc]; fold p_par in Hvg_oc.
    pose proof (Q10 k owner_c p_par isB_v Hk Hoc Hpp) as Qv; cbv zeta in Qv; fold ls_v s_v in Qv.
    rewrite Hvg_oc in Qv; destruct Qv as (stmp & rds & Esl_v & Hstmp & Hpre & Hrds).
    pose proof (Hpre Hvpb_oc c Hc) as Hsyn_ok; fold rid in Hsyn_ok.
    set (sl_new := flag_slot (mk_flag_bank (tr_role k owner_c) (S t) stmp ((rid, length (es_syncs st)) :: rds))).
    set (st1 := upd_slot st s_v sl_new).
    assert (Hstep : epoch_step st (ActVoteRead rid s_v 4 (S t)) = Some st1).
    { unfold epoch_step; rewrite Hwf_act; cbn [epoch_step_core]; rewrite Esl_v; cbn [flag_slot sl_owner fb_role fb_gen fb_stamp fb_readers].
      rewrite (ti_threads _ _ _ _ _ Hinv); unfold tr_threads; cbn [Nat.mul]; rewrite !Nat.eqb_refl, Hsyn_ok; reflexivity. }
    split; [apply (epoch_step_outcome_of_some _ _ st1 Hstep)|].
    intros st' Hst'; rewrite Hstep in Hst'; injection Hst' as <-.
    assert (Hmeta1 : es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
                     es_role_threads st1 = es_role_threads st /\ es_roles st1 = es_roles st /\
                     es_mbars st1 = es_mbars st /\ es_bars st1 = es_bars st /\
                     es_syncs st1 = es_syncs st /\ es_unfenced st1 = es_unfenced st)
      by (unfold st1; repeat split).
    destruct Hmeta1 as (Mn & Ms & Mth & Mro & Mmb & Mba & Msyn & Munf).
    assert (Hsl_st1 : forall s0, es_slots st1 s0 = if s0 =? s_v then sl_new else es_slots st s0)
      by (intro s0; unfold st1; cbn [es_slots upd_slot]; reflexivity).
    assert (Hsv_bnd : 3 * SR + 4 * OP <= ls_v /\ ls_v < 3 * SR + 4 * OP + 8)
      by (pose proof (tr_vote_slot_bounds owner_c p_par isB_v Hoc Hpp) as Hb; cbv zeta in Hb; exact Hb).
    assert (Hsl_other_kind : forall k0 x0, k0 < NC -> x0 < S_ ->
      (x0 < 3 * SR + 4 * OP \/ 3 * SR + 4 * OP + 8 <= x0) ->
      es_slots st1 (tr_slot tp k0 x0) = es_slots st (tr_slot tp k0 x0)).
    { intros k0 x0 Hk0 Hx0 Hout; rewrite Hsl_st1; destruct (Nat.eqb_spec (tr_slot tp k0 x0) s_v) as [Heq|]; [|reflexivity].
      destruct (tr_slot_inj k0 x0 k ls_v Hx0 Hls_lt Heq) as [_ ->]; lia. }
    assert (Hproj_same :
      bar1_epoch pc' = bar1_epoch (cpc k c) /\
      (forall r0, c_entered pc' r0 = c_entered (cpc k c) r0 /\ c_fenced pc' r0 = c_fenced (cpc k c) r0 /\
                  c_arrL pc' r0 = c_arrL (cpc k c) r0 /\ c_arrR pc' r0 = c_arrR (cpc k c) r0 /\
                  cons_reading_raw pc' r0 = cons_reading_raw (cpc k c) r0) /\
      cons_wgmma_queued pc' = cons_wgmma_queued (cpc k c) /\
      cons_wgmma_pending pc' = cons_wgmma_pending (cpc k c) /\
      (forall s0, op_just_retired pc' s0 = op_just_retired (cpc k c) s0) /\
      (forall isB0 s0, op_just_written pc' isB0 s0 = op_just_written (cpc k c) isB0 s0) /\
      (forall s0, op_fenced_since_write pc' s0 = op_fenced_since_write (cpc k c) s0) /\
      (forall isB0, c_g_written pc' isB0 = c_g_written (cpc k c) isB0) /\
      (forall p0 isB0, vote_gen pc' p0 isB0 = vote_gen (cpc k c) p0 isB0) /\
      (forall t0 isB0, vote_pre_bar1 pc' t0 isB0 = vote_pre_bar1 (cpc k c) t0 isB0) /\
      cons_bulk_stage pc' = cons_bulk_stage (cpc k c)).
    { rewrite Epc; unfold pc'; destruct Hsub as [-> | [-> | ->]]; destruct Hsub' as [-> | [-> | ->]]; repeat split. }
    destruct Hproj_same as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11).
    clearbody st1.
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    exists ppc, cpc', 1; constructor;
      try (rewrite Mn; exact (ti_n_roles _ _ _ _ _ Hinv)); try (rewrite Ms; exact (ti_n_slots _ _ _ _ _ Hinv));
      try (rewrite Mth; exact (ti_threads _ _ _ _ _ Hinv)); try exact (ti_ppc_wf _ _ _ _ _ Hinv);
      try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq (tr_prod k0) rid) ltac:(clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [->|Hnek]; destruct (Nat.eqb_spec c0 c) as [->|Hnec]; cbn;
        [rewrite Nat.eqb_refl; symmetry; exact Hacts'
        |rewrite (proj2 (Nat.eqb_neq (tr_role k c0) rid) ltac:(clear - Hc Hc0 Hnec; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k c0 Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 rid) ltac:(clear - Hrid_lt Hr0; lia)); exact (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn;
        [split; [exact Ht | destruct Hsub' as [-> | [-> | ->]]; [exact I | exact I | exact (trp_Hcons_vote_post tp P Hpok k c t Hk Hc Ht)]]
        |exact (ti_cpc_wf _ _ _ _ _ Hinv k c0 Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros _; rewrite Mro, Mmb, Mba, Msyn, Munf; split_and; try exact Q1; try exact Q4; try exact Q11; try exact Q13.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [split; [reflexivity | discriminate] | exact (Q2 k c0 Hk0 Hc0) | exact (Q2 k0 c Hk0 Hc0) | exact (Q2 k0 c0 Hk0 Hc0)].
      + intros k0 Hk0; assert (Hb1 : forall c0, bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0))
          by (intro c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [exact S1 | reflexivity | reflexivity | reflexivity]);
        rewrite !Hb1; exact (Q3 k0 Hk0).
      + intros k0 r0 Hk0 Hr0; destruct (Q5 k0 r0 Hk0 Hr0) as (mbe & Embe & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
        assert (Hsame : forall k1 c1, c_arrL (cpc' k1 c1) r0 = c_arrL (cpc k1 c1) r0 /\ c_arrR (cpc' k1 c1) r0 = c_arrR (cpc k1 c1) r0 /\ c_fenced (cpc' k1 c1) r0 = c_fenced (cpc k1 c1) r0)
          by (intros k1 c1; unfold cpc'; destruct (Nat.eqb_spec k1 k) as [->|]; destruct (Nat.eqb_spec c1 c) as [->|]; cbn [andb]; [destruct (S2 r0) as (_ & A & B & C0 & _); repeat split; assumption | repeat split | repeat split | repeat split]).
        assert (Hsl_r : forall k1 x0, k1 < NC -> In x0 (tr_raw_stage_slots tp r0) -> es_slots st1 (tr_slot tp k1 x0) = es_slots st (tr_slot tp k1 x0))
          by (intros k1 x0 Hk1 Hx0; apply Hsl_other_kind; [exact Hk1 | exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0) | left; pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); lia]).
        exists mbe; split; [exact Embe | cbv zeta; split_and; try assumption].
        * intros c0 Hc0; rewrite (proj1 (Hsame k0 c0)), (proj1 (proj2 (Hsame (1 - k0) c0))); exact (E7 c0 Hc0).
        * rewrite (proj1 (Hsame k0 0)), (proj1 (Hsame k0 1)), (proj1 (proj2 (Hsame (1 - k0) 0))), (proj1 (proj2 (Hsame (1 - k0) 1))); exact E8.
        * intros c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0; rewrite (proj1 (Hsame k0 c0)) in Harr; rewrite (Hsl_r k0 x0 Hk0 Hx0); exact (E13 c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0).
        * intros Hcl c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0; assert (Hk1 : 1 - k0 < NC) by (unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia); rewrite (proj1 (proj2 (Hsame (1 - k0) c0))) in Harr; rewrite (Hsl_r (1 - k0) x0 Hk1 Hx0); exact (E14 Hcl c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0).
        * intros p' cvc0 Hp' Hcvc0; destruct (E15 p' cvc0 Hp' Hcvc0) as (A1 & A2 & A3); split_and; [exact A1 | |].
          -- intros c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (proj2 (proj2 (Hsame k0 c0))) in Hfen; rewrite (Hsl_r k0 x0 Hk0 Hx0); exact (A2 c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0).
          -- intros Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; assert (Hk1 : 1 - k0 < NC) by (unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia); rewrite (proj2 (proj2 (Hsame (1 - k0) c0))) in Hfen; rewrite (Hsl_r (1 - k0) x0 Hk1 Hx0); exact (A3 Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0).
      + intros k0 r0 Hk0 Hr0; destruct (Q6 k0 r0 Hk0 Hr0) as (mbf & Embf & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18).
        exists mbf; split; [exact Embf | cbv zeta; split_and; try assumption].
        intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite (proj1 (S2 r0)) | | |]; exact (F17 _ Hc0).
      + intros q0 s0 Hin; destruct (Q7 q0 s0 Hin) as (k0 & c0 & r0 & x0 & Hk0 & Hc0 & Hr0 & Eq0 & Es0 & Hx0 & Hrr).
        exists k0, c0, r0, x0; split_and; try assumption.
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite (proj2 (proj2 (proj2 (proj2 (S2 r0))))) | | |]; exact Hrr.
      + intros k0 r0 x0 Hk0 Hr0 Hx0; cbv zeta.
        assert (Esl_r : es_slots st1 (tr_slot tp k0 x0) = es_slots st (tr_slot tp k0 x0))
          by (apply Hsl_other_kind; [exact Hk0 | exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0) | left; pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); lia]).
        rewrite Esl_r; destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [Hsf Hq8]; split; [unfold slot_store_fenced, role_env; rewrite Esl_r, Mn; exact Hsf | exact Hq8].
      + intros k0 c0 s1 isB Hk0 Hc0 Hs1 ls s0 sl; unfold sl, s0; clear sl s0.
        assert (Eslo : es_slots st1 (tr_slot tp k0 ls) = es_slots st (tr_slot tp k0 ls))
          by (apply Hsl_other_kind; [exact Hk0 | exact (tr_op_slot_lt_S c0 s1 isB Hc0 Hs1) | left; pose proof (tr_op_slot_bounds c0 s1 isB Hc0 Hs1) as Hb; cbv zeta in Hb; lia]).
        rewrite Eslo; destruct (Q9 k0 c0 s1 isB Hk0 Hc0 Hs1) as (A1 & A2 & A3 & A4 & A5 & A6); fold ls in A1, A2, A3, A4, A5, A6.
        assert (Hsame : op_just_written (cpc' k0 c0) isB s1 = op_just_written (cpc k0 c0) isB s1 /\
                        op_fenced_since_write (cpc' k0 c0) s1 = op_fenced_since_write (cpc k0 c0) s1 /\
                        c_g_written (cpc' k0 c0) isB = c_g_written (cpc k0 c0) isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [split_and; [apply S6 | apply S7 | apply S8] | repeat split | repeat split | repeat split]).
        rewrite (proj1 Hsame), (proj1 (proj2 Hsame)), (proj2 (proj2 Hsame)); split_and; try assumption.
        * eapply owner_eq_wgmma_ext; [intros q0 _; rewrite Mro; reflexivity | exact A1].
        * intros rr re Hin; destruct (A6 rr re Hin) as (c' & Hc' & Err & Hle & Hdisj); exists c'; split_and; [exact Hc' | exact Err | exact Hle|].
          assert (Hq : cons_wgmma_queued (cpc' k0 c') = cons_wgmma_queued (cpc k0 c') /\ op_just_retired (cpc' k0 c') s1 = op_just_retired (cpc k0 c') s1)
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn [andb]; [split; [exact S3 | apply S5] | split; reflexivity | split; reflexivity | split; reflexivity]).
          rewrite (proj1 Hq), (proj2 Hq); exact Hdisj.
      + (* Vote slots *)
        intros k0 c0 p0 isB0 Hk0 Hc0 Hp0 ls sl; unfold sl; clear sl; rewrite Hsl_st1.
        assert (Hsame : vote_gen (cpc' k0 c0) p0 isB0 = vote_gen (cpc k0 c0) p0 isB0 /\
                        bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0) /\
                        forall t', vote_pre_bar1 (cpc' k0 c0) t' isB0 = vote_pre_bar1 (cpc k0 c0) t' isB0)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [split_and; [apply S9 | exact S1 | intro; apply S10] | repeat split | repeat split | repeat split]).
        rewrite (proj1 Hsame).
        destruct (Nat.eqb_spec (tr_slot tp k0 ls) s_v) as [Eeq | Hne_s].
        * destruct (tr_slot_inj k0 ls k ls_v (tr_vote_slot_lt_S c0 p0 isB0 Hc0 Hp0) Hls_lt Eeq) as [-> Eeq_l].
          destruct (tr_vote_slot_inj c0 p0 isB0 owner_c p_par isB_v Hc0 Hp0 Hoc Hpp Eeq_l) as (-> & -> & ->).
          rewrite Hvg_oc; exists stmp, ((rid, length (es_syncs st)) :: rds); split_and; [reflexivity | exact Hstmp | rewrite (proj2 (proj2 Hsame)); exact Hpre|].
          intros rr rsmp [Hin | Hin].
          -- injection Hin as <- <-; rewrite (proj1 (proj2 Hsame)), Hb1_oc; split_and; [lia | exists c; split; [exact Hc | reflexivity] | lia].
          -- rewrite (proj1 (proj2 Hsame)); exact (Hrds rr rsmp Hin).
        * pose proof (Q10 k0 c0 p0 isB0 Hk0 Hc0 Hp0) as Q10'; cbv zeta in Q10'; fold ls in Q10'.
          destruct (vote_gen (cpc k0 c0) p0 isB0) as [|t']; [exact Q10'|].
          destruct Q10' as (stmp0 & rds0 & Esl & Hstmp0 & Hpre0 & Hrds0); exists stmp0, rds0; split_and; [exact Esl | exact Hstmp0 | rewrite (proj2 (proj2 Hsame)); exact Hpre0 | rewrite (proj1 (proj2 Hsame)); exact Hrds0].
      + intros k0 c0 Hk0 Hc0; cbv zeta.
        assert (Eslb : es_slots st1 (tr_bulk_slot tp k0 c0) = es_slots st (tr_bulk_slot tp k0 c0))
          by (unfold tr_bulk_slot; apply Hsl_other_kind; [exact Hk0 | pose proof (tr_bulk_slot_bounds c0 Hc0); unfold S_, tr_S, SR, OP in *; lia | right; pose proof (tr_bulk_slot_bounds c0 Hc0); lia]).
        rewrite Eslb; destruct (Q12 k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb];
          [rewrite S3, S4, S11; split_and; try assumption
          |split_and; try assumption | split_and; try assumption | split_and; try assumption].
        * intros t0 ck0 sub0 Hpc0; unfold pc' in Hpc0; discriminate.
        * intros t0 ck0 rem0 Hpc0; unfold pc' in Hpc0; discriminate.
        * intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (proj1 (proj2 (S2 r0))) in Hfen; rewrite Hsl_other_kind by (try exact Hk; try exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0); left; pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); lia); exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
        * intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Hsl_other_kind by (try exact Hk; try exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0); left; pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); lia); exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
        * intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Hsl_other_kind by (try exact Hk0; try exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0); left; pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); lia); exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
        * intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Hsl_other_kind by (try exact Hk0; try exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0); left; pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); lia); exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
  Qed.

  (** Helper: [ActBulkWait rid 0] at [TEIBulkWait] or [TCPTailBulkWait]. *)
  Lemma tr_inv_p1_cons_bulk_wait : forall st p ppc cpc k c pc' rest,
    tr_inv_body st p ppc cpc 1 ->
    k < NC -> c < 2 ->
    ((exists t wr_sc post_sc rem_its, t < T /\ cpc k c = TCPEpi t (Some (TEIBulkWait wr_sc post_sc)) rem_its /\ pc' = TCPEpi t (Some (TEIBulkBar1 wr_sc post_sc)) rem_its) \/
     (cpc k c = TCPTailBulkWait /\ pc' = TCPPost (trp_cons_post P k c))) ->
    cons_pc_acts k c pc' = rest ->
    epoch_step_outcome st (ActBulkWait (tr_role k c) 0) <> StepErr /\
    (forall st', epoch_step st (ActBulkWait (tr_role k c) 0) = Some st' ->
      tr_inv st' (set_prog p (tr_role k c) rest)).
  Proof.
    intros st p ppc cpc k c pc' rest Hinv Hk Hc Hcases Hacts'.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    set (rid := tr_role k c). set (bslot := tr_bulk_slot tp k c).
    assert (Hrid_lt : rid < NC * tr_n_roles_cta) by (unfold rid, tr_role, tr_n_roles_cta; lia).
    assert (Hwf_act : act_wf st (ActBulkWait rid 0) = true)
      by (apply (tr_act_wf_simple tp st (ActBulkWait rid 0) (ti_n_roles _ _ _ _ _ Hinv) (ti_n_slots _ _ _ _ _ Hinv) (ti_threads _ _ _ _ _ Hinv)); exact Hrid_lt).
    assert (Hbs0 : cons_bulk_stage (cpc k c) = 0)
      by (destruct Hcases as [(t & wr & post & rem & _ & -> & _) | [-> _]]; reflexivity).
    assert (Hproj :
      cpc_wf k c pc' /\ tcp_in_init pc' = false /\ (tr_clustered tp = true -> pc' <> TCPDone) /\
      bar1_epoch pc' = bar1_epoch (cpc k c) /\
      (forall r0, c_entered pc' r0 = c_entered (cpc k c) r0 /\ c_fenced pc' r0 = c_fenced (cpc k c) r0 /\
                  c_arrL pc' r0 = c_arrL (cpc k c) r0 /\ c_arrR pc' r0 = c_arrR (cpc k c) r0 /\
                  cons_reading_raw pc' r0 = cons_reading_raw (cpc k c) r0) /\
      cons_wgmma_queued pc' = cons_wgmma_queued (cpc k c) /\
      cons_wgmma_pending pc' = cons_wgmma_pending (cpc k c) /\
      (forall s0, op_just_retired pc' s0 = op_just_retired (cpc k c) s0) /\
      (forall isB0 s0, op_just_written pc' isB0 s0 = op_just_written (cpc k c) isB0 s0) /\
      (forall s0, op_fenced_since_write pc' s0 = op_fenced_since_write (cpc k c) s0) /\
      (forall isB0, c_g_written pc' isB0 = c_g_written (cpc k c) isB0) /\
      (forall p0 isB0, vote_gen pc' p0 isB0 = vote_gen (cpc k c) p0 isB0) /\
      (forall t0 isB0, vote_pre_bar1 pc' t0 isB0 = vote_pre_bar1 (cpc k c) t0 isB0) /\
      (cons_bulk_stage pc' = 0 \/ cons_bulk_stage pc' = 1)).
    { pose proof (ti_cpc_wf _ _ _ _ _ Hinv k c Hk Hc) as Hwfkc.
      destruct Hcases as [(t & wr & post & rem & Ht & Epc & ->) | [Epc ->]]; rewrite Epc in Hwfkc |- *;
        split_and; try exact Hwfkc; try (exact (trp_Hcons_post tp P Hpok k c Hk Hc));
        try reflexivity; try discriminate; try (intros; repeat split); try (left; reflexivity); try (right; reflexivity). }
    destruct Hproj as (Hwf' & Hni' & Hnd' & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & Hbs').
    destruct (Q12 k c Hk Hc) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8); fold rid bslot in K1, K2, K3, K4, K5, K6, K7, K8.
    rewrite Hbs0 in K8; destruct K8 as [Hbp_nil [[Hbq_nil [Hbo Hbp]] | [Hbq_one [Hbo Hbp]]]].
    - (* Queue empty: only rs_vc bumped by vc_inc rid *)
      set (rs := es_roles st rid).
      set (vc' := vc_inc rid (rs_vc rs)).
      set (rs' := mk_role_state vc' (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs)
                    (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs) [] []).
      set (st1 := upd_role st rid rs').
      assert (Hstep : epoch_step st (ActBulkWait rid 0) = Some st1).
      { unfold epoch_step; rewrite Hwf_act; cbn [epoch_step_core]; unfold st1, rs', vc', rs; cbv zeta; fold rid; rewrite Hbq_nil, Hbp_nil; reflexivity. }
      split; [apply (epoch_step_outcome_of_some _ _ st1 Hstep)|].
      intros st' Hst'; rewrite Hstep in Hst'; injection Hst' as <-.
      assert (Hmeta1 : es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
                       es_role_threads st1 = es_role_threads st /\ es_slots st1 = es_slots st /\
                       es_mbars st1 = es_mbars st /\ es_bars st1 = es_bars st /\
                       es_syncs st1 = es_syncs st /\ es_unfenced st1 = es_unfenced st)
        by (unfold st1; repeat split).
      destruct Hmeta1 as (Mn & Ms & Mth & Msl & Mmb & Mba & Msyn & Munf).
      assert (Hvc_ge : forall q r0, rs_vc (es_roles st q) r0 <= rs_vc (es_roles st1 q) r0).
      { intros q r0; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q rid) as [->|]; [apply vc_inc_ge | lia]. }
      assert (Hro_eq : forall q,
        rs_wgmma_queue (es_roles st1 q) = rs_wgmma_queue (es_roles st q) /\
        rs_wgmma_pending_smem (es_roles st1 q) = rs_wgmma_pending_smem (es_roles st q) /\
        rs_wgmma_pending_regs (es_roles st1 q) = rs_wgmma_pending_regs (es_roles st q) /\
        rs_wgmma_touched_regs (es_roles st1 q) = rs_wgmma_touched_regs (es_roles st q) /\
        rs_bulk_queue (es_roles st1 q) = rs_bulk_queue (es_roles st q) /\
        rs_bulk_pending (es_roles st1 q) = rs_bulk_pending (es_roles st q) /\
        wgq_of (es_roles st1 q) = wgq_of (es_roles st q) /\
        (q <> rid -> es_roles st1 q = es_roles st q)).
      { intro q; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q rid) as [->|];
          [unfold rs', rs, wgq_of; rewrite Hbq_nil, Hbp_nil; repeat split; intro H; exfalso; exact (H eq_refl) | repeat split]. }
      clearbody st1.
      set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
      exists ppc, cpc', 1; constructor;
        try (rewrite Mn; exact (ti_n_roles _ _ _ _ _ Hinv)); try (rewrite Ms; exact (ti_n_slots _ _ _ _ _ Hinv));
        try (rewrite Mth; exact (ti_threads _ _ _ _ _ Hinv)); try exact (ti_ppc_wf _ _ _ _ _ Hinv);
        try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
      + intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq (tr_prod k0) rid) ltac:(clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
      + intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [->|Hnek]; destruct (Nat.eqb_spec c0 c) as [->|Hnec]; cbn;
          [rewrite Nat.eqb_refl; symmetry; exact Hacts'
          |rewrite (proj2 (Nat.eqb_neq (tr_role k c0) rid) ltac:(clear - Hc Hc0 Hnec; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k c0 Hk0 Hc0)
          |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c Hk0 Hc0)
          |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
      + intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 rid) ltac:(clear - Hrid_lt Hr0; lia)); exact (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [exact Hwf' | exact (ti_cpc_wf _ _ _ _ _ Hinv k c0 Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
      + intros _; rewrite Msl, Mmb, Mba, Msyn, Munf; split_and; try exact Q1; try exact Q4; try exact Q13.
        * intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [split; assumption | exact (Q2 k c0 Hk0 Hc0) | exact (Q2 k0 c Hk0 Hc0) | exact (Q2 k0 c0 Hk0 Hc0)].
        * intros k0 Hk0; assert (Hb1 : forall c0, bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0))
            by (intro c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [exact S1 | reflexivity | reflexivity | reflexivity]);
          rewrite !Hb1; exact (Q3 k0 Hk0).
        * intros k0 r0 Hk0 Hr0; destruct (Q5 k0 r0 Hk0 Hr0) as (mbe & Embe & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
          assert (Hsame : forall k1 c1, c_arrL (cpc' k1 c1) r0 = c_arrL (cpc k1 c1) r0 /\ c_arrR (cpc' k1 c1) r0 = c_arrR (cpc k1 c1) r0 /\ c_fenced (cpc' k1 c1) r0 = c_fenced (cpc k1 c1) r0)
            by (intros k1 c1; unfold cpc'; destruct (Nat.eqb_spec k1 k) as [->|]; destruct (Nat.eqb_spec c1 c) as [->|]; cbn [andb]; [destruct (S2 r0) as (_ & A & B & C0 & _); repeat split; assumption | repeat split | repeat split | repeat split]).
          exists mbe; split; [exact Embe | cbv zeta; split_and; try assumption].
          -- intros q0 Hq0; eapply mbar_visible_to_mono; [exact (Hvc_ge q0) | exact (E6 q0 Hq0)].
          -- intros c0 Hc0; rewrite (proj1 (Hsame k0 c0)), (proj1 (proj2 (Hsame (1 - k0) c0))); exact (E7 c0 Hc0).
          -- rewrite (proj1 (Hsame k0 0)), (proj1 (Hsame k0 1)), (proj1 (proj2 (Hsame (1 - k0) 0))), (proj1 (proj2 (Hsame (1 - k0) 1))); exact E8.
          -- intros c0 Hc0 Harr; rewrite (proj1 (Hsame k0 c0)) in Harr; exact (E13 c0 Hc0 Harr).
          -- intros Hcl c0 Hc0 Harr; rewrite (proj1 (proj2 (Hsame (1 - k0) c0))) in Harr; exact (E14 Hcl c0 Hc0 Harr).
          -- intros p' cvc0 Hp' Hcvc0; destruct (E15 p' cvc0 Hp' Hcvc0) as (A1 & A2 & A3); split_and.
             ++ intros Hst0 Hsp q0; eapply Nat.le_trans; [exact (A1 Hst0 Hsp q0) | apply Hvc_ge].
             ++ intros c0 Hc0 Hfen; rewrite (proj2 (proj2 (Hsame k0 c0))) in Hfen; exact (A2 c0 Hc0 Hfen).
             ++ intros Hcl c0 Hc0 Hfen; rewrite (proj2 (proj2 (Hsame (1 - k0) c0))) in Hfen; exact (A3 Hcl c0 Hc0 Hfen).
        * intros k0 r0 Hk0 Hr0; destruct (Q6 k0 r0 Hk0 Hr0) as (mbf & Embf & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18).
          exists mbf; split; [exact Embf | cbv zeta; split_and; try assumption].
          -- intros q0 Hq0; eapply mbar_visible_to_mono; [exact (Hvc_ge q0) | exact (F3 q0 Hq0)].
          -- intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite (proj1 (S2 r0)) | | |]; exact (F17 _ Hc0).
        * intros q0 s0 Hin; destruct (Q7 q0 s0 Hin) as (k0 & c0 & r0 & x0 & Hk0 & Hc0 & Hr0 & Eq0 & Es0 & Hx0 & Hrr).
          exists k0, c0, r0, x0; split_and; try assumption.
          unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite (proj2 (proj2 (proj2 (proj2 (S2 r0))))) | | |]; exact Hrr.
        * intros k0 r0 x0 Hk0 Hr0 Hx0; cbv zeta; destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [Hsf Hq8]; split.
          -- unfold slot_store_fenced, role_env; rewrite Msl, Mn; exact Hsf.
          -- intros mbf Embf; cbv zeta; destruct (Hq8 mbf Embf) as [A1 A2]; split.
             ++ intros Hlc; destruct (A1 Hlc) as (B1 & B2 & B3); split_and; [exact B1 | exact B2 | intros e0 He0; eapply Nat.le_trans; [exact (B3 e0 He0) | apply Hvc_ge]].
             ++ intros Hlc; destruct (A2 Hlc) as [A2a A2b]; split; [exact A2a|].
                intros p' Ep'; destruct (A2b p' Ep') as (B1 & B2 & (e0 & B3a & B3b & B3c) & B4); split_and; [exact B1 | exact B2 | |].
                ** exists e0; split_and; [exact B3a | eapply Nat.le_trans; [exact B3b | apply Hvc_ge] | exact B3c].
                ** intros rr re Hin; destruct (B4 rr re Hin) as (c' & Hc' & Err & Hle); exists c'; split_and; [exact Hc' | exact Err | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]].
        * intros k0 c0 s1 isB Hk0 Hc0 Hs1 ls s0 sl; unfold sl, s0; clear sl s0.
          destruct (Q9 k0 c0 s1 isB Hk0 Hc0 Hs1) as (A1 & A2 & A3 & A4 & A5 & A6); fold ls in A1, A2, A3, A4, A5, A6.
          assert (Hsame : op_just_written (cpc' k0 c0) isB s1 = op_just_written (cpc k0 c0) isB s1 /\
                          op_fenced_since_write (cpc' k0 c0) s1 = op_fenced_since_write (cpc k0 c0) s1 /\
                          c_g_written (cpc' k0 c0) isB = c_g_written (cpc k0 c0) isB)
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [split_and; [apply S6 | apply S7 | apply S8] | repeat split | repeat split | repeat split]).
          rewrite (proj1 Hsame), (proj1 (proj2 Hsame)), (proj2 (proj2 Hsame)); split_and; try exact A3.
          -- eapply owner_eq_wgmma_ext; [|exact A1]; intros q0 _; rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (Hro_eq q0)))))))); reflexivity.
          -- intros wr we Hw; destruct (A2 wr we Hw) as [-> Hle]; split; [reflexivity | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]].
          -- intros Hj; destruct (A4 Hj) as [(we & Ew & Hle) Hp]; split; [exists we; split; [exact Ew | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]] | exact Hp].
          -- intros Hj; destruct (A5 Hj) as [Hp Hw]; split; [exact Hp | intros we Ew; destruct (Hw we Ew) as [Hp2 Hle]; split; [exact Hp2 | intros c' Hc'; eapply Nat.le_trans; [exact (Hle c' Hc') | apply Hvc_ge]]].
          -- intros rr re Hin; destruct (A6 rr re Hin) as (c' & Hc' & Err & Hle & Hdisj); exists c'; split_and; [exact Hc' | exact Err | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]|].
             assert (Hq : cons_wgmma_queued (cpc' k0 c') = cons_wgmma_queued (cpc k0 c') /\ op_just_retired (cpc' k0 c') s1 = op_just_retired (cpc k0 c') s1)
               by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn [andb]; [split; [exact S3 | apply S5] | split; reflexivity | split; reflexivity | split; reflexivity]).
             rewrite (proj1 Hq), (proj2 Hq); destruct Hdisj as [H1 | [H2 | H3]]; [left; exact H1 | right; left; exact H2 | right; right; intros c2 Hc2; eapply Nat.le_trans; [exact (H3 c2 Hc2) | apply Hvc_ge]].
        * intros k0 c0 p_par isB Hk0 Hc0 Hpp ls sl; unfold sl; clear sl.
          pose proof (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp) as Q10'; cbv zeta in Q10'; fold ls in Q10'.
          assert (Hsame : vote_gen (cpc' k0 c0) p_par isB = vote_gen (cpc k0 c0) p_par isB /\
                          bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0) /\
                          forall t', vote_pre_bar1 (cpc' k0 c0) t' isB = vote_pre_bar1 (cpc k0 c0) t' isB)
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [split_and; [apply S9 | exact S1 | intro; apply S10] | repeat split | repeat split | repeat split]).
          rewrite (proj1 Hsame); destruct (vote_gen (cpc k0 c0) p_par isB) as [|t']; [exact Q10'|].
          destruct Q10' as (stmp & rds & Esl & Hstmp & Hpre & Hrds); exists stmp, rds; split_and; [exact Esl | exact Hstmp | rewrite (proj2 (proj2 Hsame)); exact Hpre | rewrite (proj1 (proj2 Hsame)); exact Hrds].
        * intros k0 Hk0; cbv zeta; rewrite (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (Hro_eq (tr_prod k0))))))))) by (unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia); exact (Q11 k0 Hk0).
        * intros k0 c0 Hk0 Hc0; cbv zeta; destruct (Q12 k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
          destruct (Hro_eq (tr_role k0 c0)) as (R1 & R2 & R3 & R4 & R5 & R6 & _ & Roth).
          rewrite R1, R2, R3, R4, R5, R6.
          destruct (Nat.eq_dec (tr_role k0 c0) rid) as [Eeq | Hne0].
          -- assert (Ekc : k0 = k /\ c0 = c) by (clear - Hc Hc0 Eeq; unfold rid, tr_role, tr_n_roles_cta in *; lia); destruct Ekc as [-> ->].
             assert (Epc' : cpc' k c = pc') by (unfold cpc'; rewrite !Nat.eqb_refl; reflexivity).
             rewrite Epc', S3, S4; split_and; try assumption.
             ++ intros t0 ck0 sub0 Hpc0; destruct Hcases as [(t & wr & post & rem & _ & _ & Ep') | [_ Ep']]; rewrite Ep' in Hpc0; discriminate.
             ++ intros t0 ck0 rem0 Hpc0; destruct Hcases as [(t & wr & post & rem & _ & _ & Ep') | [_ Ep']]; rewrite Ep' in Hpc0; discriminate.
             ++ intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (proj1 (proj2 (S2 r0))) in Hfen; eapply raw_slot_vc_dom_mono; [apply Hvc_ge | exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0)].
             ++ intros wr we Hw; destruct (C6 wr we Hw) as [-> Hle]; split; [reflexivity | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]].
             ++ intros rr re Hin; destruct (C7 rr re Hin) as [-> Hle]; split; [reflexivity | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]].
             ++ fold rid bslot; destruct Hbs' as [-> | ->]; [split; [exact Hbp_nil | left; split_and; assumption] | split_and; assumption].
          -- assert (Epc' : cpc' k0 c0 = cpc k0 c0) by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; try reflexivity; exfalso; apply Hne0; unfold rid; congruence).
             rewrite Epc', Roth by exact Hne0; split_and; try assumption.
    - (* Queue = [[bslot]]: retires bslot, bumps rs_vc rid, clears rs_bulk_queue *)
      set (rs := es_roles st rid).
      set (vc' := vc_inc rid (rs_vc rs)).
      set (rs' := mk_role_state vc' (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs)
                    (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs) [] []).
      set (sl_b := es_slots st bslot).
      set (sl_b' := mk_slot_record (sl_writer sl_b) (epoch_pair_add rid (vc' rid) (sl_readers sl_b)) (sl_proxy sl_b) OwnerNone).
      set (st1 := upd_slot (upd_role st rid rs') bslot sl_b').
      assert (Hstep : epoch_step st (ActBulkWait rid 0) = Some st1).
      { unfold epoch_step; rewrite Hwf_act; cbn [epoch_step_core]; unfold st1, sl_b', sl_b, rs', vc', rs; cbv zeta; fold rid bslot; rewrite Hbq_one, Hbp_nil; cbn [length Nat.sub firstn skipn concat app fold_left nat_in_list es_slots upd_role]; rewrite Hbo, Nat.eqb_refl; reflexivity. }
      split; [apply (epoch_step_outcome_of_some _ _ st1 Hstep)|].
      intros st' Hst'; rewrite Hstep in Hst'; injection Hst' as <-.
      assert (Hmeta1 : es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
                       es_role_threads st1 = es_role_threads st /\ es_mbars st1 = es_mbars st /\
                       es_bars st1 = es_bars st /\ es_syncs st1 = es_syncs st /\ es_unfenced st1 = es_unfenced st)
        by (unfold st1; repeat split).
      destruct Hmeta1 as (Mn & Ms & Mth & Mmb & Mba & Msyn & Munf).
      assert (Hvc_ge : forall q r0, rs_vc (es_roles st q) r0 <= rs_vc (es_roles st1 q) r0).
      { intros q r0; unfold st1; cbn [es_roles upd_slot upd_role]; destruct (Nat.eqb_spec q rid) as [->|]; [apply vc_inc_ge | lia]. }
      assert (Hvc_rid : rs_vc (es_roles st1 rid) rid = vc' rid)
        by (unfold st1; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; reflexivity).
      assert (Hro_eq : forall q,
        rs_wgmma_queue (es_roles st1 q) = rs_wgmma_queue (es_roles st q) /\
        rs_wgmma_pending_smem (es_roles st1 q) = rs_wgmma_pending_smem (es_roles st q) /\
        rs_wgmma_pending_regs (es_roles st1 q) = rs_wgmma_pending_regs (es_roles st q) /\
        rs_wgmma_touched_regs (es_roles st1 q) = rs_wgmma_touched_regs (es_roles st q) /\
        wgq_of (es_roles st1 q) = wgq_of (es_roles st q) /\
        (q <> rid -> es_roles st1 q = es_roles st q)).
      { intro q; unfold st1; cbn [es_roles upd_slot upd_role]; destruct (Nat.eqb_spec q rid) as [->|];
          [unfold rs', rs, wgq_of; repeat split; intro H; exfalso; exact (H eq_refl) | repeat split]. }
      assert (Hbulk_rid : rs_bulk_queue (es_roles st1 rid) = [] /\ rs_bulk_pending (es_roles st1 rid) = [])
        by (unfold st1; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; split; reflexivity).
      assert (Hsl_st1 : forall s0, es_slots st1 s0 = if s0 =? bslot then sl_b' else es_slots st s0)
        by (intro s0; unfold st1; cbn [es_slots upd_slot upd_role]; reflexivity).
      assert (Hbl_lt : tr_bulk_loc tp c < S_) by (pose proof (tr_bulk_slot_bounds c Hc); unfold S_, tr_S, SR, OP in *; lia).
      assert (Hsl_non_bulk : forall k0 x0, k0 < NC -> x0 < S_ -> x0 < 3 * SR + 4 * OP + 8 ->
        es_slots st1 (tr_slot tp k0 x0) = es_slots st (tr_slot tp k0 x0)).
      { intros k0 x0 Hk0 Hx0 Hlt; rewrite Hsl_st1; destruct (Nat.eqb_spec (tr_slot tp k0 x0) bslot) as [Heq|]; [|reflexivity].
        destruct (tr_slot_inj k0 x0 k (tr_bulk_loc tp c) Hx0 Hbl_lt Heq) as [_ ->]; pose proof (tr_bulk_slot_bounds c Hc); lia. }
      clearbody st1.
      set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
      exists ppc, cpc', 1; constructor;
        try (rewrite Mn; exact (ti_n_roles _ _ _ _ _ Hinv)); try (rewrite Ms; exact (ti_n_slots _ _ _ _ _ Hinv));
        try (rewrite Mth; exact (ti_threads _ _ _ _ _ Hinv)); try exact (ti_ppc_wf _ _ _ _ _ Hinv);
        try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
      + intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq (tr_prod k0) rid) ltac:(clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
      + intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [->|Hnek]; destruct (Nat.eqb_spec c0 c) as [->|Hnec]; cbn;
          [rewrite Nat.eqb_refl; symmetry; exact Hacts'
          |rewrite (proj2 (Nat.eqb_neq (tr_role k c0) rid) ltac:(clear - Hc Hc0 Hnec; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k c0 Hk0 Hc0)
          |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c Hk0 Hc0)
          |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
      + intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 rid) ltac:(clear - Hrid_lt Hr0; lia)); exact (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [exact Hwf' | exact (ti_cpc_wf _ _ _ _ _ Hinv k c0 Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
      + intros _; rewrite Mmb, Mba, Msyn, Munf; split_and; try exact Q1; try exact Q4; try exact Q13.
        * intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [split; assumption | exact (Q2 k c0 Hk0 Hc0) | exact (Q2 k0 c Hk0 Hc0) | exact (Q2 k0 c0 Hk0 Hc0)].
        * intros k0 Hk0; assert (Hb1 : forall c0, bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0))
            by (intro c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [exact S1 | reflexivity | reflexivity | reflexivity]);
          rewrite !Hb1; exact (Q3 k0 Hk0).
        * intros k0 r0 Hk0 Hr0; destruct (Q5 k0 r0 Hk0 Hr0) as (mbe & Embe & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
          assert (Hsame : forall k1 c1, c_arrL (cpc' k1 c1) r0 = c_arrL (cpc k1 c1) r0 /\ c_arrR (cpc' k1 c1) r0 = c_arrR (cpc k1 c1) r0 /\ c_fenced (cpc' k1 c1) r0 = c_fenced (cpc k1 c1) r0)
            by (intros k1 c1; unfold cpc'; destruct (Nat.eqb_spec k1 k) as [->|]; destruct (Nat.eqb_spec c1 c) as [->|]; cbn [andb]; [destruct (S2 r0) as (_ & A & B & C0 & _); repeat split; assumption | repeat split | repeat split | repeat split]).
          assert (Hsl_r : forall k1 x0, k1 < NC -> In x0 (tr_raw_stage_slots tp r0) -> es_slots st1 (tr_slot tp k1 x0) = es_slots st (tr_slot tp k1 x0))
            by (intros k1 x0 Hk1 Hx0; apply Hsl_non_bulk; [exact Hk1 | exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0) | pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); lia]).
          exists mbe; split; [exact Embe | cbv zeta; split_and; try assumption].
          -- intros q0 Hq0; eapply mbar_visible_to_mono; [exact (Hvc_ge q0) | exact (E6 q0 Hq0)].
          -- intros c0 Hc0; rewrite (proj1 (Hsame k0 c0)), (proj1 (proj2 (Hsame (1 - k0) c0))); exact (E7 c0 Hc0).
          -- rewrite (proj1 (Hsame k0 0)), (proj1 (Hsame k0 1)), (proj1 (proj2 (Hsame (1 - k0) 0))), (proj1 (proj2 (Hsame (1 - k0) 1))); exact E8.
          -- intros c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0; rewrite (proj1 (Hsame k0 c0)) in Harr; rewrite (Hsl_r k0 x0 Hk0 Hx0); exact (E13 c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0).
          -- intros Hcl c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0; assert (Hk1 : 1 - k0 < NC) by (unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia); rewrite (proj1 (proj2 (Hsame (1 - k0) c0))) in Harr; rewrite (Hsl_r (1 - k0) x0 Hk1 Hx0); exact (E14 Hcl c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0).
          -- intros p' cvc0 Hp' Hcvc0; destruct (E15 p' cvc0 Hp' Hcvc0) as (A1 & A2 & A3); split_and.
             ++ intros Hst0 Hsp q0; eapply Nat.le_trans; [exact (A1 Hst0 Hsp q0) | apply Hvc_ge].
             ++ intros c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (proj2 (proj2 (Hsame k0 c0))) in Hfen; rewrite (Hsl_r k0 x0 Hk0 Hx0); exact (A2 c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0).
             ++ intros Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; assert (Hk1 : 1 - k0 < NC) by (unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia); rewrite (proj2 (proj2 (Hsame (1 - k0) c0))) in Hfen; rewrite (Hsl_r (1 - k0) x0 Hk1 Hx0); exact (A3 Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0).
        * intros k0 r0 Hk0 Hr0; destruct (Q6 k0 r0 Hk0 Hr0) as (mbf & Embf & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18).
          exists mbf; split; [exact Embf | cbv zeta; split_and; try assumption].
          -- intros q0 Hq0; eapply mbar_visible_to_mono; [exact (Hvc_ge q0) | exact (F3 q0 Hq0)].
          -- intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite (proj1 (S2 r0)) | | |]; exact (F17 _ Hc0).
        * intros q0 s0 Hin; destruct (Q7 q0 s0 Hin) as (k0 & c0 & r0 & x0 & Hk0 & Hc0 & Hr0 & Eq0 & Es0 & Hx0 & Hrr).
          exists k0, c0, r0, x0; split_and; try assumption.
          unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite (proj2 (proj2 (proj2 (proj2 (S2 r0))))) | | |]; exact Hrr.
        * intros k0 r0 x0 Hk0 Hr0 Hx0; cbv zeta.
          assert (Esl_r : es_slots st1 (tr_slot tp k0 x0) = es_slots st (tr_slot tp k0 x0))
            by (apply Hsl_non_bulk; [exact Hk0 | exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0) | pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); lia]).
          rewrite Esl_r; destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [Hsf Hq8]; split.
          -- unfold slot_store_fenced, role_env; rewrite Esl_r, Mn; exact Hsf.
          -- intros mbf Embf; cbv zeta; destruct (Hq8 mbf Embf) as [A1 A2]; split.
             ++ intros Hlc; destruct (A1 Hlc) as (B1 & B2 & B3); split_and; [exact B1 | exact B2 | intros e0 He0; eapply Nat.le_trans; [exact (B3 e0 He0) | apply Hvc_ge]].
             ++ intros Hlc; destruct (A2 Hlc) as [A2a A2b]; split; [exact A2a|].
                intros p' Ep'; destruct (A2b p' Ep') as (B1 & B2 & (e0 & B3a & B3b & B3c) & B4); split_and; [exact B1 | exact B2 | |].
                ** exists e0; split_and; [exact B3a | eapply Nat.le_trans; [exact B3b | apply Hvc_ge] | exact B3c].
                ** intros rr re Hin; destruct (B4 rr re Hin) as (c' & Hc' & Err & Hle); exists c'; split_and; [exact Hc' | exact Err | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]].
        * intros k0 c0 s1 isB Hk0 Hc0 Hs1 ls s0 sl; unfold sl, s0; clear sl s0.
          assert (Eslo : es_slots st1 (tr_slot tp k0 ls) = es_slots st (tr_slot tp k0 ls))
            by (apply Hsl_non_bulk; [exact Hk0 | exact (tr_op_slot_lt_S c0 s1 isB Hc0 Hs1) | pose proof (tr_op_slot_bounds c0 s1 isB Hc0 Hs1) as Hb; cbv zeta in Hb; lia]).
          rewrite Eslo; destruct (Q9 k0 c0 s1 isB Hk0 Hc0 Hs1) as (A1 & A2 & A3 & A4 & A5 & A6); fold ls in A1, A2, A3, A4, A5, A6.
          assert (Hsame : op_just_written (cpc' k0 c0) isB s1 = op_just_written (cpc k0 c0) isB s1 /\
                          op_fenced_since_write (cpc' k0 c0) s1 = op_fenced_since_write (cpc k0 c0) s1 /\
                          c_g_written (cpc' k0 c0) isB = c_g_written (cpc k0 c0) isB)
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [split_and; [apply S6 | apply S7 | apply S8] | repeat split | repeat split | repeat split]).
          rewrite (proj1 Hsame), (proj1 (proj2 Hsame)), (proj2 (proj2 Hsame)); split_and; try exact A3.
          -- eapply owner_eq_wgmma_ext; [|exact A1]; intros q0 _; rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (Hro_eq q0)))))); reflexivity.
          -- intros wr we Hw; destruct (A2 wr we Hw) as [-> Hle]; split; [reflexivity | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]].
          -- intros Hj; destruct (A4 Hj) as [(we & Ew & Hle) Hp]; split; [exists we; split; [exact Ew | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]] | exact Hp].
          -- intros Hj; destruct (A5 Hj) as [Hp Hw]; split; [exact Hp | intros we Ew; destruct (Hw we Ew) as [Hp2 Hle]; split; [exact Hp2 | intros c' Hc'; eapply Nat.le_trans; [exact (Hle c' Hc') | apply Hvc_ge]]].
          -- intros rr re Hin; destruct (A6 rr re Hin) as (c' & Hc' & Err & Hle & Hdisj); exists c'; split_and; [exact Hc' | exact Err | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]|].
             assert (Hq : cons_wgmma_queued (cpc' k0 c') = cons_wgmma_queued (cpc k0 c') /\ op_just_retired (cpc' k0 c') s1 = op_just_retired (cpc k0 c') s1)
               by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn [andb]; [split; [exact S3 | apply S5] | split; reflexivity | split; reflexivity | split; reflexivity]).
             rewrite (proj1 Hq), (proj2 Hq); destruct Hdisj as [H1 | [H2 | H3]]; [left; exact H1 | right; left; exact H2 | right; right; intros c2 Hc2; eapply Nat.le_trans; [exact (H3 c2 Hc2) | apply Hvc_ge]].
        * intros k0 c0 p_par isB Hk0 Hc0 Hpp ls sl; unfold sl; clear sl.
          assert (Eslv : es_slots st1 (tr_slot tp k0 ls) = es_slots st (tr_slot tp k0 ls))
            by (apply Hsl_non_bulk; [exact Hk0 | exact (tr_vote_slot_lt_S c0 p_par isB Hc0 Hpp) | pose proof (tr_vote_slot_bounds c0 p_par isB Hc0 Hpp) as Hb; cbv zeta in Hb; lia]).
          rewrite Eslv; pose proof (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp) as Q10'; cbv zeta in Q10'; fold ls in Q10'.
          assert (Hsame : vote_gen (cpc' k0 c0) p_par isB = vote_gen (cpc k0 c0) p_par isB /\
                          bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0) /\
                          forall t', vote_pre_bar1 (cpc' k0 c0) t' isB = vote_pre_bar1 (cpc k0 c0) t' isB)
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [split_and; [apply S9 | exact S1 | intro; apply S10] | repeat split | repeat split | repeat split]).
          rewrite (proj1 Hsame); destruct (vote_gen (cpc k0 c0) p_par isB) as [|t']; [exact Q10'|].
          destruct Q10' as (stmp & rds & Esl & Hstmp & Hpre & Hrds); exists stmp, rds; split_and; [exact Esl | exact Hstmp | rewrite (proj2 (proj2 Hsame)); exact Hpre | rewrite (proj1 (proj2 Hsame)); exact Hrds].
        * intros k0 Hk0; cbv zeta; rewrite (proj2 (proj2 (proj2 (proj2 (proj2 (Hro_eq (tr_prod k0))))))) by (unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia); exact (Q11 k0 Hk0).
        * intros k0 c0 Hk0 Hc0; cbv zeta; destruct (Q12 k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
          destruct (Hro_eq (tr_role k0 c0)) as (R1 & R2 & R3 & R4 & _ & Roth).
          destruct (Nat.eq_dec (tr_role k0 c0) rid) as [Eeq | Hne0].
          -- assert (Ekc : k0 = k /\ c0 = c) by (clear - Hc Hc0 Eeq; unfold rid, tr_role, tr_n_roles_cta in *; lia); destruct Ekc as [-> ->].
             assert (Epc' : cpc' k c = pc') by (unfold cpc'; rewrite !Nat.eqb_refl; reflexivity).
             rewrite Epc', S3, S4, R1, R2, R3, R4; fold rid bslot; rewrite Hsl_st1, Nat.eqb_refl, (proj1 Hbulk_rid), (proj2 Hbulk_rid); split_and; try assumption.
             ++ intros t0 ck0 sub0 Hpc0; destruct Hcases as [(t & wr & post & rem & _ & _ & Ep') | [_ Ep']]; rewrite Ep' in Hpc0; discriminate.
             ++ intros t0 ck0 rem0 Hpc0; destruct Hcases as [(t & wr & post & rem & _ & _ & Ep') | [_ Ep']]; rewrite Ep' in Hpc0; discriminate.
             ++ intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (proj1 (proj2 (S2 r0))) in Hfen; rewrite Hsl_non_bulk by (try exact Hk; try exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0); pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); lia); eapply raw_slot_vc_dom_mono; [apply Hvc_ge | exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0)].
             ++ intros wr we Hw; cbn [sl_writer] in Hw; destruct (C6 wr we Hw) as [-> Hle]; split; [reflexivity | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]].
             ++ intros rr re Hin; cbn [sl_readers] in Hin; apply epoch_pair_add_in in Hin as [[-> ->] | Hin].
                ** split; [reflexivity | rewrite Hvc_rid; lia].
                ** destruct (C7 rr re Hin) as [-> Hle]; split; [reflexivity | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]].
             ++ destruct Hbs' as [-> | ->]; unfold sl_b', sl_b; cbn [sl_owner sl_proxy];
                  [split; [reflexivity | left; split_and; [reflexivity | reflexivity | rewrite Hbp; discriminate]]
                  |split_and; [reflexivity | reflexivity | reflexivity | rewrite Hbp; discriminate]].
          -- assert (Epc' : cpc' k0 c0 = cpc k0 c0) by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; try reflexivity; exfalso; apply Hne0; unfold rid; congruence).
             assert (Esl_b0 : es_slots st1 (tr_bulk_slot tp k0 c0) = es_slots st (tr_bulk_slot tp k0 c0)).
             { rewrite Hsl_st1; destruct (Nat.eqb_spec (tr_bulk_slot tp k0 c0) bslot) as [Heq|]; [|reflexivity].
               unfold tr_bulk_slot, bslot in Heq; destruct (tr_slot_inj k0 (tr_bulk_loc tp c0) k (tr_bulk_loc tp c) ltac:(pose proof (tr_bulk_slot_bounds c0 Hc0); unfold S_, tr_S, SR, OP in *; lia) Hbl_lt Heq) as [-> Eloc].
               unfold tr_bulk_loc in Eloc; exfalso; apply Hne0; unfold rid; replace c0 with c by lia; reflexivity. }
             rewrite Epc', Esl_b0, Roth by exact Hne0; split_and; try assumption.
             intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Hsl_non_bulk by (try exact Hk0; try exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0); pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); lia); exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
  Qed.

  (** Helper: [ActGenericWrite] on private bulk slot at [TEIBulkWr]. *)
  Lemma tr_inv_p1_cons_bulk_wr : forall st p ppc cpc k c t post_sc rem_its rest,
    tr_inv_body st p ppc cpc 1 ->
    k < NC -> c < 2 -> t < T ->
    cpc k c = TCPEpi t (Some (TEIBulkWr post_sc)) rem_its ->
    let pc' := TCPEpi t (Some (TEIBulkFence post_sc)) rem_its in
    cons_pc_acts k c pc' = rest ->
    epoch_step_outcome st (ActGenericWrite (tr_role k c) (tr_bulk_slot tp k c)) <> StepErr /\
    (forall st', epoch_step st (ActGenericWrite (tr_role k c) (tr_bulk_slot tp k c)) = Some st' ->
      tr_inv st' (set_prog p (tr_role k c) rest)).
  Proof.
    intros st p ppc cpc k c t post_sc rem_its rest Hinv Hk Hc Ht Epc pc' Hacts'.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    set (rid := tr_role k c). set (bslot := tr_bulk_slot tp k c).
    assert (Hrid_lt : rid < NC * tr_n_roles_cta) by (unfold rid, tr_role, tr_n_roles_cta; lia).
    assert (Hbl_lt : tr_bulk_loc tp c < S_) by (pose proof (tr_bulk_slot_bounds c Hc); unfold S_, tr_S, SR, OP in *; lia).
    assert (Hbs_lt : bslot < NC * S_) by (unfold bslot, tr_bulk_slot, tr_slot; fold S_; nia).
    assert (Hwf_act : act_wf st (ActGenericWrite rid bslot) = true)
      by (apply (tr_act_wf_simple tp st (ActGenericWrite rid bslot) (ti_n_roles _ _ _ _ _ Hinv) (ti_n_slots _ _ _ _ _ Hinv) (ti_threads _ _ _ _ _ Hinv)); split; assumption).
    destruct (Q12 k c Hk Hc) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8); fold rid bslot in K1, K2, K3, K4, K5, K6, K7, K8.
    rewrite Epc in K8; cbn [cons_bulk_stage] in K8; destruct K8 as (Hbq & Hbp & Hbo & _).
    assert (Hwrb : slot_writable_by (rs_vc (es_roles st rid)) (es_slots st bslot) = true).
    { unfold slot_writable_by, slot_owner_is_none, slot_writer_happens_before, slot_readers_happen_before; rewrite Hbo; cbn [andb]; apply andb_true_intro; split.
      - destruct (sl_writer (es_slots st bslot)) as [[wr we]|] eqn:Ewr; [|reflexivity].
        destruct (K6 wr we eq_refl) as [-> Hle]; unfold vc_happens_after; apply Nat.leb_le; exact Hle.
      - rewrite forallb_forall; intros [rr re] Hin; destruct (K7 rr re Hin) as [-> Hle]; unfold vc_happens_after; apply Nat.leb_le; exact Hle. }
    assert (Hrf : slot_reads_fenced st bslot = true).
    { unfold slot_reads_fenced; rewrite forallb_forall; intros [q0 s0] Hin; destruct (Q7 q0 s0 Hin) as (k0 & c0 & r0 & x0 & Hk0 & _ & Hr0 & _ & -> & Hx0 & _).
      apply negb_true_iff, Nat.eqb_neq; intro Heq; destruct (tr_slot_inj k0 x0 k (tr_bulk_loc tp c) (tr_raw_slot_lt_S r0 x0 Hr0 Hx0) Hbl_lt Heq) as [_ ->];
        pose proof (tr_raw_slot_bounds r0 (tr_bulk_loc tp c) Hr0 Hx0); pose proof (tr_bulk_slot_bounds c Hc); lia. }
    set (rs := es_roles st rid).
    set (vc' := vc_inc rid (rs_vc rs)).
    set (sl_new := mk_slot_record (Some (rid, vc' rid)) [] VisGeneric OwnerNone).
    set (st1 := upd_slot (upd_role st rid (set_role_vc rs vc')) bslot sl_new).
    assert (Hstep : epoch_step st (ActGenericWrite rid bslot) = Some st1)
      by (unfold epoch_step; rewrite Hwf_act; cbn [epoch_step_core]; match goal with |- (if ?b then _ else _) = _ => replace b with true by (symmetry; exact Hwrb) end; reflexivity).
    split; [apply (epoch_step_outcome_of_some _ _ st1 Hstep)|].
    intros st' Hst'; rewrite Hstep in Hst'; injection Hst' as <-.
    assert (Hmeta1 : es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
                     es_role_threads st1 = es_role_threads st /\ es_mbars st1 = es_mbars st /\
                     es_bars st1 = es_bars st /\ es_syncs st1 = es_syncs st /\ es_unfenced st1 = es_unfenced st)
      by (unfold st1; repeat split).
    destruct Hmeta1 as (Mn & Ms & Mth & Mmb & Mba & Msyn & Munf).
    assert (Hvc_ge : forall q r0, rs_vc (es_roles st q) r0 <= rs_vc (es_roles st1 q) r0)
      by (intros q r0; unfold st1; cbn [es_roles upd_slot upd_role]; destruct (Nat.eqb_spec q rid) as [->|]; [apply vc_inc_ge | lia]).
    assert (Hvc_rid : rs_vc (es_roles st1 rid) rid = vc' rid)
      by (unfold st1; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; reflexivity).
    assert (Hro_eq : forall q,
      rs_wgmma_queue (es_roles st1 q) = rs_wgmma_queue (es_roles st q) /\
      rs_wgmma_pending_smem (es_roles st1 q) = rs_wgmma_pending_smem (es_roles st q) /\
      rs_wgmma_pending_regs (es_roles st1 q) = rs_wgmma_pending_regs (es_roles st q) /\
      rs_wgmma_touched_regs (es_roles st1 q) = rs_wgmma_touched_regs (es_roles st q) /\
      rs_bulk_queue (es_roles st1 q) = rs_bulk_queue (es_roles st q) /\
      rs_bulk_pending (es_roles st1 q) = rs_bulk_pending (es_roles st q) /\
      wgq_of (es_roles st1 q) = wgq_of (es_roles st q) /\
      (q <> rid -> es_roles st1 q = es_roles st q)).
    { intro q; unfold st1; cbn [es_roles upd_slot upd_role]; destruct (Nat.eqb_spec q rid) as [->|];
        [unfold set_role_vc, rs, wgq_of; repeat split; intro H; exfalso; exact (H eq_refl) | repeat split]. }
    assert (Hsl_st1 : forall s0, es_slots st1 s0 = if s0 =? bslot then sl_new else es_slots st s0)
      by (intro s0; unfold st1; cbn [es_slots upd_slot upd_role]; reflexivity).
    assert (Hsl_non_bulk : forall k0 x0, k0 < NC -> x0 < S_ -> x0 < 3 * SR + 4 * OP + 8 ->
      es_slots st1 (tr_slot tp k0 x0) = es_slots st (tr_slot tp k0 x0)).
    { intros k0 x0 Hk0 Hx0 Hlt; rewrite Hsl_st1; destruct (Nat.eqb_spec (tr_slot tp k0 x0) bslot) as [Heq|]; [|reflexivity].
      destruct (tr_slot_inj k0 x0 k (tr_bulk_loc tp c) Hx0 Hbl_lt Heq) as [_ ->]; pose proof (tr_bulk_slot_bounds c Hc); lia. }
    clearbody st1.
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    exists ppc, cpc', 1; constructor;
      try (rewrite Mn; exact (ti_n_roles _ _ _ _ _ Hinv)); try (rewrite Ms; exact (ti_n_slots _ _ _ _ _ Hinv));
      try (rewrite Mth; exact (ti_threads _ _ _ _ _ Hinv)); try exact (ti_ppc_wf _ _ _ _ _ Hinv);
      try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq (tr_prod k0) rid) ltac:(clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [->|Hnek]; destruct (Nat.eqb_spec c0 c) as [->|Hnec]; cbn;
        [rewrite Nat.eqb_refl; symmetry; exact Hacts'
        |rewrite (proj2 (Nat.eqb_neq (tr_role k c0) rid) ltac:(clear - Hc Hc0 Hnec; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k c0 Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 rid) ltac:(clear - Hrid_lt Hr0; lia)); exact (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn;
        [pose proof (ti_cpc_wf _ _ _ _ _ Hinv k c Hk Hc) as Hwfkc; rewrite Epc in Hwfkc; exact Hwfkc
        |exact (ti_cpc_wf _ _ _ _ _ Hinv k c0 Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros _; rewrite Mmb, Mba, Msyn, Munf; split_and; try exact Q1; try exact Q4; try exact Q13.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [split; [reflexivity | discriminate] | exact (Q2 k c0 Hk0 Hc0) | exact (Q2 k0 c Hk0 Hc0) | exact (Q2 k0 c0 Hk0 Hc0)].
      + intros k0 Hk0; assert (Hb1 : forall c0, bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0))
          by (intro c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc; reflexivity | reflexivity | reflexivity | reflexivity]);
        rewrite !Hb1; exact (Q3 k0 Hk0).
      + intros k0 r0 Hk0 Hr0; destruct (Q5 k0 r0 Hk0 Hr0) as (mbe & Embe & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
        assert (Hsame : forall k1 c1, c_arrL (cpc' k1 c1) r0 = c_arrL (cpc k1 c1) r0 /\ c_arrR (cpc' k1 c1) r0 = c_arrR (cpc k1 c1) r0 /\ c_fenced (cpc' k1 c1) r0 = c_fenced (cpc k1 c1) r0)
          by (intros k1 c1; unfold cpc'; destruct (Nat.eqb_spec k1 k) as [->|]; destruct (Nat.eqb_spec c1 c) as [->|]; cbn [andb]; [rewrite Epc; repeat split | repeat split | repeat split | repeat split]).
        assert (Hsl_r : forall k1 x0, k1 < NC -> In x0 (tr_raw_stage_slots tp r0) -> es_slots st1 (tr_slot tp k1 x0) = es_slots st (tr_slot tp k1 x0))
          by (intros k1 x0 Hk1 Hx0; apply Hsl_non_bulk; [exact Hk1 | exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0) | pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); lia]).
        exists mbe; split; [exact Embe | cbv zeta; split_and; try assumption].
        * intros q0 Hq0; eapply mbar_visible_to_mono; [exact (Hvc_ge q0) | exact (E6 q0 Hq0)].
        * intros c0 Hc0; rewrite (proj1 (Hsame k0 c0)), (proj1 (proj2 (Hsame (1 - k0) c0))); exact (E7 c0 Hc0).
        * rewrite (proj1 (Hsame k0 0)), (proj1 (Hsame k0 1)), (proj1 (proj2 (Hsame (1 - k0) 0))), (proj1 (proj2 (Hsame (1 - k0) 1))); exact E8.
        * intros c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0; rewrite (proj1 (Hsame k0 c0)) in Harr; rewrite (Hsl_r k0 x0 Hk0 Hx0); exact (E13 c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0).
        * intros Hcl c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0; assert (Hk1 : 1 - k0 < NC) by (unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia); rewrite (proj1 (proj2 (Hsame (1 - k0) c0))) in Harr; rewrite (Hsl_r (1 - k0) x0 Hk1 Hx0); exact (E14 Hcl c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0).
        * intros p' cvc0 Hp' Hcvc0; destruct (E15 p' cvc0 Hp' Hcvc0) as (A1 & A2 & A3); split_and.
          -- intros Hst0 Hsp q0; eapply Nat.le_trans; [exact (A1 Hst0 Hsp q0) | apply Hvc_ge].
          -- intros c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (proj2 (proj2 (Hsame k0 c0))) in Hfen; rewrite (Hsl_r k0 x0 Hk0 Hx0); exact (A2 c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0).
          -- intros Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; assert (Hk1 : 1 - k0 < NC) by (unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia); rewrite (proj2 (proj2 (Hsame (1 - k0) c0))) in Hfen; rewrite (Hsl_r (1 - k0) x0 Hk1 Hx0); exact (A3 Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0).
      + intros k0 r0 Hk0 Hr0; destruct (Q6 k0 r0 Hk0 Hr0) as (mbf & Embf & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18).
        exists mbf; split; [exact Embf | cbv zeta; split_and; try assumption].
        * intros q0 Hq0; eapply mbar_visible_to_mono; [exact (Hvc_ge q0) | exact (F3 q0 Hq0)].
        * intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [replace (c_entered pc' r0) with (c_entered (cpc k c) r0) by (rewrite Epc; reflexivity) | | |]; exact (F17 _ Hc0).
      + intros q0 s0 Hin; destruct (Q7 q0 s0 Hin) as (k0 & c0 & r0 & x0 & Hk0 & Hc0 & Hr0 & Eq0 & Es0 & Hx0 & Hrr).
        exists k0, c0, r0, x0; split_and; try assumption.
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc in Hrr; exact Hrr | exact Hrr | exact Hrr | exact Hrr].
      + intros k0 r0 x0 Hk0 Hr0 Hx0; cbv zeta.
        assert (Esl_r : es_slots st1 (tr_slot tp k0 x0) = es_slots st (tr_slot tp k0 x0))
          by (apply Hsl_non_bulk; [exact Hk0 | exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0) | pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); lia]).
        rewrite Esl_r; destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [Hsf Hq8]; split.
        * unfold slot_store_fenced, role_env; rewrite Esl_r, Mn; exact Hsf.
        * intros mbf Embf; cbv zeta; destruct (Hq8 mbf Embf) as [A1 A2]; split.
          -- intros Hlc; destruct (A1 Hlc) as (B1 & B2 & B3); split_and; [exact B1 | exact B2 | intros e0 He0; eapply Nat.le_trans; [exact (B3 e0 He0) | apply Hvc_ge]].
          -- intros Hlc; destruct (A2 Hlc) as [A2a A2b]; split; [exact A2a|].
             intros p' Ep'; destruct (A2b p' Ep') as (B1 & B2 & (e0 & B3a & B3b & B3c) & B4); split_and; [exact B1 | exact B2 | |].
             ++ exists e0; split_and; [exact B3a | eapply Nat.le_trans; [exact B3b | apply Hvc_ge] | exact B3c].
             ++ intros rr re Hin; destruct (B4 rr re Hin) as (c' & Hc' & Err & Hle); exists c'; split_and; [exact Hc' | exact Err | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]].
      + intros k0 c0 s1 isB Hk0 Hc0 Hs1 ls s0 sl; unfold sl, s0; clear sl s0.
        assert (Eslo : es_slots st1 (tr_slot tp k0 ls) = es_slots st (tr_slot tp k0 ls))
          by (apply Hsl_non_bulk; [exact Hk0 | exact (tr_op_slot_lt_S c0 s1 isB Hc0 Hs1) | pose proof (tr_op_slot_bounds c0 s1 isB Hc0 Hs1) as Hb; cbv zeta in Hb; lia]).
        rewrite Eslo; destruct (Q9 k0 c0 s1 isB Hk0 Hc0 Hs1) as (A1 & A2 & A3 & A4 & A5 & A6); fold ls in A1, A2, A3, A4, A5, A6.
        assert (Hsame : op_just_written (cpc' k0 c0) isB s1 = op_just_written (cpc k0 c0) isB s1 /\
                        op_fenced_since_write (cpc' k0 c0) s1 = op_fenced_since_write (cpc k0 c0) s1 /\
                        c_g_written (cpc' k0 c0) isB = c_g_written (cpc k0 c0) isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc; repeat split | repeat split | repeat split | repeat split]).
        rewrite (proj1 Hsame), (proj1 (proj2 Hsame)), (proj2 (proj2 Hsame)); split_and; try exact A3.
        * eapply owner_eq_wgmma_ext; [|exact A1]; intros q0 _; rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (Hro_eq q0)))))))); reflexivity.
        * intros wr we Hw; destruct (A2 wr we Hw) as [-> Hle]; split; [reflexivity | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]].
        * intros Hj; destruct (A4 Hj) as [(we & Ew & Hle) Hp]; split; [exists we; split; [exact Ew | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]] | exact Hp].
        * intros Hj; destruct (A5 Hj) as [Hp Hw]; split; [exact Hp | intros we Ew; destruct (Hw we Ew) as [Hp2 Hle]; split; [exact Hp2 | intros c' Hc'; eapply Nat.le_trans; [exact (Hle c' Hc') | apply Hvc_ge]]].
        * intros rr re Hin; destruct (A6 rr re Hin) as (c' & Hc' & Err & Hle & Hdisj); exists c'; split_and; [exact Hc' | exact Err | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]|].
          assert (Hq : cons_wgmma_queued (cpc' k0 c') = cons_wgmma_queued (cpc k0 c') /\ op_just_retired (cpc' k0 c') s1 = op_just_retired (cpc k0 c') s1)
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn [andb]; [rewrite Epc; split; reflexivity | split; reflexivity | split; reflexivity | split; reflexivity]).
          rewrite (proj1 Hq), (proj2 Hq); destruct Hdisj as [H1 | [H2 | H3]]; [left; exact H1 | right; left; exact H2 | right; right; intros c2 Hc2; eapply Nat.le_trans; [exact (H3 c2 Hc2) | apply Hvc_ge]].
      + intros k0 c0 p_par isB Hk0 Hc0 Hpp ls sl; unfold sl; clear sl.
        assert (Eslv : es_slots st1 (tr_slot tp k0 ls) = es_slots st (tr_slot tp k0 ls))
          by (apply Hsl_non_bulk; [exact Hk0 | exact (tr_vote_slot_lt_S c0 p_par isB Hc0 Hpp) | pose proof (tr_vote_slot_bounds c0 p_par isB Hc0 Hpp) as Hb; cbv zeta in Hb; lia]).
        rewrite Eslv; pose proof (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp) as Q10'; cbv zeta in Q10'; fold ls in Q10'.
        assert (Hsame : vote_gen (cpc' k0 c0) p_par isB = vote_gen (cpc k0 c0) p_par isB /\
                        bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0) /\
                        forall t', vote_pre_bar1 (cpc' k0 c0) t' isB = vote_pre_bar1 (cpc k0 c0) t' isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc; repeat split | repeat split | repeat split | repeat split]).
        rewrite (proj1 Hsame); destruct (vote_gen (cpc k0 c0) p_par isB) as [|t']; [exact Q10'|].
        destruct Q10' as (stmp & rds & Esl & Hstmp & Hpre & Hrds); exists stmp, rds; split_and; [exact Esl | exact Hstmp | rewrite (proj2 (proj2 Hsame)); exact Hpre | rewrite (proj1 (proj2 Hsame)); exact Hrds].
      + intros k0 Hk0; cbv zeta; rewrite (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (Hro_eq (tr_prod k0))))))))) by (unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia); exact (Q11 k0 Hk0).
      + intros k0 c0 Hk0 Hc0; cbv zeta; destruct (Q12 k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        destruct (Hro_eq (tr_role k0 c0)) as (R1 & R2 & R3 & R4 & R5 & R6 & _ & Roth).
        destruct (Nat.eq_dec (tr_role k0 c0) rid) as [Eeq | Hne0].
        * assert (Ekc : k0 = k /\ c0 = c) by (clear - Hc Hc0 Eeq; unfold rid, tr_role, tr_n_roles_cta in *; lia); destruct Ekc as [-> ->].
          assert (Epc' : cpc' k c = pc') by (unfold cpc'; rewrite !Nat.eqb_refl; reflexivity).
          rewrite Epc', R1, R2, R3, R4, R5, R6; fold rid bslot; rewrite Hsl_st1, Nat.eqb_refl; split_and; try assumption.
          -- unfold pc'; rewrite Epc in C1; exact C1.
          -- unfold pc'; rewrite Epc in C2; exact C2.
          -- intros t0 ck0 sub0 Hpc0; unfold pc' in Hpc0; discriminate.
          -- intros t0 ck0 rem0 Hpc0; unfold pc' in Hpc0; discriminate.
          -- intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; replace (c_fenced pc' r0) with (c_fenced (cpc k c) r0) in Hfen by (rewrite Epc; reflexivity); rewrite Hsl_non_bulk by (try exact Hk; try exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0); pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); lia); eapply raw_slot_vc_dom_mono; [apply Hvc_ge | exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0)].
          -- intros wr we Hw; cbn [sl_writer] in Hw; injection Hw as <- <-; split; [reflexivity | rewrite Hvc_rid; lia].
          -- intros rr re [].
          -- unfold pc'; cbn [cons_bulk_stage]; split_and; try assumption; try reflexivity; exists (vc' rid); rewrite Hvc_rid; split; [reflexivity | lia].
        * assert (Epc' : cpc' k0 c0 = cpc k0 c0) by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; try reflexivity; exfalso; apply Hne0; unfold rid; congruence).
          assert (Esl_b0 : es_slots st1 (tr_bulk_slot tp k0 c0) = es_slots st (tr_bulk_slot tp k0 c0)).
          { rewrite Hsl_st1; destruct (Nat.eqb_spec (tr_bulk_slot tp k0 c0) bslot) as [Heq|]; [|reflexivity].
            unfold tr_bulk_slot, bslot in Heq; destruct (tr_slot_inj k0 (tr_bulk_loc tp c0) k (tr_bulk_loc tp c) ltac:(pose proof (tr_bulk_slot_bounds c0 Hc0); unfold S_, tr_S, SR, OP in *; lia) Hbl_lt Heq) as [-> Eloc].
            unfold tr_bulk_loc in Eloc; exfalso; apply Hne0; unfold rid; replace c0 with c by lia; reflexivity. }
          rewrite Epc', Esl_b0, Roth by exact Hne0; split_and; try assumption.
          intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Hsl_non_bulk by (try exact Hk0; try exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0); pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); lia); exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
  Qed.

  (** Helper: [ActFenceProxyAsync rid false] on private bulk slot at [TEIBulkFence]. *)
  Lemma tr_inv_p1_cons_bulk_fence : forall st p ppc cpc k c t post_sc rem_its rest,
    tr_inv_body st p ppc cpc 1 ->
    k < NC -> c < 2 -> t < T ->
    cpc k c = TCPEpi t (Some (TEIBulkFence post_sc)) rem_its ->
    let pc' := TCPEpi t (Some (TEIBulkBar2 post_sc)) rem_its in
    cons_pc_acts k c pc' = rest ->
    epoch_step_outcome st (ActFenceProxyAsync (tr_role k c) false) <> StepErr /\
    (forall st', epoch_step st (ActFenceProxyAsync (tr_role k c) false) = Some st' ->
      tr_inv st' (set_prog p (tr_role k c) rest)).
  Proof.
    intros st p ppc cpc k c t post_sc rem_its rest Hinv Hk Hc Ht Epc pc' Hacts'.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    set (rid := tr_role k c). set (bslot := tr_bulk_slot tp k c).
    assert (Hrid_lt : rid < NC * tr_n_roles_cta) by (unfold rid, tr_role, tr_n_roles_cta; lia).
    assert (Hwf_act : act_wf st (ActFenceProxyAsync rid false) = true)
      by (apply (tr_act_wf_simple tp st (ActFenceProxyAsync rid false) (ti_n_roles _ _ _ _ _ Hinv) (ti_n_slots _ _ _ _ _ Hinv) (ti_threads _ _ _ _ _ Hinv)); exact Hrid_lt).
    set (vc := rs_vc (es_roles st rid)).
    set (st_f := fold_left (fun acc s0 =>
                   let sl := es_slots acc s0 in
                   match sl_proxy sl, sl_writer sl with
                   | VisGeneric, Some (wr, we) =>
                       if Nat.eqb wr rid && vc_happens_after vc wr we then
                         upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl))
                       else acc
                   | _, _ => acc
                   end) (seq 0 (es_n_slots st)) st).
    set (st1 := set_unfenced st_f (unfenced_clear rid (es_unfenced st))).
    assert (Hstep : epoch_step st (ActFenceProxyAsync rid false) = Some st1)
      by (rewrite epoch_step_unfold_wf by exact Hwf_act; reflexivity).
    split; [apply (epoch_step_outcome_of_some _ _ st1 Hstep)|].
    intros st' Hst'; rewrite Hstep in Hst'; injection Hst' as <-.
    destruct (fold_fence_proxy_meta_gen rid vc (seq 0 (es_n_slots st)) st) as (Fm1 & Fm2 & Fm3 & Fm4 & Fm5 & _ & Fm6 & Fm7 & _).
    fold st_f in Fm1, Fm2, Fm3, Fm4, Fm5, Fm6, Fm7.
    assert (Hmeta1 : es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
                     es_role_threads st1 = es_role_threads st /\ es_roles st1 = es_roles st /\
                     es_mbars st1 = es_mbars st /\ es_bars st1 = es_bars st /\
                     es_syncs st1 = es_syncs st /\ es_unfenced st1 = unfenced_clear rid (es_unfenced st))
      by (unfold st1; cbn [es_n_roles es_n_slots es_role_threads es_roles es_mbars es_bars es_syncs es_unfenced set_unfenced]; repeat split; assumption).
    destruct Hmeta1 as (Mn & Ms & Mth & Mro & Mmb & Mba & Msyn & Munf).
    assert (Hslot1 : forall s0, s0 < NC * S_ ->
      es_slots st1 s0 =
        let sl := es_slots st s0 in
        match sl_proxy sl, sl_writer sl with
        | VisGeneric, Some (wr, we) =>
            if Nat.eqb wr rid && vc_happens_after vc wr we
            then mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl)
            else sl
        | _, _ => sl
        end).
    { intros s0 Hs0; unfold st1; cbn [es_slots set_unfenced]; unfold st_f.
      etransitivity; [apply (fold_fence_proxy_slot_gen rid vc (seq 0 (es_n_slots st)) st s0 (seq_NoDup (es_n_slots st) 0))|].
      assert (Hin : nat_in_list s0 (seq 0 (es_n_slots st)) = true)
        by (apply nat_in_list_true_iff; apply in_seq; rewrite (ti_n_slots _ _ _ _ _ Hinv); lia).
      rewrite Hin; reflexivity. }
    assert (Hsl_raw : forall k0 r0 x0, k0 < NC -> r0 < SR -> In x0 (tr_raw_stage_slots tp r0) ->
      es_slots st1 (tr_slot tp k0 x0) = es_slots st (tr_slot tp k0 x0)).
    { intros k0 r0 x0 Hk0 Hr0 Hx0; pose proof (tr_raw_slot_lt_S r0 x0 Hr0 Hx0) as Hxlt.
      rewrite Hslot1 by (unfold tr_slot; fold S_; nia); cbv zeta.
      destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [Hsf _]; unfold slot_store_fenced, role_env in Hsf.
      destruct (sl_proxy (es_slots st (tr_slot tp k0 x0))) eqn:Epx; try reflexivity.
      destruct (sl_writer (es_slots st (tr_slot tp k0 x0))) as [[wr we]|] eqn:Ewr; [|reflexivity].
      cbn in Hsf; apply Nat.eqb_eq in Hsf; rewrite (ti_n_roles _ _ _ _ _ Hinv) in Hsf.
      rewrite (proj2 (Nat.eqb_neq wr rid) ltac:(lia)); reflexivity. }
    assert (Hsl_op : forall k0 c0 s1 (isB : bool), k0 < NC -> c0 < 2 -> s1 < OP ->
      let ls := if isB then tr_opB_loc tp c0 s1 else tr_opA_loc tp c0 s1 in
      es_slots st1 (tr_slot tp k0 ls) = es_slots st (tr_slot tp k0 ls)).
    { intros k0 c0 s1 isB Hk0 Hc0 Hs1 ls; pose proof (tr_op_slot_lt_S c0 s1 isB Hc0 Hs1) as Hlt.
      rewrite Hslot1 by (unfold tr_slot, ls; fold S_; clear - Hk0 Hlt; destruct isB; nia); cbv zeta.
      destruct (Q9 k0 c0 s1 isB Hk0 Hc0 Hs1) as (_ & A2 & _ & _ & A5 & _); fold ls in A2, A5.
      destruct (sl_proxy (es_slots st (tr_slot tp k0 ls))) eqn:Epx; try reflexivity.
      destruct (sl_writer (es_slots st (tr_slot tp k0 ls))) as [[wr we]|] eqn:Ewr; [|reflexivity].
      destruct (A2 wr we eq_refl) as [-> _]; destruct (Nat.eqb_spec (tr_role k0 c0) rid) as [Eeq|]; [|reflexivity].
      assert (Ekc : k0 = k /\ c0 = c) by (clear - Hc Hc0 Eeq; unfold rid, tr_role, tr_n_roles_cta in *; lia); destruct Ekc as [-> ->].
      rewrite Epc in A5; destruct (A5 eq_refl) as [Hng _]; exfalso; exact (Hng eq_refl). }
    assert (Hsl_vote : forall k0 c0 p_par (isB : bool), k0 < NC -> c0 < 2 -> p_par < 2 ->
      let ls := if isB then tr_voteB_loc tp c0 p_par else tr_voteA_loc tp c0 p_par in
      es_slots st1 (tr_slot tp k0 ls) = es_slots st (tr_slot tp k0 ls)).
    { intros k0 c0 p_par isB Hk0 Hc0 Hpp ls; pose proof (tr_vote_slot_lt_S c0 p_par isB Hc0 Hpp) as Hlt.
      rewrite Hslot1 by (unfold tr_slot, ls; fold S_; clear - Hk0 Hlt; destruct isB; nia); cbv zeta.
      pose proof (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp) as Qv; cbv zeta in Qv; fold ls in Qv.
      destruct (vote_gen (cpc k0 c0) p_par isB) as [|t']; [rewrite Qv; reflexivity | destruct Qv as (? & ? & -> & _); reflexivity]. }
    clearbody st1.
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    exists ppc, cpc', 1; constructor;
      try (rewrite Mn; exact (ti_n_roles _ _ _ _ _ Hinv)); try (rewrite Ms; exact (ti_n_slots _ _ _ _ _ Hinv));
      try (rewrite Mth; exact (ti_threads _ _ _ _ _ Hinv)); try exact (ti_ppc_wf _ _ _ _ _ Hinv);
      try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq (tr_prod k0) rid) ltac:(clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [->|Hnek]; destruct (Nat.eqb_spec c0 c) as [->|Hnec]; cbn;
        [rewrite Nat.eqb_refl; symmetry; exact Hacts'
        |rewrite (proj2 (Nat.eqb_neq (tr_role k c0) rid) ltac:(clear - Hc Hc0 Hnec; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k c0 Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 rid) ltac:(clear - Hrid_lt Hr0; lia)); exact (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn;
        [pose proof (ti_cpc_wf _ _ _ _ _ Hinv k c Hk Hc) as Hwfkc; rewrite Epc in Hwfkc; exact Hwfkc
        |exact (ti_cpc_wf _ _ _ _ _ Hinv k c0 Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros _; rewrite Mro, Mmb, Mba, Msyn, Munf; split_and; try exact Q1; try exact Q4; try exact Q11; try exact Q13.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [split; [reflexivity | discriminate] | exact (Q2 k c0 Hk0 Hc0) | exact (Q2 k0 c Hk0 Hc0) | exact (Q2 k0 c0 Hk0 Hc0)].
      + intros k0 Hk0; assert (Hb1 : forall c0, bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0))
          by (intro c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc; reflexivity | reflexivity | reflexivity | reflexivity]);
        rewrite !Hb1; exact (Q3 k0 Hk0).
      + intros k0 r0 Hk0 Hr0; destruct (Q5 k0 r0 Hk0 Hr0) as (mbe & Embe & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
        assert (Hsame : forall k1 c1, c_arrL (cpc' k1 c1) r0 = c_arrL (cpc k1 c1) r0 /\ c_arrR (cpc' k1 c1) r0 = c_arrR (cpc k1 c1) r0 /\ c_fenced (cpc' k1 c1) r0 = c_fenced (cpc k1 c1) r0)
          by (intros k1 c1; unfold cpc'; destruct (Nat.eqb_spec k1 k) as [->|]; destruct (Nat.eqb_spec c1 c) as [->|]; cbn [andb]; [rewrite Epc; repeat split | repeat split | repeat split | repeat split]).
        exists mbe; split; [exact Embe | cbv zeta; split_and; try assumption].
        * intros c0 Hc0; rewrite (proj1 (Hsame k0 c0)), (proj1 (proj2 (Hsame (1 - k0) c0))); exact (E7 c0 Hc0).
        * rewrite (proj1 (Hsame k0 0)), (proj1 (Hsame k0 1)), (proj1 (proj2 (Hsame (1 - k0) 0))), (proj1 (proj2 (Hsame (1 - k0) 1))); exact E8.
        * intros c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0; rewrite (proj1 (Hsame k0 c0)) in Harr; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0); exact (E13 c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0).
        * intros Hcl c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0; assert (Hk1 : 1 - k0 < NC) by (unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia); rewrite (proj1 (proj2 (Hsame (1 - k0) c0))) in Harr; rewrite (Hsl_raw (1 - k0) r0 x0 Hk1 Hr0 Hx0); exact (E14 Hcl c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0).
        * intros p' cvc0 Hp' Hcvc0; destruct (E15 p' cvc0 Hp' Hcvc0) as (A1 & A2 & A3); split_and; [exact A1 | |].
          -- intros c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (proj2 (proj2 (Hsame k0 c0))) in Hfen; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0); exact (A2 c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0).
          -- intros Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; assert (Hk1 : 1 - k0 < NC) by (unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia); rewrite (proj2 (proj2 (Hsame (1 - k0) c0))) in Hfen; rewrite (Hsl_raw (1 - k0) r0 x0 Hk1 Hr0 Hx0); exact (A3 Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0).
      + intros k0 r0 Hk0 Hr0; destruct (Q6 k0 r0 Hk0 Hr0) as (mbf & Embf & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18).
        exists mbf; split; [exact Embf | cbv zeta; split_and; try assumption].
        intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [replace (c_entered pc' r0) with (c_entered (cpc k c) r0) by (rewrite Epc; reflexivity) | | |]; exact (F17 _ Hc0).
      + intros q0 s0 Hin; apply unfenced_clear_in in Hin as [Hin0 Hneq].
        destruct (Q7 q0 s0 Hin0) as (k0 & c0 & r0 & x0 & Hk0 & Hc0 & Hr0 & Eq0 & Es0 & Hx0 & Hrr).
        exists k0, c0, r0, x0; split_and; try assumption.
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [exfalso; apply Hneq; exact Eq0 | exact Hrr | exact Hrr | exact Hrr].
      + intros k0 r0 x0 Hk0 Hr0 Hx0; cbv zeta; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0).
        destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [Hsf Hq8]; split; [unfold slot_store_fenced, role_env; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0), Mn; exact Hsf | exact Hq8].
      + intros k0 c0 s1 isB Hk0 Hc0 Hs1 ls s0 sl; unfold sl, s0; clear sl s0.
        pose proof (Hsl_op k0 c0 s1 isB Hk0 Hc0 Hs1) as Eslo; cbv zeta in Eslo; fold ls in Eslo; rewrite Eslo.
        destruct (Q9 k0 c0 s1 isB Hk0 Hc0 Hs1) as (A1 & A2 & A3 & A4 & A5 & A6); fold ls in A1, A2, A3, A4, A5, A6.
        assert (Hsame : op_just_written (cpc' k0 c0) isB s1 = op_just_written (cpc k0 c0) isB s1 /\
                        op_fenced_since_write (cpc' k0 c0) s1 = op_fenced_since_write (cpc k0 c0) s1 /\
                        c_g_written (cpc' k0 c0) isB = c_g_written (cpc k0 c0) isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc; repeat split | repeat split | repeat split | repeat split]).
        rewrite (proj1 Hsame), (proj1 (proj2 Hsame)), (proj2 (proj2 Hsame)); split_and; try assumption.
        * eapply owner_eq_wgmma_ext; [intros q0 _; rewrite Mro; reflexivity | exact A1].
        * intros rr re Hin; destruct (A6 rr re Hin) as (c' & Hc' & Err & Hle & Hdisj); exists c'; split_and; [exact Hc' | exact Err | exact Hle|].
          assert (Hq : cons_wgmma_queued (cpc' k0 c') = cons_wgmma_queued (cpc k0 c') /\ op_just_retired (cpc' k0 c') s1 = op_just_retired (cpc k0 c') s1)
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn [andb]; [rewrite Epc; split; reflexivity | split; reflexivity | split; reflexivity | split; reflexivity]).
          rewrite (proj1 Hq), (proj2 Hq); exact Hdisj.
      + intros k0 c0 p_par isB Hk0 Hc0 Hpp ls sl; unfold sl; clear sl.
        pose proof (Hsl_vote k0 c0 p_par isB Hk0 Hc0 Hpp) as Eslv; cbv zeta in Eslv; fold ls in Eslv; rewrite Eslv.
        pose proof (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp) as Q10'; cbv zeta in Q10'; fold ls in Q10'.
        assert (Hsame : vote_gen (cpc' k0 c0) p_par isB = vote_gen (cpc k0 c0) p_par isB /\
                        bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0) /\
                        forall t', vote_pre_bar1 (cpc' k0 c0) t' isB = vote_pre_bar1 (cpc k0 c0) t' isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc; repeat split | repeat split | repeat split | repeat split]).
        rewrite (proj1 Hsame); destruct (vote_gen (cpc k0 c0) p_par isB) as [|t']; [exact Q10'|].
        destruct Q10' as (stmp & rds & Esl & Hstmp & Hpre & Hrds); exists stmp, rds; split_and; [exact Esl | exact Hstmp | rewrite (proj2 (proj2 Hsame)); exact Hpre | rewrite (proj1 (proj2 Hsame)); exact Hrds].
      + intros k0 c0 Hk0 Hc0; cbv zeta; destruct (Q12 k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        assert (Hbs0_lt : tr_bulk_slot tp k0 c0 < NC * S_)
          by (unfold tr_bulk_slot, tr_slot; pose proof (tr_bulk_slot_bounds c0 Hc0); unfold S_, tr_S, SR, OP in *; nia).
        destruct (Nat.eq_dec (tr_role k0 c0) rid) as [Eeq | Hne0].
        * assert (Ekc : k0 = k /\ c0 = c) by (clear - Hc Hc0 Eeq; unfold rid, tr_role, tr_n_roles_cta in *; lia); destruct Ekc as [-> ->].
          assert (Epc' : cpc' k c = pc') by (unfold cpc'; rewrite !Nat.eqb_refl; reflexivity).
          rewrite Epc'; fold rid bslot; rewrite Epc in C1, C2, C5, C8; cbn [cons_bulk_stage] in C8; destruct C8 as (Hbq & Hbp & Hbo & Hbpx & (we & Hbw & Hble)); fold rid bslot in Hbq, Hbp, Hbo, Hbpx, Hbw, Hble.
          rewrite Hslot1 by exact Hbs0_lt; cbv zeta; rewrite Hbpx, Hbw, Nat.eqb_refl;
            replace (vc_happens_after vc rid we) with true by (symmetry; unfold vc_happens_after, vc; apply Nat.leb_le; exact Hble); cbn [andb]; split_and; try assumption.
          -- intros t0 ck0 sub0 Hpc0; unfold pc' in Hpc0; discriminate.
          -- intros t0 ck0 rem0 Hpc0; unfold pc' in Hpc0; discriminate.
          -- intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (Hsl_raw k r0 x0 Hk Hr0 Hx0); exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
          -- intros wr0 we0 Hw0; cbn [sl_writer] in Hw0; injection Hw0 as <- <-; split; [reflexivity | exact Hble].
          -- unfold pc'; cbn [cons_bulk_stage sl_owner sl_proxy sl_writer]; split_and; try assumption; try reflexivity; exists we; split; [reflexivity | exact Hble].
        * assert (Epc' : cpc' k0 c0 = cpc k0 c0) by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; try reflexivity; exfalso; apply Hne0; unfold rid; congruence).
          assert (Eslb : es_slots st1 (tr_bulk_slot tp k0 c0) = es_slots st (tr_bulk_slot tp k0 c0)).
          { rewrite Hslot1 by exact Hbs0_lt; cbv zeta.
            destruct (sl_proxy (es_slots st (tr_bulk_slot tp k0 c0))); try reflexivity.
            destruct (sl_writer (es_slots st (tr_bulk_slot tp k0 c0))) as [[wr we]|] eqn:Ewr; [|reflexivity].
            destruct (C6 wr we eq_refl) as [-> _]; rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) rid) Hne0); reflexivity. }
          rewrite Epc', Eslb; split_and; try assumption.
          intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (Hsl_raw k0 r0 x0 Hk0 Hr0 Hx0); exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
  Qed.

  (** Helper: [ActBulkStoreIssue rid [bslot]] at [TEIBulkIssue]. *)
  Lemma tr_inv_p1_cons_bulk_issue : forall st p ppc cpc k c t post_sc rem_its rest,
    tr_inv_body st p ppc cpc 1 ->
    k < NC -> c < 2 -> t < T ->
    cpc k c = TCPEpi t (Some (TEIBulkIssue post_sc)) rem_its ->
    let pc' := TCPEpi t (Some (TEIBulkCommit post_sc)) rem_its in
    cons_pc_acts k c pc' = rest ->
    epoch_step_outcome st (ActBulkStoreIssue (tr_role k c) [tr_bulk_slot tp k c]) <> StepErr /\
    (forall st', epoch_step st (ActBulkStoreIssue (tr_role k c) [tr_bulk_slot tp k c]) = Some st' ->
      tr_inv st' (set_prog p (tr_role k c) rest)).
  Proof.
    intros st p ppc cpc k c t post_sc rem_its rest Hinv Hk Hc Ht Epc pc' Hacts'.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    set (rid := tr_role k c). set (bslot := tr_bulk_slot tp k c).
    assert (Hrid_lt : rid < NC * tr_n_roles_cta) by (unfold rid, tr_role, tr_n_roles_cta; lia).
    assert (Hbl_lt : tr_bulk_loc tp c < S_) by (pose proof (tr_bulk_slot_bounds c Hc); unfold S_, tr_S, SR, OP in *; lia).
    assert (Hbs_lt : bslot < NC * S_) by (unfold bslot, tr_bulk_slot, tr_slot; fold S_; nia).
    assert (Hwf_act : act_wf st (ActBulkStoreIssue rid [bslot]) = true)
      by (apply (tr_act_wf_simple tp st (ActBulkStoreIssue rid [bslot]) (ti_n_roles _ _ _ _ _ Hinv) (ti_n_slots _ _ _ _ _ Hinv) (ti_threads _ _ _ _ _ Hinv)); split; [exact Hrid_lt | constructor; [exact Hbs_lt | constructor]]).
    destruct (Q12 k c Hk Hc) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8); fold rid bslot in K1, K2, K3, K4, K5, K6, K7, K8.
    rewrite Epc in K8; cbn [cons_bulk_stage] in K8; destruct K8 as (Hbq & Hbp & Hbo & Hbpx & (we & Hbw & Hble)).
    set (rs := es_roles st rid).
    set (rs' := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs)
                  (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs)
                  [] [bslot]).
    set (sl_b := es_slots st bslot).
    set (sl_b' := mk_slot_record (sl_writer sl_b) (sl_readers sl_b) (sl_proxy sl_b) (OwnerBulkStore rid)).
    set (st1 := upd_slot (upd_role st rid rs') bslot sl_b').
    assert (Hstep : epoch_step st (ActBulkStoreIssue rid [bslot]) = Some st1).
    { unfold epoch_step; rewrite Hwf_act; cbn [epoch_step_core]; match goal with |- (if ?b then _ else _) = _ => replace b with true by (symmetry; cbn [forallb]; rewrite Bool.andb_true_r; apply andb_true_intro; split; [apply andb_true_intro; split; [rewrite Hbpx; reflexivity | rewrite Hbo; reflexivity] | unfold slot_has_visible_writer, vc_happens_after; rewrite Hbw; apply Nat.leb_le; exact Hble]) end; unfold st1, sl_b', sl_b, rs', rs; cbv zeta; fold rid bslot; rewrite Hbq, Hbp; reflexivity. }
    split; [apply (epoch_step_outcome_of_some _ _ st1 Hstep)|].
    intros st' Hst'; rewrite Hstep in Hst'; injection Hst' as <-.
    assert (Hmeta1 : es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
                     es_role_threads st1 = es_role_threads st /\ es_mbars st1 = es_mbars st /\
                     es_bars st1 = es_bars st /\ es_syncs st1 = es_syncs st /\ es_unfenced st1 = es_unfenced st)
      by (unfold st1; repeat split).
    destruct Hmeta1 as (Mn & Ms & Mth & Mmb & Mba & Msyn & Munf).
    assert (Hro_eq : forall q,
      rs_vc (es_roles st1 q) = rs_vc (es_roles st q) /\
      rs_wgmma_queue (es_roles st1 q) = rs_wgmma_queue (es_roles st q) /\
      rs_wgmma_pending_smem (es_roles st1 q) = rs_wgmma_pending_smem (es_roles st q) /\
      rs_wgmma_pending_regs (es_roles st1 q) = rs_wgmma_pending_regs (es_roles st q) /\
      rs_wgmma_touched_regs (es_roles st1 q) = rs_wgmma_touched_regs (es_roles st q) /\
      wgq_of (es_roles st1 q) = wgq_of (es_roles st q) /\
      (q <> rid -> es_roles st1 q = es_roles st q)).
    { intro q; unfold st1; cbn [es_roles upd_slot upd_role]; destruct (Nat.eqb_spec q rid) as [->|];
        [unfold rs', rs, wgq_of; repeat split; intro H; exfalso; exact (H eq_refl) | repeat split]. }
    assert (Hbulk_rid : rs_bulk_queue (es_roles st1 rid) = [] /\ rs_bulk_pending (es_roles st1 rid) = [bslot])
      by (unfold st1; cbn [es_roles upd_slot upd_role]; rewrite Nat.eqb_refl; split; reflexivity).
    assert (Hsl_st1 : forall s0, es_slots st1 s0 = if s0 =? bslot then sl_b' else es_slots st s0)
      by (intro s0; unfold st1; cbn [es_slots upd_slot upd_role]; reflexivity).
    assert (Hsl_non_bulk : forall k0 x0, k0 < NC -> x0 < S_ -> x0 < 3 * SR + 4 * OP + 8 ->
      es_slots st1 (tr_slot tp k0 x0) = es_slots st (tr_slot tp k0 x0)).
    { intros k0 x0 Hk0 Hx0 Hlt; rewrite Hsl_st1; destruct (Nat.eqb_spec (tr_slot tp k0 x0) bslot) as [Heq|]; [|reflexivity].
      destruct (tr_slot_inj k0 x0 k (tr_bulk_loc tp c) Hx0 Hbl_lt Heq) as [_ ->]; pose proof (tr_bulk_slot_bounds c Hc); lia. }
    clearbody st1.
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    exists ppc, cpc', 1; constructor;
      try (rewrite Mn; exact (ti_n_roles _ _ _ _ _ Hinv)); try (rewrite Ms; exact (ti_n_slots _ _ _ _ _ Hinv));
      try (rewrite Mth; exact (ti_threads _ _ _ _ _ Hinv)); try exact (ti_ppc_wf _ _ _ _ _ Hinv);
      try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq (tr_prod k0) rid) ltac:(clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [->|Hnek]; destruct (Nat.eqb_spec c0 c) as [->|Hnec]; cbn;
        [rewrite Nat.eqb_refl; symmetry; exact Hacts'
        |rewrite (proj2 (Nat.eqb_neq (tr_role k c0) rid) ltac:(clear - Hc Hc0 Hnec; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k c0 Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 rid) ltac:(clear - Hrid_lt Hr0; lia)); exact (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn;
        [pose proof (ti_cpc_wf _ _ _ _ _ Hinv k c Hk Hc) as Hwfkc; rewrite Epc in Hwfkc; exact Hwfkc
        |exact (ti_cpc_wf _ _ _ _ _ Hinv k c0 Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros _; rewrite Mmb, Mba, Msyn, Munf; split_and; try exact Q1; try exact Q4; try exact Q13.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [split; [reflexivity | discriminate] | exact (Q2 k c0 Hk0 Hc0) | exact (Q2 k0 c Hk0 Hc0) | exact (Q2 k0 c0 Hk0 Hc0)].
      + intros k0 Hk0; assert (Hb1 : forall c0, bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0))
          by (intro c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc; reflexivity | reflexivity | reflexivity | reflexivity]);
        rewrite !Hb1; exact (Q3 k0 Hk0).
      + intros k0 r0 Hk0 Hr0; destruct (Q5 k0 r0 Hk0 Hr0) as (mbe & Embe & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
        assert (Hsame : forall k1 c1, c_arrL (cpc' k1 c1) r0 = c_arrL (cpc k1 c1) r0 /\ c_arrR (cpc' k1 c1) r0 = c_arrR (cpc k1 c1) r0 /\ c_fenced (cpc' k1 c1) r0 = c_fenced (cpc k1 c1) r0)
          by (intros k1 c1; unfold cpc'; destruct (Nat.eqb_spec k1 k) as [->|]; destruct (Nat.eqb_spec c1 c) as [->|]; cbn [andb]; [rewrite Epc; repeat split | repeat split | repeat split | repeat split]).
        assert (Hsl_r : forall k1 x0, k1 < NC -> In x0 (tr_raw_stage_slots tp r0) -> es_slots st1 (tr_slot tp k1 x0) = es_slots st (tr_slot tp k1 x0))
          by (intros k1 x0 Hk1 Hx0; apply Hsl_non_bulk; [exact Hk1 | exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0) | pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); lia]).
        exists mbe; split; [exact Embe | cbv zeta; split_and; try assumption].
        * intros q0 Hq0; rewrite (proj1 (Hro_eq q0)); exact (E6 q0 Hq0).
        * intros c0 Hc0; rewrite (proj1 (Hsame k0 c0)), (proj1 (proj2 (Hsame (1 - k0) c0))); exact (E7 c0 Hc0).
        * rewrite (proj1 (Hsame k0 0)), (proj1 (Hsame k0 1)), (proj1 (proj2 (Hsame (1 - k0) 0))), (proj1 (proj2 (Hsame (1 - k0) 1))); exact E8.
        * intros c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0; rewrite (proj1 (Hsame k0 c0)) in Harr; rewrite (Hsl_r k0 x0 Hk0 Hx0); exact (E13 c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0).
        * intros Hcl c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0; assert (Hk1 : 1 - k0 < NC) by (unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia); rewrite (proj1 (proj2 (Hsame (1 - k0) c0))) in Harr; rewrite (Hsl_r (1 - k0) x0 Hk1 Hx0); exact (E14 Hcl c0 Hc0 Harr mbf0 Embf0 Hphf x0 Hx0).
        * intros p' cvc0 Hp' Hcvc0; destruct (E15 p' cvc0 Hp' Hcvc0) as (A1 & A2 & A3); split_and.
          -- intros Hst0 Hsp q0; rewrite (proj1 (Hro_eq (tr_prod k0))); exact (A1 Hst0 Hsp q0).
          -- intros c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (proj2 (proj2 (Hsame k0 c0))) in Hfen; rewrite (Hsl_r k0 x0 Hk0 Hx0); exact (A2 c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0).
          -- intros Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0; assert (Hk1 : 1 - k0 < NC) by (unfold NC, tr_n_ctas in *; rewrite Hcl in *; lia); rewrite (proj2 (proj2 (Hsame (1 - k0) c0))) in Hfen; rewrite (Hsl_r (1 - k0) x0 Hk1 Hx0); exact (A3 Hcl c0 Hc0 Hfen mbf0 Embf0 Hphf x0 Hx0).
      + intros k0 r0 Hk0 Hr0; destruct (Q6 k0 r0 Hk0 Hr0) as (mbf & Embf & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18).
        exists mbf; split; [exact Embf | cbv zeta; split_and; try assumption].
        * intros q0 Hq0; rewrite (proj1 (Hro_eq q0)); exact (F3 q0 Hq0).
        * intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [replace (c_entered pc' r0) with (c_entered (cpc k c) r0) by (rewrite Epc; reflexivity) | | |]; exact (F17 _ Hc0).
      + intros q0 s0 Hin; destruct (Q7 q0 s0 Hin) as (k0 & c0 & r0 & x0 & Hk0 & Hc0 & Hr0 & Eq0 & Es0 & Hx0 & Hrr).
        exists k0, c0, r0, x0; split_and; try assumption.
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc in Hrr; exact Hrr | exact Hrr | exact Hrr | exact Hrr].
      + intros k0 r0 x0 Hk0 Hr0 Hx0; cbv zeta.
        assert (Esl_r : es_slots st1 (tr_slot tp k0 x0) = es_slots st (tr_slot tp k0 x0))
          by (apply Hsl_non_bulk; [exact Hk0 | exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0) | pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); lia]).
        rewrite Esl_r; destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [Hsf Hq8]; split.
        * unfold slot_store_fenced, role_env; rewrite Esl_r, Mn; exact Hsf.
        * intros mbf Embf; cbv zeta; destruct (Hq8 mbf Embf) as [A1 A2]; split.
          -- intros Hlc; destruct (A1 Hlc) as (B1 & B2 & B3); split_and; [exact B1 | exact B2 | intros e0 He0; rewrite (proj1 (Hro_eq env_r)); exact (B3 e0 He0)].
          -- intros Hlc; destruct (A2 Hlc) as [A2a A2b]; split; [exact A2a|].
             intros p' Ep'; destruct (A2b p' Ep') as (B1 & B2 & (e0 & B3a & B3b & B3c) & B4); split_and; [exact B1 | exact B2 | |].
             ++ exists e0; rewrite (proj1 (Hro_eq env_r)); split_and; assumption.
             ++ intros rr re Hin; destruct (B4 rr re Hin) as (c' & Hc' & Err & Hle); exists c'; rewrite (proj1 (Hro_eq rr)); split_and; assumption.
      + intros k0 c0 s1 isB Hk0 Hc0 Hs1 ls s0 sl; unfold sl, s0; clear sl s0.
        assert (Eslo : es_slots st1 (tr_slot tp k0 ls) = es_slots st (tr_slot tp k0 ls))
          by (apply Hsl_non_bulk; [exact Hk0 | exact (tr_op_slot_lt_S c0 s1 isB Hc0 Hs1) | pose proof (tr_op_slot_bounds c0 s1 isB Hc0 Hs1) as Hb; cbv zeta in Hb; lia]).
        rewrite Eslo; destruct (Q9 k0 c0 s1 isB Hk0 Hc0 Hs1) as (A1 & A2 & A3 & A4 & A5 & A6); fold ls in A1, A2, A3, A4, A5, A6.
        assert (Hsame : op_just_written (cpc' k0 c0) isB s1 = op_just_written (cpc k0 c0) isB s1 /\
                        op_fenced_since_write (cpc' k0 c0) s1 = op_fenced_since_write (cpc k0 c0) s1 /\
                        c_g_written (cpc' k0 c0) isB = c_g_written (cpc k0 c0) isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc; repeat split | repeat split | repeat split | repeat split]).
        rewrite (proj1 Hsame), (proj1 (proj2 Hsame)), (proj2 (proj2 Hsame)); split_and; try exact A3.
        * eapply owner_eq_wgmma_ext; [|exact A1]; intros q0 _; rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (Hro_eq q0))))))); reflexivity.
        * intros wr we0 Hw; rewrite (proj1 (Hro_eq wr)); exact (A2 wr we0 Hw).
        * intros Hj; destruct (A4 Hj) as [(we0 & Ew & Hle) Hp]; split; [exists we0; rewrite (proj1 (Hro_eq (tr_role k0 c0))); split; assumption | exact Hp].
        * intros Hj; destruct (A5 Hj) as [Hp Hw]; split; [exact Hp | intros we0 Ew; destruct (Hw we0 Ew) as [Hp2 Hle]; split; [exact Hp2 | intros c' Hc'; rewrite (proj1 (Hro_eq (tr_role k0 c'))); exact (Hle c' Hc')]].
        * intros rr re Hin; destruct (A6 rr re Hin) as (c' & Hc' & Err & Hle & Hdisj); exists c'; rewrite (proj1 (Hro_eq rr)); split_and; [exact Hc' | exact Err | exact Hle|].
          assert (Hq : cons_wgmma_queued (cpc' k0 c') = cons_wgmma_queued (cpc k0 c') /\ op_just_retired (cpc' k0 c') s1 = op_just_retired (cpc k0 c') s1)
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn [andb]; [rewrite Epc; split; reflexivity | split; reflexivity | split; reflexivity | split; reflexivity]).
          rewrite (proj1 Hq), (proj2 Hq); destruct Hdisj as [H1 | [H2 | H3]]; [left; exact H1 | right; left; exact H2 | right; right; intros c2 Hc2; rewrite (proj1 (Hro_eq (tr_role k0 c2))); exact (H3 c2 Hc2)].
      + intros k0 c0 p_par isB Hk0 Hc0 Hpp ls sl; unfold sl; clear sl.
        assert (Eslv : es_slots st1 (tr_slot tp k0 ls) = es_slots st (tr_slot tp k0 ls))
          by (apply Hsl_non_bulk; [exact Hk0 | exact (tr_vote_slot_lt_S c0 p_par isB Hc0 Hpp) | pose proof (tr_vote_slot_bounds c0 p_par isB Hc0 Hpp) as Hb; cbv zeta in Hb; lia]).
        rewrite Eslv; pose proof (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp) as Q10'; cbv zeta in Q10'; fold ls in Q10'.
        assert (Hsame : vote_gen (cpc' k0 c0) p_par isB = vote_gen (cpc k0 c0) p_par isB /\
                        bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0) /\
                        forall t', vote_pre_bar1 (cpc' k0 c0) t' isB = vote_pre_bar1 (cpc k0 c0) t' isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc; repeat split | repeat split | repeat split | repeat split]).
        rewrite (proj1 Hsame); destruct (vote_gen (cpc k0 c0) p_par isB) as [|t']; [exact Q10'|].
        destruct Q10' as (stmp & rds & Esl & Hstmp & Hpre & Hrds); exists stmp, rds; split_and; [exact Esl | exact Hstmp | rewrite (proj2 (proj2 Hsame)); exact Hpre | rewrite (proj1 (proj2 Hsame)); exact Hrds].
      + intros k0 Hk0; cbv zeta; rewrite (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (Hro_eq (tr_prod k0)))))))) by (unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia); exact (Q11 k0 Hk0).
      + intros k0 c0 Hk0 Hc0; cbv zeta; destruct (Q12 k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        destruct (Hro_eq (tr_role k0 c0)) as (R1 & R2 & R3 & R4 & R5 & _ & Roth).
        destruct (Nat.eq_dec (tr_role k0 c0) rid) as [Eeq | Hne0].
        * assert (Ekc : k0 = k /\ c0 = c) by (clear - Hc Hc0 Eeq; unfold rid, tr_role, tr_n_roles_cta in *; lia); destruct Ekc as [-> ->].
          assert (Epc' : cpc' k c = pc') by (unfold cpc'; rewrite !Nat.eqb_refl; reflexivity).
          rewrite Epc', R1, R2, R3, R4, R5; fold rid bslot; rewrite Hsl_st1, Nat.eqb_refl, (proj1 Hbulk_rid), (proj2 Hbulk_rid); split_and; try assumption.
          -- unfold pc'; rewrite Epc in C1; exact C1.
          -- unfold pc'; rewrite Epc in C2; exact C2.
          -- intros t0 ck0 sub0 Hpc0; unfold pc' in Hpc0; discriminate.
          -- intros t0 ck0 rem0 Hpc0; unfold pc' in Hpc0; discriminate.
          -- intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; replace (c_fenced pc' r0) with (c_fenced (cpc k c) r0) in Hfen by (rewrite Epc; reflexivity); rewrite Hsl_non_bulk by (try exact Hk; try exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0); pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); lia); exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
          -- unfold pc', sl_b', sl_b; cbn [cons_bulk_stage sl_owner sl_proxy sl_writer]; split_and; try assumption; try reflexivity; exists we; split; [exact Hbw | exact Hble].
        * assert (Epc' : cpc' k0 c0 = cpc k0 c0) by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; try reflexivity; exfalso; apply Hne0; unfold rid; congruence).
          assert (Esl_b0 : es_slots st1 (tr_bulk_slot tp k0 c0) = es_slots st (tr_bulk_slot tp k0 c0)).
          { rewrite Hsl_st1; destruct (Nat.eqb_spec (tr_bulk_slot tp k0 c0) bslot) as [Heq|]; [|reflexivity].
            unfold tr_bulk_slot, bslot in Heq; destruct (tr_slot_inj k0 (tr_bulk_loc tp c0) k (tr_bulk_loc tp c) ltac:(pose proof (tr_bulk_slot_bounds c0 Hc0); unfold S_, tr_S, SR, OP in *; lia) Hbl_lt Heq) as [-> Eloc].
            unfold tr_bulk_loc in Eloc; exfalso; apply Hne0; unfold rid; replace c0 with c by lia; reflexivity. }
          rewrite Epc', Esl_b0, Roth by exact Hne0; split_and; try assumption.
          intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite Hsl_non_bulk by (try exact Hk0; try exact (tr_raw_slot_lt_S r0 x0 Hr0 Hx0); pose proof (tr_raw_slot_bounds r0 x0 Hr0 Hx0); lia); exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0).
  Qed.

  (** Helper: [ActBulkCommit rid] at [TEIBulkCommit]. *)
  Lemma tr_inv_p1_cons_bulk_commit : forall st p ppc cpc k c t post_sc rem_its rest,
    tr_inv_body st p ppc cpc 1 ->
    k < NC -> c < 2 -> t < T ->
    cpc k c = TCPEpi t (Some (TEIBulkCommit post_sc)) rem_its ->
    let pc' := TCPEpi t (Some (TEIBulkPost post_sc)) rem_its in
    cons_pc_acts k c pc' = rest ->
    epoch_step_outcome st (ActBulkCommit (tr_role k c)) <> StepErr /\
    (forall st', epoch_step st (ActBulkCommit (tr_role k c)) = Some st' ->
      tr_inv st' (set_prog p (tr_role k c) rest)).
  Proof.
    intros st p ppc cpc k c t post_sc rem_its rest Hinv Hk Hc Ht Epc pc' Hacts'.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    set (rid := tr_role k c). set (bslot := tr_bulk_slot tp k c).
    assert (Hrid_lt : rid < NC * tr_n_roles_cta) by (unfold rid, tr_role, tr_n_roles_cta; lia).
    assert (Hwf_act : act_wf st (ActBulkCommit rid) = true)
      by (apply (tr_act_wf_simple tp st (ActBulkCommit rid) (ti_n_roles _ _ _ _ _ Hinv) (ti_n_slots _ _ _ _ _ Hinv) (ti_threads _ _ _ _ _ Hinv)); exact Hrid_lt).
    destruct (Q12 k c Hk Hc) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8); fold rid bslot in K1, K2, K3, K4, K5, K6, K7, K8.
    rewrite Epc in K8; cbn [cons_bulk_stage] in K8; destruct K8 as (Hbq & Hbp & Hbo & Hbpx & _).
    set (rs := es_roles st rid).
    set (rs' := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs)
                  (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs)
                  [[bslot]] []).
    set (st1 := upd_role st rid rs').
    assert (Hstep : epoch_step st (ActBulkCommit rid) = Some st1).
    { unfold epoch_step; rewrite Hwf_act; cbn [epoch_step_core]; unfold st1, rs', rs; cbv zeta; fold rid; rewrite Hbq, Hbp; reflexivity. }
    split; [apply (epoch_step_outcome_of_some _ _ st1 Hstep)|].
    intros st' Hst'; rewrite Hstep in Hst'; injection Hst' as <-.
    assert (Hmeta1 : es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
                     es_role_threads st1 = es_role_threads st /\ es_slots st1 = es_slots st /\
                     es_mbars st1 = es_mbars st /\ es_bars st1 = es_bars st /\
                     es_syncs st1 = es_syncs st /\ es_unfenced st1 = es_unfenced st)
      by (unfold st1; repeat split).
    destruct Hmeta1 as (Mn & Ms & Mth & Msl & Mmb & Mba & Msyn & Munf).
    assert (Hro_eq : forall q,
      rs_vc (es_roles st1 q) = rs_vc (es_roles st q) /\
      rs_wgmma_queue (es_roles st1 q) = rs_wgmma_queue (es_roles st q) /\
      rs_wgmma_pending_smem (es_roles st1 q) = rs_wgmma_pending_smem (es_roles st q) /\
      rs_wgmma_pending_regs (es_roles st1 q) = rs_wgmma_pending_regs (es_roles st q) /\
      rs_wgmma_touched_regs (es_roles st1 q) = rs_wgmma_touched_regs (es_roles st q) /\
      wgq_of (es_roles st1 q) = wgq_of (es_roles st q) /\
      (q <> rid -> es_roles st1 q = es_roles st q)).
    { intro q; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q rid) as [->|];
        [unfold rs', rs, wgq_of; repeat split; intro H; exfalso; exact (H eq_refl) | repeat split]. }
    assert (Hbulk_rid : rs_bulk_queue (es_roles st1 rid) = [[bslot]] /\ rs_bulk_pending (es_roles st1 rid) = [])
      by (unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; split; reflexivity).
    clearbody st1.
    set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
    exists ppc, cpc', 1; constructor;
      try (rewrite Mn; exact (ti_n_roles _ _ _ _ _ Hinv)); try (rewrite Ms; exact (ti_n_slots _ _ _ _ _ Hinv));
      try (rewrite Mth; exact (ti_threads _ _ _ _ _ Hinv)); try exact (ti_ppc_wf _ _ _ _ _ Hinv);
      try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
    - intros k0 Hk0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq (tr_prod k0) rid) ltac:(clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
    - intros k0 c0 Hk0 Hc0; unfold set_prog, cpc'; destruct (Nat.eqb_spec k0 k) as [->|Hnek]; destruct (Nat.eqb_spec c0 c) as [->|Hnec]; cbn;
        [rewrite Nat.eqb_refl; symmetry; exact Hacts'
        |rewrite (proj2 (Nat.eqb_neq (tr_role k c0) rid) ltac:(clear - Hc Hc0 Hnec; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k c0 Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c Hk0 Hc0)
        |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 rid) ltac:(clear - Hrid_lt Hr0; lia)); exact (ti_progs_oob _ _ _ _ _ Hinv r0 Hr0).
    - intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn;
        [pose proof (ti_cpc_wf _ _ _ _ _ Hinv k c Hk Hc) as Hwfkc; rewrite Epc in Hwfkc; exact Hwfkc
        |exact (ti_cpc_wf _ _ _ _ _ Hinv k c0 Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
    - intros _; rewrite Msl, Mmb, Mba, Msyn, Munf; split_and; try exact Q1; try exact Q4; try exact Q13.
      + intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [split; [reflexivity | discriminate] | exact (Q2 k c0 Hk0 Hc0) | exact (Q2 k0 c Hk0 Hc0) | exact (Q2 k0 c0 Hk0 Hc0)].
      + intros k0 Hk0; assert (Hb1 : forall c0, bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0))
          by (intro c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc; reflexivity | reflexivity | reflexivity | reflexivity]);
        rewrite !Hb1; exact (Q3 k0 Hk0).
      + intros k0 r0 Hk0 Hr0; destruct (Q5 k0 r0 Hk0 Hr0) as (mbe & Embe & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
        assert (Hsame : forall k1 c1, c_arrL (cpc' k1 c1) r0 = c_arrL (cpc k1 c1) r0 /\ c_arrR (cpc' k1 c1) r0 = c_arrR (cpc k1 c1) r0 /\ c_fenced (cpc' k1 c1) r0 = c_fenced (cpc k1 c1) r0)
          by (intros k1 c1; unfold cpc'; destruct (Nat.eqb_spec k1 k) as [->|]; destruct (Nat.eqb_spec c1 c) as [->|]; cbn [andb]; [rewrite Epc; repeat split | repeat split | repeat split | repeat split]).
        exists mbe; split; [exact Embe | cbv zeta; split_and; try assumption].
        * intros q0 Hq0; rewrite (proj1 (Hro_eq q0)); exact (E6 q0 Hq0).
        * intros c0 Hc0; rewrite (proj1 (Hsame k0 c0)), (proj1 (proj2 (Hsame (1 - k0) c0))); exact (E7 c0 Hc0).
        * rewrite (proj1 (Hsame k0 0)), (proj1 (Hsame k0 1)), (proj1 (proj2 (Hsame (1 - k0) 0))), (proj1 (proj2 (Hsame (1 - k0) 1))); exact E8.
        * intros c0 Hc0 Harr; rewrite (proj1 (Hsame k0 c0)) in Harr; exact (E13 c0 Hc0 Harr).
        * intros Hcl c0 Hc0 Harr; rewrite (proj1 (proj2 (Hsame (1 - k0) c0))) in Harr; exact (E14 Hcl c0 Hc0 Harr).
        * intros p' cvc0 Hp' Hcvc0; destruct (E15 p' cvc0 Hp' Hcvc0) as (A1 & A2 & A3); split_and.
          -- intros Hst0 Hsp q0; rewrite (proj1 (Hro_eq (tr_prod k0))); exact (A1 Hst0 Hsp q0).
          -- intros c0 Hc0 Hfen; rewrite (proj2 (proj2 (Hsame k0 c0))) in Hfen; exact (A2 c0 Hc0 Hfen).
          -- intros Hcl c0 Hc0 Hfen; rewrite (proj2 (proj2 (Hsame (1 - k0) c0))) in Hfen; exact (A3 Hcl c0 Hc0 Hfen).
      + intros k0 r0 Hk0 Hr0; destruct (Q6 k0 r0 Hk0 Hr0) as (mbf & Embf & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18).
        exists mbf; split; [exact Embf | cbv zeta; split_and; try assumption].
        * intros q0 Hq0; rewrite (proj1 (Hro_eq q0)); exact (F3 q0 Hq0).
        * intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [replace (c_entered pc' r0) with (c_entered (cpc k c) r0) by (rewrite Epc; reflexivity) | | |]; exact (F17 _ Hc0).
      + intros q0 s0 Hin; destruct (Q7 q0 s0 Hin) as (k0 & c0 & r0 & x0 & Hk0 & Hc0 & Hr0 & Eq0 & Es0 & Hx0 & Hrr).
        exists k0, c0, r0, x0; split_and; try assumption.
        unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc in Hrr; exact Hrr | exact Hrr | exact Hrr | exact Hrr].
      + intros k0 r0 x0 Hk0 Hr0 Hx0; cbv zeta; destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [Hsf Hq8]; split.
        * unfold slot_store_fenced, role_env; rewrite Msl, Mn; exact Hsf.
        * intros mbf Embf; cbv zeta; destruct (Hq8 mbf Embf) as [A1 A2]; split.
          -- intros Hlc; destruct (A1 Hlc) as (B1 & B2 & B3); split_and; [exact B1 | exact B2 | intros e0 He0; rewrite (proj1 (Hro_eq env_r)); exact (B3 e0 He0)].
          -- intros Hlc; destruct (A2 Hlc) as [A2a A2b]; split; [exact A2a|].
             intros p' Ep'; destruct (A2b p' Ep') as (B1 & B2 & (e0 & B3a & B3b & B3c) & B4); split_and; [exact B1 | exact B2 | |].
             ++ exists e0; rewrite (proj1 (Hro_eq env_r)); split_and; assumption.
             ++ intros rr re Hin; destruct (B4 rr re Hin) as (c' & Hc' & Err & Hle); exists c'; rewrite (proj1 (Hro_eq rr)); split_and; assumption.
      + intros k0 c0 s1 isB Hk0 Hc0 Hs1 ls s0 sl; unfold sl, s0; clear sl s0.
        destruct (Q9 k0 c0 s1 isB Hk0 Hc0 Hs1) as (A1 & A2 & A3 & A4 & A5 & A6); fold ls in A1, A2, A3, A4, A5, A6.
        assert (Hsame : op_just_written (cpc' k0 c0) isB s1 = op_just_written (cpc k0 c0) isB s1 /\
                        op_fenced_since_write (cpc' k0 c0) s1 = op_fenced_since_write (cpc k0 c0) s1 /\
                        c_g_written (cpc' k0 c0) isB = c_g_written (cpc k0 c0) isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc; repeat split | repeat split | repeat split | repeat split]).
        rewrite (proj1 Hsame), (proj1 (proj2 Hsame)), (proj2 (proj2 Hsame)); split_and; try exact A3.
        * eapply owner_eq_wgmma_ext; [|exact A1]; intros q0 _; rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (Hro_eq q0))))))); reflexivity.
        * intros wr we0 Hw; rewrite (proj1 (Hro_eq wr)); exact (A2 wr we0 Hw).
        * intros Hj; destruct (A4 Hj) as [(we & Ew & Hle) Hp]; split; [exists we; rewrite (proj1 (Hro_eq (tr_role k0 c0))); split; assumption | exact Hp].
        * intros Hj; destruct (A5 Hj) as [Hp Hw]; split; [exact Hp | intros we Ew; destruct (Hw we Ew) as [Hp2 Hle]; split; [exact Hp2 | intros c' Hc'; rewrite (proj1 (Hro_eq (tr_role k0 c'))); exact (Hle c' Hc')]].
        * intros rr re Hin; destruct (A6 rr re Hin) as (c' & Hc' & Err & Hle & Hdisj); exists c'; rewrite (proj1 (Hro_eq rr)); split_and; [exact Hc' | exact Err | exact Hle|].
          assert (Hq : cons_wgmma_queued (cpc' k0 c') = cons_wgmma_queued (cpc k0 c') /\ op_just_retired (cpc' k0 c') s1 = op_just_retired (cpc k0 c') s1)
            by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn [andb]; [rewrite Epc; split; reflexivity | split; reflexivity | split; reflexivity | split; reflexivity]).
          rewrite (proj1 Hq), (proj2 Hq); destruct Hdisj as [H1 | [H2 | H3]]; [left; exact H1 | right; left; exact H2 | right; right; intros c2 Hc2; rewrite (proj1 (Hro_eq (tr_role k0 c2))); exact (H3 c2 Hc2)].
      + intros k0 c0 p_par isB Hk0 Hc0 Hpp ls sl; unfold sl; clear sl.
        pose proof (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp) as Q10'; cbv zeta in Q10'; fold ls in Q10'.
        assert (Hsame : vote_gen (cpc' k0 c0) p_par isB = vote_gen (cpc k0 c0) p_par isB /\
                        bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0) /\
                        forall t', vote_pre_bar1 (cpc' k0 c0) t' isB = vote_pre_bar1 (cpc k0 c0) t' isB)
          by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite Epc; repeat split | repeat split | repeat split | repeat split]).
        rewrite (proj1 Hsame); destruct (vote_gen (cpc k0 c0) p_par isB) as [|t']; [exact Q10'|].
        destruct Q10' as (stmp & rds & Esl & Hstmp & Hpre & Hrds); exists stmp, rds; split_and; [exact Esl | exact Hstmp | rewrite (proj2 (proj2 Hsame)); exact Hpre | rewrite (proj1 (proj2 Hsame)); exact Hrds].
      + intros k0 Hk0; cbv zeta; rewrite (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (Hro_eq (tr_prod k0)))))))) by (unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia); exact (Q11 k0 Hk0).
      + intros k0 c0 Hk0 Hc0; cbv zeta; destruct (Q12 k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
        destruct (Hro_eq (tr_role k0 c0)) as (R1 & R2 & R3 & R4 & R5 & _ & Roth).
        destruct (Nat.eq_dec (tr_role k0 c0) rid) as [Eeq | Hne0].
        * assert (Ekc : k0 = k /\ c0 = c) by (clear - Hc Hc0 Eeq; unfold rid, tr_role, tr_n_roles_cta in *; lia); destruct Ekc as [-> ->].
          assert (Epc' : cpc' k c = pc') by (unfold cpc'; rewrite !Nat.eqb_refl; reflexivity).
          rewrite Epc', R1, R2, R3, R4, R5; fold rid bslot; rewrite (proj1 Hbulk_rid), (proj2 Hbulk_rid); split_and; try assumption.
          -- unfold pc'; rewrite Epc in C1; exact C1.
          -- unfold pc'; rewrite Epc in C2; exact C2.
          -- intros t0 ck0 sub0 Hpc0; unfold pc' in Hpc0; discriminate.
          -- intros t0 ck0 rem0 Hpc0; unfold pc' in Hpc0; discriminate.
          -- intros r0 p' Hr0 Hfen; replace (c_fenced pc' r0) with (c_fenced (cpc k c) r0) in Hfen by (rewrite Epc; reflexivity); exact (C5 r0 p' Hr0 Hfen).
          -- unfold pc'; cbn [cons_bulk_stage]; split; [reflexivity | right; split_and; try reflexivity; assumption].
        * assert (Epc' : cpc' k0 c0 = cpc k0 c0) by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; try reflexivity; exfalso; apply Hne0; unfold rid; congruence).
          rewrite Epc', Roth by exact Hne0; split_and; try assumption.
  Qed.

  (** Phase 1 Consumer single-role step dispatcher. *)
  Lemma tr_inv_p1_cons_step : forall st p ppc cpc k c a rest,
    tr_inv_body st p ppc cpc 1 ->
    k < NC -> c < 2 ->
    cons_pc_head (cpc k c) ->
    p (tr_role k c) = a :: rest ->
    act_role a = Some (tr_role k c) ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> tr_inv st' (set_prog p (tr_role k c) rest)).
  Proof.
    intros st p ppc cpc k c a rest Hinv Hk Hc Hhd Hp Hra.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    pose proof (ti_progs_cons _ _ _ _ _ Hinv k c Hk Hc) as Hpc_eq.
    pose proof (ti_cpc_wf _ _ _ _ _ Hinv k c Hk Hc) as Hwf_kc.
    destruct (Q2 k c Hk Hc) as [Hni Hnd].
    rewrite Hp in Hpc_eq.
    destruct (cpc k c) as [rem | | | rem | t rem | t ck sub | t | t sub | t msb rem_its | | rem | | ] eqn:Epc;
      cbn [cons_pc_acts cons_pc_head tcp_in_init cpc_wf] in *;
      try discriminate; try contradiction.
    - (* TCPPre (a0 :: rem') *)
      destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hpc_eq; injection Hpc_eq as Ea Erest; subst a rest.
      cbn [forallb] in Hwf_kc; apply andb_prop in Hwf_kc as [Ha0 Hrem'].
      eapply tr_inv_p1_scalar_cons with (pc' := TCPPre rem'); try eassumption;
        try solve [try rewrite Epc; repeat split; try assumption; try reflexivity; try (intro; discriminate)];
        try solve [intros; try rewrite Epc; reflexivity]; try solve [intros; rewrite Epc in *; assumption]; try solve [intros ? ? ? H; discriminate].
      left; try rewrite Epc; repeat split; try reflexivity; assumption.
    - (* TCPTilePre t (a0 :: rem') *)
      destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hpc_eq; injection Hpc_eq as Ea Erest; subst a rest.
      destruct Hwf_kc as [Ht Hfa]; cbn [forallb] in Hfa; apply andb_prop in Hfa as [Ha0 Hrem'].
      eapply tr_inv_p1_scalar_cons with (pc' := TCPTilePre t rem'); try eassumption;
        try solve [try rewrite Epc; repeat split; try assumption; try reflexivity; try (intro; discriminate)];
        try solve [intros; try rewrite Epc; reflexivity]; try solve [intros; rewrite Epc in *; assumption]; try solve [intros ? ? ? H; discriminate].
      left; try rewrite Epc; repeat split; try reflexivity; assumption.
    - (* TCPChunk t ck sub *)
      destruct Hwf_kc as (Ht & Hck & Hswf).
      destruct sub as [rem | | | rem | | rem | | rem | | rem | | | | | rem | | rem | | rem | | rem];
        cbn [cons_chunk_sub_acts] in Hpc_eq;
        unfold tr_bar1 in Hpc_eq;
        try (injection Hpc_eq as Ea _; rewrite Ea in Hra; unfold tr_bar1, csync in Hra; cbn in Hra; discriminate).
      + (* TCCPre *)
        destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hpc_eq; injection Hpc_eq as Ea Erest; subst a rest.
        cbn [forallb] in Hswf; apply andb_prop in Hswf as [Ha0 Hrem'].
        eapply tr_inv_p1_scalar_cons with (pc' := TCPChunk t ck (TCCPre rem')); try eassumption;
          try solve [try rewrite Epc; repeat split; try assumption; try reflexivity; try (intro; discriminate)];
          try solve [intros; try rewrite Epc; reflexivity]; try solve [intros; rewrite Epc in *; assumption];
          try solve [intros ? ? ? H; injection H as <- <- <-; exact I];
          try solve [intros ? ? ? H; discriminate].
        right; exact Ha0.
      + (* TCCWait1: ActWgmmaWait rid 1 *)
        injection Hpc_eq as Ea Erest; subst a rest.
        set (pc' := TCPChunk t ck (if negb (tr_split tp) then TCCBar1Pre else TCCAfterW1 (trp_cons_chunk_after_w1 P k c t ck))).
        assert (Hacts' : cons_pc_acts k c pc' =
          (if negb (tr_split tp) then [tr_bar1 k] else []) ++ trp_cons_chunk_after_w1 P k c t ck ++
          [ActMbarTryWait (tr_role k c) (tr_mfull tp k ((t * C + ck) mod SR)) (Nat.odd ((t * C + ck) / SR)) false] ++
          trp_cons_rd_pre P k c t ck ++ [ActGenericWrite (tr_role k c) (tr_slot tp k (tr_opA_loc tp c ((t * C + ck) mod OP)))] ++
          trp_cons_rd_mid P k c t ck ++ [ActGenericWrite (tr_role k c) (tr_slot tp k (tr_opB_loc tp c ((t * C + ck) mod OP)))] ++
          trp_cons_rd_post P k c t ck ++ [ActFenceProxyAsync (tr_role k c) false; ActMbarArrive (tr_role k c) (tr_mempty tp k ((t * C + ck) mod SR)) 1 false] ++
          (if tr_clustered tp then [ActMbarArriveWarps (tr_role k c) (tr_mempty tp (1 - k) ((t * C + ck) mod SR))] else []) ++
          [tr_bar1 k] ++ trp_cons_chunk_pre_wg P k c t ck ++ [ActWgmmaFence (tr_role k c)] ++ trp_cons_chunk_iss P k c t ck ++
          [ActWgmmaCommit (tr_role k c)] ++ trp_cons_chunk_post_wg P k c t ck ++
          (if tr_do_promo tp C ck then [ActWgmmaWait (tr_role k c) 0] ++ trp_cons_chunk_promo P k c t ck else []) ++
          cons_chunks_from k c t (S ck))
          by (unfold pc'; case (tr_split tp); reflexivity).
        eapply tr_inv_p1_cons_wgmma_wait with (pc' := pc'); try eassumption;
          try solve [unfold pc'; try rewrite Epc; case_eq (tr_split tp); intro Hsp; cbn [negb tcp_in_init bar1_epoch cons_wgmma_pending op_just_written op_fenced_since_write c_g_written vote_gen vote_pre_bar1 cons_bulk_stage]; rewrite ?Hsp; reflexivity];
          try solve [intros; unfold pc'; try rewrite Epc; case_eq (tr_split tp); intro Hsp; cbn [negb c_entered c_fenced c_arrL c_arrR cons_reading_raw op_just_written op_fenced_since_write c_g_written vote_gen vote_pre_bar1]; rewrite ?Hsp; repeat split];
          try solve [intros ? ? ? H; unfold pc' in H; case_eq (tr_split tp); intros Hsp; rewrite Hsp in H; injection H as <- <- <-; exact I];
          try solve [intros ? ? ? H; unfold pc' in H; case_eq (tr_split tp); intros Hsp; rewrite Hsp in H; discriminate].
        * unfold pc'; case_eq (tr_split tp); intros Hsp; cbn [negb cpc_wf]; split_and; try assumption; exact (trp_Hcons_chunk_after_w1 tp P Hpok k c t ck Hk Hc Ht Hck).
        * unfold pc'; case (tr_split tp); intro; discriminate.
        * unfold pc'; rewrite Epc; cbn [cons_wgmma_queued];
            destruct ((ck =? 0) || tr_do_promo tp C (ck - 1)); [case (tr_split tp); reflexivity|];
            destruct ((ck =? 1) || tr_do_promo tp C (ck - 2)); case (tr_split tp); reflexivity.
        * intros s0 Hs0; unfold pc'; rewrite Epc; cbn [cons_wgmma_queued op_just_retired]; split.
          -- intro Hin; destruct (Nat.eqb_spec ck 0) as [->|Hn0]; [cbn in Hin; contradiction|];
               destruct (tr_do_promo tp C (ck - 1)) eqn:Ep1; [cbn in Hin; contradiction|];
               destruct (Nat.eqb_spec ck 1) as [->|Hn1]; [cbn in Hin; contradiction|];
               destruct (tr_do_promo tp C (ck - 2)) eqn:Ep2; [cbn in Hin; contradiction|];
               cbn in Hin; destruct Hin as [-> | []];
               case_eq (tr_split tp); intros Hsp; cbn [negb op_just_retired]; rewrite ?Hsp, Nat.eqb_refl, ?(proj2 (Nat.eqb_neq ck 0) Hn0), ?(proj2 (Nat.eqb_neq ck 1) Hn1); cbn [negb andb orb]; reflexivity.
          -- intro Hret; case_eq (tr_split tp); intros Hsp; rewrite Hsp in Hret; cbn [negb op_just_retired] in Hret |- *;
               [rewrite Hret, Bool.orb_true_r; reflexivity | discriminate].
      + (* TCCAfterW1 *)
        destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hpc_eq; injection Hpc_eq as Ea Erest; subst a rest.
        cbn [forallb] in Hswf; apply andb_prop in Hswf as [Ha0 Hrem'].
        eapply tr_inv_p1_scalar_cons with (pc' := TCPChunk t ck (TCCAfterW1 rem')); try eassumption;
          try solve [try rewrite Epc; repeat split; try assumption; try reflexivity; try (intro; discriminate)];
          try solve [intros; try rewrite Epc; reflexivity]; try solve [intros; rewrite Epc in *; assumption];
          try solve [intros ? ? ? H; injection H as <- <- <-; exact I];
          try solve [intros ? ? ? H; discriminate].
        right; exact Ha0.
      + (* TCCMbarWait *)
        injection Hpc_eq as Ea Erest; subst a rest.
        eapply tr_inv_p1_cons_mbar_wait; try eassumption; reflexivity.
      + (* TCCRdPre *)
        destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hpc_eq; injection Hpc_eq as Ea Erest; subst a rest.
        cbn [forallb] in Hswf; apply andb_prop in Hswf as [Ha0 Hrem'].
        unfold tr_is_round_rd in Ha0; apply orb_prop in Ha0 as [Hsc | Hrd].
        * eapply tr_inv_p1_scalar_cons with (pc' := TCPChunk t ck (TCCRdPre rem')); try eassumption;
            try solve [try rewrite Epc; repeat split; try assumption; try reflexivity; try (intro; discriminate)];
            try solve [intros; try rewrite Epc; reflexivity]; try solve [intros; rewrite Epc in *; assumption];
            try solve [intros ? ? ? H; injection H as <- <- <-; exists (TCCRdPre (a0 :: rem')); split; [exact Epc | exact I]];
            try solve [intros ? ? ? H; discriminate].
          right; exact Hsc.
        * destruct a0; try discriminate; apply andb_prop in Hrd as [Hq Hxin]; apply Nat.eqb_eq in Hq; subst r.
          apply nat_in_list_true_iff, in_map_iff in Hxin as (x & <- & Hx).
          eapply tr_inv_p1_cons_raw_read with (sub := TCCRdPre (ActGenericRead (tr_role k c) (tr_slot tp k x) :: rem')) (sub' := TCCRdPre rem');
            try eassumption; try exact I; [cbn [cpc_wf]; repeat split; assumption | reflexivity].
      + (* TCCWrOpA *)
        injection Hpc_eq as Ea Erest; subst a rest.
        eapply tr_inv_p1_cons_op_write with (isB_w := false); try eassumption; reflexivity.
      + (* TCCRdMid *)
        destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hpc_eq; injection Hpc_eq as Ea Erest; subst a rest.
        cbn [forallb] in Hswf; apply andb_prop in Hswf as [Ha0 Hrem'].
        unfold tr_is_round_rd in Ha0; apply orb_prop in Ha0 as [Hsc | Hrd].
        * eapply tr_inv_p1_scalar_cons with (pc' := TCPChunk t ck (TCCRdMid rem')); try eassumption;
            try solve [try rewrite Epc; repeat split; try assumption; try reflexivity; try (intro; discriminate)];
            try solve [intros; try rewrite Epc; reflexivity]; try solve [intros; rewrite Epc in *; assumption];
            try solve [intros ? ? ? H; injection H as <- <- <-; exists (TCCRdMid (a0 :: rem')); split; [exact Epc | exact I]];
            try solve [intros ? ? ? H; discriminate].
          right; exact Hsc.
        * destruct a0; try discriminate; apply andb_prop in Hrd as [Hq Hxin]; apply Nat.eqb_eq in Hq; subst r.
          apply nat_in_list_true_iff, in_map_iff in Hxin as (x & <- & Hx).
          eapply tr_inv_p1_cons_raw_read with (sub := TCCRdMid (ActGenericRead (tr_role k c) (tr_slot tp k x) :: rem')) (sub' := TCCRdMid rem');
            try eassumption; try exact I; [cbn [cpc_wf]; repeat split; assumption | reflexivity].
      + (* TCCWrOpB *)
        injection Hpc_eq as Ea Erest; subst a rest.
        eapply tr_inv_p1_cons_op_write with (isB_w := true); try eassumption; reflexivity.
      + (* TCCRdPost *)
        destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hpc_eq; injection Hpc_eq as Ea Erest; subst a rest.
        cbn [forallb] in Hswf; apply andb_prop in Hswf as [Ha0 Hrem'].
        unfold tr_is_round_rd in Ha0; apply orb_prop in Ha0 as [Hsc | Hrd].
        * eapply tr_inv_p1_scalar_cons with (pc' := TCPChunk t ck (TCCRdPost rem')); try eassumption;
            try solve [try rewrite Epc; repeat split; try assumption; try reflexivity; try (intro; discriminate)];
            try solve [intros; try rewrite Epc; reflexivity]; try solve [intros; rewrite Epc in *; assumption];
            try solve [intros ? ? ? H; injection H as <- <- <-; exists (TCCRdPost (a0 :: rem')); split; [exact Epc | exact I]];
            try solve [intros ? ? ? H; discriminate].
          right; exact Hsc.
        * destruct a0; try discriminate; apply andb_prop in Hrd as [Hq Hxin]; apply Nat.eqb_eq in Hq; subst r.
          apply nat_in_list_true_iff, in_map_iff in Hxin as (x & <- & Hx).
          eapply tr_inv_p1_cons_raw_read with (sub := TCCRdPost (ActGenericRead (tr_role k c) (tr_slot tp k x) :: rem')) (sub' := TCCRdPost rem');
            try eassumption; try exact I; [cbn [cpc_wf]; repeat split; assumption | reflexivity].
      + (* TCCFenceProxy *)
        injection Hpc_eq as Ea Erest; subst a rest.
        eapply tr_inv_p1_cons_fence_proxy; try eassumption; reflexivity.
      + (* TCCArrL *)
        injection Hpc_eq as Ea Erest; subst a rest.
        eapply tr_inv_p1_cons_arr with (is_remote := false); try eassumption; [discriminate | case (tr_clustered tp); reflexivity].
      + (* TCCArrR *)
        injection Hpc_eq as Ea Erest; subst a rest.
        eapply tr_inv_p1_cons_arr with (is_remote := true); try eassumption; [intro; exact Hswf | reflexivity].
      + (* TCCPreWg *)
        destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hpc_eq; injection Hpc_eq as Ea Erest; subst a rest.
        cbn [forallb] in Hswf; apply andb_prop in Hswf as [Ha0 Hrem'].
        eapply tr_inv_p1_scalar_cons with (pc' := TCPChunk t ck (TCCPreWg rem')); try eassumption;
          try solve [try rewrite Epc; repeat split; try assumption; try reflexivity; try (intro; discriminate)];
          try solve [intros; try rewrite Epc; reflexivity]; try solve [intros; rewrite Epc in *; assumption];
          try solve [intros ? ? ? H; injection H as <- <- <-; exists (TCCPreWg (a0 :: rem')); split; [exact Epc | exact I]];
          try solve [intros ? ? ? H; discriminate].
        right; exact Ha0.
      + (* TCCWgFence *)
        injection Hpc_eq as Ea Erest; subst a rest.
        eapply tr_inv_p1_cons_wg_fence; try eassumption; reflexivity.
      + (* TCCWgIss *)
        destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hpc_eq; injection Hpc_eq as Ea Erest; subst a rest.
        cbn [forallb] in Hswf; apply andb_prop in Hswf as [Ha0 Hrem'].
        unfold tr_is_iss in Ha0; apply orb_prop in Ha0 as [Hsc | Hiss].
        * eapply tr_inv_p1_scalar_cons with (pc' := TCPChunk t ck (TCCWgIss rem')); try eassumption;
            try solve [try rewrite Epc; repeat split; try assumption; try reflexivity; try (intro; discriminate)];
            try solve [intros; try rewrite Epc; reflexivity]; try solve [intros; rewrite Epc in *; assumption];
            try solve [intros ? ? ? H; injection H as <- <- <-; exists (TCCWgIss (a0 :: rem')); split; [exact Epc | exact I]];
            try solve [intros ? ? ? H; injection H as <- <- <-; split; [exact Hsc | exists (a0 :: rem'); exact Epc]].
          right; exact Hsc.
        * destruct a0; try discriminate; apply andb_prop in Hiss as [Hiss _]; apply andb_prop in Hiss as [Hiss _]; apply andb_prop in Hiss as [Hiss _]; apply andb_prop in Hiss as [Hq _]; apply Nat.eqb_eq in Hq; subst r.
          eapply tr_inv_p1_cons_wg_iss; try eassumption; reflexivity.
      + (* TCCWgComm *)
        injection Hpc_eq as Ea Erest; subst a rest.
        eapply tr_inv_p1_cons_wg_comm; try eassumption; reflexivity.
      + (* TCCPostWg *)
        destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hpc_eq; injection Hpc_eq as Ea Erest; subst a rest.
        cbn [forallb] in Hswf; apply andb_prop in Hswf as [Ha0 Hrem'].
        eapply tr_inv_p1_scalar_cons with (pc' := TCPChunk t ck (TCCPostWg rem')); try eassumption;
          try solve [try rewrite Epc; repeat split; try assumption; try reflexivity; try (intro; discriminate)];
          try solve [intros; try rewrite Epc; reflexivity]; try solve [intros; rewrite Epc in *; assumption];
          try solve [intros ? ? ? H; injection H as <- <- <-; exists (TCCPostWg (a0 :: rem')); split; [exact Epc | exact I]];
          try solve [intros ? ? ? H; discriminate].
        right; exact Ha0.
      + (* TCCPromoWait: ActWgmmaWait rid 0 *)
        injection Hpc_eq as Ea Erest; subst a rest.
        assert (Hsp : tr_split tp = true) by (unfold tr_do_promo in Hswf; apply andb_prop in Hswf; exact (proj1 Hswf)).
        eapply tr_inv_p1_cons_wgmma_wait with (pc' := TCPChunk t ck (TCCPromoSc (trp_cons_chunk_promo P k c t ck))); try eassumption;
          try solve [try rewrite Epc; reflexivity];
          try solve [intros; try rewrite Epc; repeat split];
          try solve [intros ? ? ? H; injection H as <- <- <-; exists TCCPromoWait; split; [exact Epc | exact I]];
          try solve [intros ? ? ? H; discriminate].
        * cbn [cpc_wf]; split_and; [exact Ht | exact Hck | exact Hswf | exact (trp_Hcons_chunk_promo tp P Hpok k c t ck Hk Hc Ht Hck)].
        * intro; discriminate.
        * rewrite Epc; cbn [cons_wgmma_queued]; destruct ((ck =? 0) || tr_do_promo tp C (ck - 1)); reflexivity.
        * intros s0 Hs0; rewrite Epc; cbn [cons_wgmma_queued op_just_retired]; rewrite Hsp; split; [|discriminate].
          intro Hin; destruct (Nat.eqb_spec ck 0) as [->|Hn0]; cbn in Hin;
            [destruct Hin as [->|[]]; rewrite Nat.eqb_refl; reflexivity|];
            destruct (tr_do_promo tp C (ck - 1)); cbn in Hin;
            [destruct Hin as [->|[]]; rewrite Nat.eqb_refl; reflexivity
            |destruct Hin as [->|[->|[]]]; rewrite Nat.eqb_refl; rewrite ?(proj2 (Nat.eqb_neq ck 0) Hn0); cbn [negb andb orb]; rewrite ?Bool.orb_true_r; reflexivity].
      + (* TCCPromoSc *)
        destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hpc_eq; injection Hpc_eq as Ea Erest; subst a rest.
        destruct Hswf as [Hpr Hfa]; cbn [forallb] in Hfa; apply andb_prop in Hfa as [Ha0 Hrem'].
        eapply tr_inv_p1_scalar_cons with (pc' := TCPChunk t ck (TCCPromoSc rem')); try eassumption;
          try solve [try rewrite Epc; repeat split; try assumption; try reflexivity; try (intro; discriminate)];
          try solve [intros; try rewrite Epc; reflexivity]; try solve [intros; rewrite Epc in *; assumption];
          try solve [intros ? ? ? H; injection H as <- <- <-; exists (TCCPromoSc (a0 :: rem')); split; [exact Epc | exact I]];
          try solve [intros ? ? ? H; discriminate].
        left; try rewrite Epc; repeat split; try reflexivity; assumption.
    - (* TCPTileDrain t: ActWgmmaWait rid 0 *)
      destruct Hwf_kc as [Ht Hsp].
      injection Hpc_eq as Ea Erest; subst a rest.
      eapply tr_inv_p1_cons_wgmma_wait with (pc' := TCPVote t (TCVPre (trp_cons_vote_pre P k c t))); try eassumption;
        try solve [try rewrite Epc; reflexivity];
        try solve [intros; try rewrite Epc; repeat split];
        try solve [intros ? ? ? H; discriminate].
      + cbn [cpc_wf]; split; [exact Ht | exact (trp_Hcons_vote_pre tp P Hpok k c t Hk Hc Ht)].
      + intro; discriminate.
      + unfold cons_pc_acts, cons_vote_sub_acts, tr_cons_vote_acts; rewrite <- !app_assoc; reflexivity.
      + rewrite Epc; cbn [cons_wgmma_queued]; destruct (C =? 1); reflexivity.
      + intros p_par isB _; rewrite Epc; cbn [vote_gen]; rewrite Bool.andb_false_r; reflexivity.
    - (* TCPVote t sub *)
      destruct Hwf_kc as [Ht Hswf].
      destruct sub as [rem | | | | | | | rem]; cbn [cons_vote_sub_acts] in Hpc_eq; unfold tr_bar1 in Hpc_eq;
        try (injection Hpc_eq as Ea _; rewrite Ea in Hra; unfold tr_bar1, csync in Hra; cbn in Hra; discriminate).
      + (* TCVPre *)
        destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hpc_eq; injection Hpc_eq as Ea Erest; subst a rest.
        cbn [forallb] in Hswf; apply andb_prop in Hswf as [Ha0 Hrem'].
        eapply tr_inv_p1_scalar_cons with (pc' := TCPVote t (TCVPre rem')); try eassumption;
          try solve [try rewrite Epc; repeat split; try assumption; try reflexivity; try (intro; discriminate)];
          try solve [intros; try rewrite Epc; reflexivity]; try solve [intros; rewrite Epc in *; assumption]; try solve [intros ? ? ? H; discriminate].
        left; try rewrite Epc; repeat split; try reflexivity; assumption.
      + (* TCVStA *)
        injection Hpc_eq as Ea Erest; subst a rest.
        eapply tr_inv_p1_cons_vote_store with (isB_v := false); try eassumption; reflexivity.
      + (* TCVStB *)
        injection Hpc_eq as Ea Erest; subst a rest.
        eapply tr_inv_p1_cons_vote_store with (isB_v := true); try eassumption; reflexivity.
      + (* TCVRdA *)
        injection Hpc_eq as Ea Erest; subst a rest.
        eapply tr_inv_p1_cons_vote_read with (owner_c := c) (isB_v := false) (sub := TCVRdA) (sub' := TCVRdB0);
          try eassumption; [left; reflexivity | left; reflexivity | reflexivity].
      + (* TCVRdB0 *)
        injection Hpc_eq as Ea Erest; subst a rest.
        eapply tr_inv_p1_cons_vote_read with (owner_c := 0) (isB_v := true) (sub := TCVRdB0) (sub' := TCVRdB1);
          try eassumption; [lia | right; left; reflexivity | right; left; reflexivity | reflexivity].
      + (* TCVRdB1 *)
        injection Hpc_eq as Ea Erest; subst a rest.
        eapply tr_inv_p1_cons_vote_read with (owner_c := 1) (isB_v := true) (sub := TCVRdB1) (sub' := TCVPost (trp_cons_vote_post P k c t));
          try eassumption; [lia | right; right; reflexivity | right; right; reflexivity | reflexivity].
      + (* TCVPost *)
        destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hpc_eq; injection Hpc_eq as Ea Erest; subst a rest.
        cbn [forallb] in Hswf; apply andb_prop in Hswf as [Ha0 Hrem'].
        eapply tr_inv_p1_scalar_cons with (pc' := TCPVote t (TCVPost rem')); try eassumption;
          try solve [try rewrite Epc; repeat split; try assumption; try reflexivity; try (intro; discriminate)];
          try solve [intros; try rewrite Epc; reflexivity]; try solve [intros; rewrite Epc in *; assumption]; try solve [intros ? ? ? H; discriminate].
        left; try rewrite Epc; repeat split; try reflexivity; assumption.
    - (* TCPEpi t msb rem_its *)
      destruct msb as [sb|]; [|contradiction]; destruct Hwf_kc as (Ht & Hswf & Hrem_wf).
      destruct sb as [rem | rem wr post | wr post | wr post | rem post | post | post | post | post | post | rem];
        cbn [epi_sub_acts epi_sub_wf] in *; repeat rewrite <- app_assoc in Hpc_eq; cbn [app] in Hpc_eq;
        try (injection Hpc_eq as Ea _; rewrite Ea in Hra; unfold tr_bar1, csync in Hra; cbn in Hra; discriminate).
      + (* TEISc *)
        destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hpc_eq; injection Hpc_eq as Ea Erest; subst a rest.
        cbn [forallb] in Hswf; apply andb_prop in Hswf as [Ha0 Hrem'].
        eapply tr_inv_p1_scalar_cons with (pc' := TCPEpi t (Some (TEISc rem')) rem_its); try eassumption;
          try solve [try rewrite Epc; repeat split; try assumption; try reflexivity; try (intro; discriminate)];
          try solve [intros; try rewrite Epc; reflexivity]; try solve [intros; rewrite Epc in *; assumption]; try solve [intros ? ? ? H; discriminate].
        left; try rewrite Epc; repeat split; try reflexivity; assumption.
      + (* TEIBulkPre *)
        destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hpc_eq; injection Hpc_eq as Ea Erest; subst a rest.
        destruct Hswf as (Hst & Hfa & Hwr & Hpo); cbn [forallb] in Hfa; apply andb_prop in Hfa as [Ha0 Hrem'].
        eapply tr_inv_p1_scalar_cons with (pc' := TCPEpi t (Some (TEIBulkPre rem' wr post)) rem_its); try eassumption;
          try solve [try rewrite Epc; repeat split; try assumption; try reflexivity; try (intro; discriminate)];
          try solve [intros; try rewrite Epc; reflexivity]; try solve [intros; rewrite Epc in *; assumption]; try solve [intros ? ? ? H; discriminate].
        * left; try rewrite Epc; repeat split; try reflexivity; assumption.
        * cbn [cons_pc_acts epi_sub_acts app]; repeat (rewrite <- app_assoc; cbn [app]); reflexivity.
      + (* TEIBulkWait *)
        injection Hpc_eq as Ea Erest; subst a rest.
        eapply tr_inv_p1_cons_bulk_wait with (pc' := TCPEpi t (Some (TEIBulkBar1 wr post)) rem_its); try eassumption.
        * left; exists t, wr, post, rem_its; repeat split; try reflexivity; assumption.
        * cbn [cons_pc_acts epi_sub_acts app]; repeat (rewrite <- app_assoc; cbn [app]); reflexivity.
      + (* TEIBulkWrSc *)
        destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hpc_eq; injection Hpc_eq as Ea Erest; subst a rest.
        destruct Hswf as (Hst & Hfa & Hpo); cbn [forallb] in Hfa; apply andb_prop in Hfa as [Ha0 Hrem'].
        eapply tr_inv_p1_scalar_cons with (pc' := TCPEpi t (Some (TEIBulkWrSc rem' post)) rem_its); try eassumption;
          try solve [try rewrite Epc; repeat split; try assumption; try reflexivity; try (intro; discriminate)];
          try solve [intros; try rewrite Epc; reflexivity]; try solve [intros; rewrite Epc in *; assumption]; try solve [intros ? ? ? H; discriminate].
        * left; try rewrite Epc; repeat split; try reflexivity; assumption.
        * cbn [cons_pc_acts epi_sub_acts app]; repeat (rewrite <- app_assoc; cbn [app]); reflexivity.
      + (* TEIBulkWr *)
        injection Hpc_eq as Ea Erest; subst a rest.
        eapply tr_inv_p1_cons_bulk_wr; try eassumption; cbn [cons_pc_acts epi_sub_acts app]; repeat (rewrite <- app_assoc; cbn [app]); reflexivity.
      + (* TEIBulkFence *)
        injection Hpc_eq as Ea Erest; subst a rest.
        eapply tr_inv_p1_cons_bulk_fence; try eassumption; cbn [cons_pc_acts epi_sub_acts app]; repeat (rewrite <- app_assoc; cbn [app]); reflexivity.
      + (* TEIBulkIssue *)
        injection Hpc_eq as Ea Erest; subst a rest.
        eapply tr_inv_p1_cons_bulk_issue; try eassumption; cbn [cons_pc_acts epi_sub_acts app]; repeat (rewrite <- app_assoc; cbn [app]); reflexivity.
      + (* TEIBulkCommit *)
        injection Hpc_eq as Ea Erest; subst a rest.
        eapply tr_inv_p1_cons_bulk_commit; try eassumption; cbn [cons_pc_acts epi_sub_acts app]; repeat (rewrite <- app_assoc; cbn [app]); reflexivity.
      + (* TEIBulkPost *)
        destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hpc_eq; injection Hpc_eq as Ea Erest; subst a rest.
        destruct Hswf as [Hst Hfa]; cbn [forallb] in Hfa; apply andb_prop in Hfa as [Ha0 Hrem'].
        eapply tr_inv_p1_scalar_cons with (pc' := TCPEpi t (Some (TEIBulkPost rem')) rem_its); try eassumption;
          try solve [try rewrite Epc; repeat split; try assumption; try reflexivity; try (intro; discriminate)];
          try solve [intros; try rewrite Epc; reflexivity]; try solve [intros; rewrite Epc in *; assumption]; try solve [intros ? ? ? H; discriminate].
        left; try rewrite Epc; repeat split; try reflexivity; assumption.
    - (* TCPTailBulkWait *)
      injection Hpc_eq as Ea Erest; subst a rest.
      eapply tr_inv_p1_cons_bulk_wait with (pc' := TCPPost (trp_cons_post P k c)); try eassumption;
        [right; split; [exact Epc | reflexivity] | reflexivity].
    - (* TCPPost *)
      destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hpc_eq; injection Hpc_eq as Ea Erest; subst a rest.
      cbn [forallb] in Hwf_kc; apply andb_prop in Hwf_kc as [Ha0 Hrem'].
      eapply tr_inv_p1_scalar_cons with (pc' := TCPPost rem'); try eassumption;
        try solve [try rewrite Epc; repeat split; try assumption; try reflexivity; try (intro; discriminate)];
        try solve [intros; try rewrite Epc; reflexivity]; try solve [intros; rewrite Epc in *; assumption]; try solve [intros ? ? ? H; discriminate].
      left; try rewrite Epc; repeat split; try reflexivity; assumption.
    - (* TCPCSyncEnd *)
      injection Hpc_eq as Ea _; rewrite Ea in Hra; unfold csync in Hra; cbn in Hra; discriminate.
  Qed.

  (* =================================================================== *)
  (* Section 10d: Phase 1 Barriers ([bar1], [cons_bar]) & Closing [csync]*)
  (* =================================================================== *)

  Lemma prod_p1_head_not_bar : forall k pc b ps th rest,
    tpp_in_init pc = false ->
    ppc_wf k pc ->
    prod_pc_head pc ->
    prod_pc_acts k pc = ActBarSync b ps th :: rest ->
    False.
  Proof.
    intros k pc b ps th rest Hni Hwf0 Hhd Hacts.
    destruct pc as [rem | idx ie | | | | rem | g sub | d sub | rem | | ];
      cbn [tpp_in_init ppc_wf prod_pc_head prod_pc_acts] in *; unfold csync in Hacts;
      try discriminate; try contradiction.
    - destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
        cbn [forallb] in Hwf0; apply andb_prop in Hwf0 as [Ha0 _]; subst a0; unfold is_sc_r in Ha0; discriminate.
    - destruct Hwf0 as [_ Hswf]; destruct sub as [rem | | rem | | | | | rem]; cbv iota in Hswf, Hhd, Hacts;
        unfold tr_prod_tma_acts in Hacts;
        try solve [case (tr_clustered tp) in Hacts; cbn [app] in Hacts; discriminate];
        try solve [destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
                   cbn [forallb] in Hswf; apply andb_prop in Hswf as [Ha0 _]; subst a0; unfold is_sc_r in Ha0; discriminate];
        discriminate.
    - destruct Hwf0 as [_ Hswf]; destruct sub as [rem | | rem]; cbv iota in Hswf, Hhd, Hacts;
        try solve [destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
                   cbn [forallb] in Hswf; apply andb_prop in Hswf as [Ha0 _]; subst a0; unfold is_sc_r in Ha0; discriminate];
        discriminate.
    - destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
        cbn [forallb] in Hwf0; apply andb_prop in Hwf0 as [Ha0 _]; subst a0; unfold is_sc_r in Ha0; discriminate.
  Qed.

  Lemma prod_p1_head_csync : forall k pc ps th rest,
    tpp_in_init pc = false ->
    ppc_wf k pc ->
    prod_pc_head pc ->
    prod_pc_acts k pc = ActClusterSync ps th :: rest ->
    pc = TPPCSyncEnd /\ ActClusterSync ps th = csync L /\ tr_clustered tp = true.
  Proof.
    intros k pc ps th rest Hni Hwf0 Hhd Hacts.
    destruct pc as [rem | idx ie | | | | rem | g sub | d sub | rem | | ];
      cbn [tpp_in_init ppc_wf prod_pc_head prod_pc_acts] in *;
      try discriminate; try contradiction.
    - destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
        cbn [forallb] in Hwf0; apply andb_prop in Hwf0 as [Ha0 _]; subst a0; unfold is_sc_r in Ha0; discriminate.
    - destruct Hwf0 as [_ Hswf]; destruct sub as [rem | | rem | | | | | rem]; cbv iota in Hswf, Hhd, Hacts;
        unfold tr_prod_tma_acts in Hacts;
        try solve [case (tr_clustered tp) in Hacts; cbn [app] in Hacts; discriminate];
        try solve [destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
                   cbn [forallb] in Hswf; apply andb_prop in Hswf as [Ha0 _]; subst a0; unfold is_sc_r in Ha0; discriminate];
        discriminate.
    - destruct Hwf0 as [_ Hswf]; destruct sub as [rem | | rem]; cbv iota in Hswf, Hhd, Hacts;
        try solve [destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
                   cbn [forallb] in Hswf; apply andb_prop in Hswf as [Ha0 _]; subst a0; unfold is_sc_r in Ha0; discriminate];
        discriminate.
    - destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
        cbn [forallb] in Hwf0; apply andb_prop in Hwf0 as [Ha0 _]; subst a0; unfold is_sc_r in Ha0; discriminate.
    - injection Hacts as <- <- _; split_and; [reflexivity | reflexivity | exact Hwf0].
  Qed.

  Lemma cons_p1_head_csync : forall k c pc ps th rest,
    tcp_in_init pc = false ->
    cpc_wf k c pc ->
    cons_pc_head pc ->
    cons_pc_acts k c pc = ActClusterSync ps th :: rest ->
    pc = TCPCSyncEnd /\ ActClusterSync ps th = csync L /\ tr_clustered tp = true.
  Proof.
    intros k c pc ps th rest Hni Hwf0 Hhd Hacts.
    destruct pc as [rem | | | rem | t rem | t ck sub | t | t sub | t msb rem_its | | rem | | ];
      cbn [tcp_in_init cpc_wf cons_pc_head cons_pc_acts] in *;
      try discriminate; try contradiction.
    - destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
        cbn [forallb] in Hwf0; apply andb_prop in Hwf0 as [Ha0 _]; subst a0; unfold is_sc_r in Ha0; discriminate.
    - destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
        destruct Hwf0 as [_ Hwf0]; cbn [forallb] in Hwf0; apply andb_prop in Hwf0 as [Ha0 _]; subst a0; unfold is_sc_r in Ha0; discriminate.
    - destruct Hwf0 as (_ & _ & Hswf).
      destruct sub as [rem | | | rem | | rem | | rem | | rem | | | | | rem | | rem | | rem | | rem];
        cbn [cons_chunk_sub_acts] in *; unfold tr_bar1 in Hacts;
        try (destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
             (match type of Hswf with _ /\ _ => destruct Hswf as [_ Hswf] | _ => idtac end);
             cbn [forallb] in Hswf; apply andb_prop in Hswf as [Ha0 _]; subst a0;
             unfold is_sc_r, is_scx_r, tr_is_round_rd, tr_is_iss in Ha0; cbn in Ha0; discriminate);
        discriminate.
    - destruct Hwf0 as [_ Hswf]; destruct sub as [rem | | | | | | | rem]; cbn [cons_vote_sub_acts] in *; unfold tr_bar1 in Hacts;
        try (destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
             cbn [forallb] in Hswf; apply andb_prop in Hswf as [Ha0 _]; subst a0; unfold is_sc_r in Ha0; discriminate);
        discriminate.
    - destruct msb as [sb|]; [|contradiction]; destruct Hwf0 as (_ & Hswf & _).
      destruct sb as [rem | rem wr post | wr post | wr post | rem post | post | post | post | post | post | rem];
        cbn [epi_sub_acts epi_sub_wf] in *; repeat rewrite <- app_assoc in Hacts; cbn [app] in Hacts;
        try (destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
             (match type of Hswf with _ /\ _ /\ _ => destruct Hswf as (_ & Hswf & _) | _ /\ _ => destruct Hswf as [_ Hswf] | _ => idtac end);
             cbn [forallb] in Hswf; apply andb_prop in Hswf as [Ha0 _]; subst a0; unfold is_sc_r in Ha0; discriminate);
        discriminate.
    - destruct rem as [|a0 rem']; [contradiction|]; cbn [app] in Hacts; injection Hacts as Ea _;
        cbn [forallb] in Hwf0; apply andb_prop in Hwf0 as [Ha0 _]; subst a0; unfold is_sc_r in Ha0; discriminate.
    - injection Hacts as <- <- _; split_and; [reflexivity | reflexivity | exact Hwf0].
  Qed.

  (** Phase 1 Named-Barrier Step: handles BOTH [tr_bar1 k] and [tr_cons_bar k c]. *)
  Lemma tr_inv_p1_bar_step : forall st p ppc cpc b ps th,
    tr_inv_body st p ppc cpc 1 ->
    (forall k, k < NC -> prod_pc_head (ppc k)) ->
    (forall k c, k < NC -> c < 2 -> cons_pc_head (cpc k c)) ->
    ps <> [] ->
    (forall r, In r ps -> exists rest, p r = ActBarSync b ps th :: rest) ->
    epoch_step_outcome st (ActBarSync b ps th) <> StepErr /\
    (forall st', epoch_step st (ActBarSync b ps th) = Some st' ->
      tr_inv st' (pass_barrier p ps)).
  Proof.
    intros st p ppc cpc b ps th Hinv Hphd Hchd Hps_ne Hps_hd.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    destruct ps as [|r0 ps_tl]; [contradiction|].
    destruct (Hps_hd r0 (or_introl eq_refl)) as (rest0 & Hr0_eq).
    assert (Hr0_lt : r0 < NC * tr_n_roles_cta).
    { destruct (Nat.lt_ge_cases r0 (NC * tr_n_roles_cta)); [assumption|].
      rewrite (ti_progs_oob _ _ _ _ _ Hinv r0 H) in Hr0_eq; discriminate. }
    destruct (tr_role_decomp r0 Hr0_lt) as [(k & Hk & ->) | (k & c & Hk & Hc & ->)].
    - exfalso; rewrite (ti_progs_prod _ _ _ _ _ Hinv k Hk) in Hr0_eq.
      exact (prod_p1_head_not_bar k (ppc k) b (tr_prod k :: ps_tl) th rest0 (proj1 (Q1 k Hk)) (ti_ppc_wf _ _ _ _ _ Hinv k Hk) (Hphd k Hk) Hr0_eq).
    - rewrite (ti_progs_cons _ _ _ _ _ Hinv k c Hk Hc) in Hr0_eq.
      destruct (cons_head_is_cons_bar k c (cpc k c) b (tr_role k c :: ps_tl) th rest0 Hk Hc (proj1 (Q2 k c Hk Hc)) (ti_cpc_wf _ _ _ _ _ Hinv k c Hk Hc) (Hchd k c Hk Hc) Hr0_eq)
        as [(-> & Eps & ->) | (-> & Eps & -> & (t & rest_e & Ht & Hbar_c))].
      + (* Case A: [tr_bar1 k] across consumers [(k, 0)] and [(k, 1)] *)
        rewrite Eps in Hps_hd |- *.
        destruct (Hps_hd (tr_role k 0) ltac:(unfold tr_cons_roles; cbn; auto)) as (rest_0 & E0).
        destruct (Hps_hd (tr_role k 1) ltac:(unfold tr_cons_roles; cbn; auto)) as (rest_1 & E1).
        rewrite (ti_progs_cons _ _ _ _ _ Hinv k 0 Hk ltac:(lia)) in E0.
        rewrite (ti_progs_cons _ _ _ _ _ Hinv k 1 Hk ltac:(lia)) in E1.
        assert (Hmatch :
          exists pc' : nat -> tr_cons_pc,
            (forall c0, c0 < 2 ->
              cons_pc_acts k c0 (pc' c0) = tl (cons_pc_acts k c0 (cpc k c0)) /\
              cpc_wf k c0 (pc' c0) /\
              tcp_in_init (pc' c0) = false /\
              (tr_clustered tp = true -> pc' c0 <> TCPDone) /\
              bar1_epoch (pc' c0) = S (bar1_epoch (cpc k c0)) /\
              (forall r0, c_entered (pc' c0) r0 = c_entered (cpc k c0) r0 /\
                          c_fenced (pc' c0) r0 = c_fenced (cpc k c0) r0 /\
                          c_arrL (pc' c0) r0 = c_arrL (cpc k c0) r0 /\
                          c_arrR (pc' c0) r0 = c_arrR (cpc k c0) r0 /\
                          cons_reading_raw (pc' c0) r0 = cons_reading_raw (cpc k c0) r0) /\
              cons_wgmma_queued (pc' c0) = cons_wgmma_queued (cpc k c0) /\
              cons_wgmma_pending (pc' c0) = cons_wgmma_pending (cpc k c0) /\
              (forall isB s0, op_just_written (pc' c0) isB s0 = false) /\
              (forall isB s0, op_just_written (cpc k c0) isB s0 = true -> op_fenced_since_write (cpc k c0) s0 = true) /\
              (forall isB, c_g_written (pc' c0) isB = c_g_written (cpc k c0) isB) /\
              (forall p0 isB, vote_gen (pc' c0) p0 isB = vote_gen (cpc k c0) p0 isB) /\
              cons_bulk_stage (pc' c0) = cons_bulk_stage (cpc k c0) /\
              (forall t0 ck0 sub0, pc' c0 = TCPChunk t0 ck0 sub0 ->
                match sub0 with
                | TCCPre _ | TCCWait1 | TCCBar1Pre | TCCAfterW1 _ | TCCMbarWait => True
                | _ => exists sub_old, cpc k c0 = TCPChunk t0 ck0 sub_old /\
                         match sub_old with TCCPre _ | TCCWait1 | TCCBar1Pre | TCCAfterW1 _ | TCCMbarWait => False | _ => True end
                end) /\
              (forall t0 ck0 rem0, pc' c0 = TCPChunk t0 ck0 (TCCWgIss rem0) -> False))).
        { destruct (bar1_epoch_sync_match k (cpc k 0) (cpc k 1) rest_0 rest_1 Hk
                      (ti_cpc_wf _ _ _ _ _ Hinv k 0 Hk ltac:(lia)) (ti_cpc_wf _ _ _ _ _ Hinv k 1 Hk ltac:(lia))
                      (Hchd k 0 Hk ltac:(lia)) (Hchd k 1 Hk ltac:(lia)) (Q3 k Hk) E0 E1)
            as [(t & ck & Ht & Hck & Hsp & Ec0 & Ec1) | [(t & ck & Ht & Hck & Ec0 & Ec1) | (t & Ht & Ec0 & Ec1)]].
          - exists (fun c0 => TCPChunk t ck (TCCAfterW1 (trp_cons_chunk_after_w1 P k c0 t ck))).
            intros c0 Hc0; assert (Ecc : cpc k c0 = TCPChunk t ck TCCBar1Pre) by (destruct c0 as [|[|?]]; [exact Ec0 | exact Ec1 | lia]).
            rewrite Ecc; split_and; try reflexivity; try (intro; discriminate); try solve [intros; repeat split];
              try solve [intros ? ? ? H; injection H as <- <- <-; exact I]; try solve [intros ? ? ? H; discriminate].
            + cbn [cpc_wf]; split_and; [exact Ht | exact Hck | exact (trp_Hcons_chunk_after_w1 tp P Hpok k c0 t ck Hk Hc0 Ht Hck)].
            + cbn [bar1_epoch]; rewrite Hsp; lia.
            + intros isB s0; cbn [op_just_written]; rewrite Bool.andb_false_r; reflexivity.
            + intros isB s0 Hjw; cbn [op_just_written] in Hjw; rewrite Bool.andb_false_r in Hjw; discriminate.
          - exists (fun c0 => TCPChunk t ck (TCCPreWg (trp_cons_chunk_pre_wg P k c0 t ck))).
            intros c0 Hc0; assert (Ecc : cpc k c0 = TCPChunk t ck TCCBar1Post) by (destruct c0 as [|[|?]]; [exact Ec0 | exact Ec1 | lia]).
            rewrite Ecc; split_and; try reflexivity; try (intro; discriminate); try solve [intros; repeat split];
              try solve [intros ? ? ? H; discriminate].
            + cbn [cpc_wf]; split_and; [exact Ht | exact Hck | exact (trp_Hcons_chunk_pre_wg tp P Hpok k c0 t ck Hk Hc0 Ht Hck)].
            + cbn [bar1_epoch]; case (tr_split tp); lia.
            + intros isB s0; cbn [op_just_written]; rewrite Bool.andb_false_r; reflexivity.
            + intros isB s0 Hjw; cbn [op_just_written op_fenced_since_write] in Hjw |- *; rewrite Bool.andb_true_r in Hjw; exact Hjw.
            + intros t0 ck0 sub0 H; injection H as <- <- <-; exists TCCBar1Post; split; [reflexivity | exact I].
          - exists (fun c0 => TCPVote t TCVRdA).
            intros c0 Hc0; assert (Ecc : cpc k c0 = TCPVote t TCVBar1) by (destruct c0 as [|[|?]]; [exact Ec0 | exact Ec1 | lia]).
            rewrite Ecc; split_and; try reflexivity; try (intro; discriminate); try solve [intros; repeat split];
              try solve [intros ? ? ? H; discriminate].
            + cbn [cpc_wf]; split; [exact Ht | exact I].
            + cbn [bar1_epoch]; unfold B_per_tile; case (tr_split tp); lia. }
        destruct Hmatch as [pc' Hpc'].
        assert (Hwf_b : act_wf st (tr_bar1 k) = true)
          by (apply tr_bar1_wf; [exact (ti_n_roles _ _ _ _ _ Hinv) | exact (ti_n_slots _ _ _ _ _ Hinv) | exact (ti_threads _ _ _ _ _ Hinv) | exact Hk]).
        assert (Hbok : bar_ok st (tr_bar1_id k) (tr_cons_roles k) 256 = true).
        { destruct (Q13 (tr_bar1_id k)) as [Hn | [(k' & Hk' & Eb & _) | [(k' & Hk' & Eb & Hs') | (k' & c' & Hk' & Hc' & Eb & _)]]].
          - apply bar_ok_fresh; exact Hn.
          - unfold tr_bar1_id, tr_bar0_id in Eb; destruct (tr_bar_inj k 1 k' 0 ltac:(unfold tr_n_bars_cta; lia) ltac:(unfold tr_n_bars_cta; lia) Eb); lia.
          - unfold tr_bar1_id in Eb; destruct (tr_bar_inj k 1 k' 1 ltac:(unfold tr_n_bars_cta; lia) ltac:(unfold tr_n_bars_cta; lia) Eb) as [-> _]; apply bar_ok_bound_same; exact Hs'.
          - unfold tr_bar1_id, tr_cons_bar in Eb; destruct (tr_bar_inj k 1 k' (2 + c') ltac:(unfold tr_n_bars_cta; lia) ltac:(unfold tr_n_bars_cta; lia) Eb); lia. }
        set (stB := bar_bind st (tr_bar1_id k) (tr_cons_roles k) 256).
        set (st1 := bar_sync_apply stB (tr_cons_roles k)).
        assert (Hstep : epoch_step st (ActBarSync (tr_bar1_id k) (tr_cons_roles k) 256) = Some st1).
        { change (ActBarSync (tr_bar1_id k) (tr_cons_roles k) 256) with (tr_bar1 k).
          rewrite epoch_step_unfold_wf by exact Hwf_b; unfold tr_bar1, tr_cons_roles; cbn [epoch_step_core]; fold (tr_cons_roles k); rewrite Hbok; reflexivity. }
        split; [apply (epoch_step_outcome_of_some _ _ st1 Hstep)|].
        intros st' Hst'; rewrite Hstep in Hst'; injection Hst' as <-.
        assert (HstB_meta : es_n_roles stB = es_n_roles st /\ es_n_slots stB = es_n_slots st /\
                            es_role_threads stB = es_role_threads st /\ es_roles stB = es_roles st /\
                            es_slots stB = es_slots st /\ es_mbars stB = es_mbars st /\
                            es_syncs stB = es_syncs st /\ es_unfenced stB = es_unfenced st)
          by (unfold stB, bar_bind; destruct (es_bars st (tr_bar1_id k)); cbn; repeat split).
        destruct HstB_meta as (Bn & Bs & Bth & Bro & Bsl & Bmb & Bsyn & Bunf).
        assert (Hmeta1 : es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
                         es_role_threads st1 = es_role_threads st /\ es_slots st1 = es_slots st /\
                         es_mbars st1 = es_mbars st /\ es_bars st1 = es_bars stB /\
                         es_syncs st1 = tr_cons_roles k :: es_syncs st /\ es_unfenced st1 = es_unfenced st).
        { destruct (bar_sync_keeps_queues stB (tr_cons_roles k) 0) as (_ & _ & _ & A4 & A5 & _ & A7 & A8 & A9 & A10 & A11).
          destruct (bar_sync_keeps_bulk_syncs stB (tr_cons_roles k) 0) as (_ & _ & B3).
          fold st1 in A4, A5, A7, A8, A9, A10, A11, B3; rewrite Bn, Bs, Bth, Bsl, Bmb, Bsyn, Bunf in *; repeat split; assumption. }
        destruct Hmeta1 as (Mn & Ms & Mth & Msl & Mmb & Mba & Msyn & Munf).
        assert (Hro_keep : forall q,
          rs_wgmma_queue (es_roles st1 q) = rs_wgmma_queue (es_roles st q) /\
          rs_wgmma_pending_smem (es_roles st1 q) = rs_wgmma_pending_smem (es_roles st q) /\
          rs_wgmma_pending_regs (es_roles st1 q) = rs_wgmma_pending_regs (es_roles st q) /\
          rs_wgmma_touched_regs (es_roles st1 q) = rs_wgmma_touched_regs (es_roles st q) /\
          rs_bulk_queue (es_roles st1 q) = rs_bulk_queue (es_roles st q) /\
          rs_bulk_pending (es_roles st1 q) = rs_bulk_pending (es_roles st q) /\
          wgq_of (es_roles st1 q) = wgq_of (es_roles st q)).
        { intro q; destruct (bar_sync_keeps_queues stB (tr_cons_roles k) q) as (A1 & A2 & A3 & _).
          destruct (bar_sync_keeps_bulk_syncs stB (tr_cons_roles k) q) as (B1 & B2 & _).
          pose proof (bar_sync_keeps_touched stB (tr_cons_roles k) q) as Ht1.
          fold st1 in A1, A2, A3, B1, B2, Ht1; rewrite Bro in A1, A2, A3, B1, B2, Ht1;
            repeat split; try assumption; unfold wgq_of; rewrite A1, A2; reflexivity. }
        assert (Hvc_ge : forall q x, rs_vc (es_roles st q) x <= rs_vc (es_roles st1 q) x).
        { intros q x; destruct (in_dec Nat.eq_dec q (tr_cons_roles k)) as [Hin | Hni].
          - pose proof (bar_sync_vc_mono stB (tr_cons_roles k) q x Hin) as Hm; fold st1 in Hm; rewrite Bro in Hm; exact Hm.
          - pose proof (bar_sync_vc_outside stB (tr_cons_roles k) q Hni) as Ho; fold st1 in Ho; rewrite Bro in Ho; rewrite Ho; lia. }
        assert (Hvc_bar1 : forall c1 c2, c1 < 2 -> c2 < 2 ->
          rs_vc (es_roles st (tr_role k c1)) (tr_role k c1) <= rs_vc (es_roles st1 (tr_role k c2)) (tr_role k c1)).
        { intros c1 c2 Hc1 Hc2; assert (Hin1 : In (tr_role k c1) (tr_cons_roles k)) by (unfold tr_cons_roles; destruct c1 as [|[|?]]; cbn; auto; lia);
            assert (Hin2 : In (tr_role k c2) (tr_cons_roles k)) by (unfold tr_cons_roles; destruct c2 as [|[|?]]; cbn; auto; lia);
            pose proof (bar_sync_vc_ge stB (tr_cons_roles k) (tr_role k c2) (tr_role k c1) Hin2 Hin1) as Hg; fold st1 in Hg; rewrite Bro in Hg; exact Hg. }
        assert (Hbars1 : forall b0, es_bars st1 b0 = None \/
          (exists k0, k0 < NC /\ b0 = tr_bar0_id k0 /\ es_bars st1 b0 = Some (tr_cta_roles k0, tr_cta_threads)) \/
          (exists k0, k0 < NC /\ b0 = tr_bar1_id k0 /\ es_bars st1 b0 = Some (tr_cons_roles k0, 256)) \/
          (exists k0 c0, k0 < NC /\ c0 < 2 /\ b0 = tr_cons_bar k0 c0 /\ es_bars st1 b0 = Some ([tr_role k0 c0], 128))).
        { intro b0; rewrite Mba; unfold stB, bar_bind; destruct (es_bars st (tr_bar1_id k)) eqn:Eold; [exact (Q13 b0)|].
          cbn [es_bars upd_bar]; destruct (Nat.eqb_spec b0 (tr_bar1_id k)) as [-> | Hne];
            [right; right; left; exists k; repeat split; assumption | exact (Q13 b0)]. }
        clearbody st1.
        set (cpc' := fun k0 c0 => if k0 =? k then pc' c0 else cpc k0 c0).
        exists ppc, cpc', 1; constructor;
          try (rewrite Mn; exact (ti_n_roles _ _ _ _ _ Hinv)); try (rewrite Ms; exact (ti_n_slots _ _ _ _ _ Hinv));
          try (rewrite Mth; exact (ti_threads _ _ _ _ _ Hinv)); try exact (ti_ppc_wf _ _ _ _ _ Hinv);
          try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
        * intros k0 Hk0; unfold pass_barrier.
          assert (Hni : nat_in_list (tr_prod k0) (tr_cons_roles k) = false)
            by (destruct (nat_in_list _ _) eqn:E; [apply nat_in_list_true_iff in E; unfold tr_cons_roles, tr_prod, tr_role, tr_n_roles_cta in E; cbn in E; lia | reflexivity]).
          rewrite Hni; exact (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
        * intros k0 c0 Hk0 Hc0; unfold pass_barrier, cpc'; destruct (Nat.eqb_spec k0 k) as [-> | Hne].
          -- rewrite (proj2 (nat_in_list_true_iff (tr_role k c0) (tr_cons_roles k)) ltac:(unfold tr_cons_roles; destruct c0 as [|[|?]]; cbn; auto; lia)).
             rewrite (ti_progs_cons _ _ _ _ _ Hinv k c0 Hk Hc0); symmetry; exact (proj1 (Hpc' c0 Hc0)).
          -- assert (Hni : nat_in_list (tr_role k0 c0) (tr_cons_roles k) = false)
               by (destruct (nat_in_list _ _) eqn:E; [apply nat_in_list_true_iff in E; unfold tr_cons_roles, tr_role, tr_n_roles_cta in E; cbn in E; lia | reflexivity]).
             rewrite Hni; exact (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0).
        * intros r1 Hr1; unfold pass_barrier; rewrite (ti_progs_oob _ _ _ _ _ Hinv r1 Hr1); destruct (nat_in_list _ _); reflexivity.
        * intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; [exact (proj1 (proj2 (Hpc' c0 Hc0))) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
        * intros _; rewrite Msl, Mmb, Msyn, Munf; split_and; try exact Q1; try exact Q4; try exact Hbars1.
          -- intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|];
               [destruct (Hpc' c0 Hc0) as (_ & _ & H1 & H2 & _); split; assumption | exact (Q2 k0 c0 Hk0 Hc0)].
          -- intros k0 Hk0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; [|exact (Q3 k0 Hk0)].
             destruct (Hpc' 0 ltac:(lia)) as (_ & _ & _ & _ & Hb0 & _); destruct (Hpc' 1 ltac:(lia)) as (_ & _ & _ & _ & Hb1 & _);
               rewrite Hb0, Hb1, (Q3 k Hk); reflexivity.
          -- intros k0 r0 Hk0 Hr0; destruct (Q5 k0 r0 Hk0 Hr0) as (mbe & Embe & U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & U9 & U10 & U11 & U12 & U13 & U14 & U15).
             assert (Hsame : forall k1 c1, c1 < 2 -> c_arrL (cpc' k1 c1) r0 = c_arrL (cpc k1 c1) r0 /\ c_arrR (cpc' k1 c1) r0 = c_arrR (cpc k1 c1) r0 /\ c_fenced (cpc' k1 c1) r0 = c_fenced (cpc k1 c1) r0)
               by (intros k1 c1 Hc1; unfold cpc'; destruct (Nat.eqb_spec k1 k) as [->|]; [destruct (Hpc' c1 Hc1) as (_ & _ & _ & _ & _ & Hr & _); destruct (Hr r0) as (_ & A & B & C0 & _); repeat split; assumption | repeat split]).
             exists mbe; split; [exact Embe | cbv zeta; split_and; try assumption].
             ++ intros q0 Hq0; eapply mbar_visible_to_mono; [exact (Hvc_ge q0) | exact (U6 q0 Hq0)].
             ++ intros c0 Hc0; rewrite (proj1 (Hsame k0 c0 Hc0)), (proj1 (proj2 (Hsame (1 - k0) c0 Hc0))); exact (U7 c0 Hc0).
             ++ rewrite (proj1 (Hsame k0 0 ltac:(lia))), (proj1 (Hsame k0 1 ltac:(lia))), (proj1 (proj2 (Hsame (1 - k0) 0 ltac:(lia)))), (proj1 (proj2 (Hsame (1 - k0) 1 ltac:(lia)))); exact U8.
             ++ intros c0 Hc0 Harr; rewrite (proj1 (Hsame k0 c0 Hc0)) in Harr; exact (U13 c0 Hc0 Harr).
             ++ intros Hcl c0 Hc0 Harr; rewrite (proj1 (proj2 (Hsame (1 - k0) c0 Hc0))) in Harr; exact (U14 Hcl c0 Hc0 Harr).
             ++ intros p' cvc0 Hp' Hcvc0; destruct (U15 p' cvc0 Hp' Hcvc0) as (A1 & A2 & A3); split_and.
                ** intros Hst0 Hsp q0; eapply Nat.le_trans; [exact (A1 Hst0 Hsp q0) | apply Hvc_ge].
                ** intros c0 Hc0 Hfen; rewrite (proj2 (proj2 (Hsame k0 c0 Hc0))) in Hfen; exact (A2 c0 Hc0 Hfen).
                ** intros Hcl c0 Hc0 Hfen; rewrite (proj2 (proj2 (Hsame (1 - k0) c0 Hc0))) in Hfen; exact (A3 Hcl c0 Hc0 Hfen).
          -- intros k0 r0 Hk0 Hr0; destruct (Q6 k0 r0 Hk0 Hr0) as (mbf & Embf & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18).
             exists mbf; split; [exact Embf | cbv zeta; split_and; try assumption].
             ++ intros q0 Hq0; eapply mbar_visible_to_mono; [exact (Hvc_ge q0) | exact (F3 q0 Hq0)].
             ++ intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; [destruct (Hpc' c0 Hc0) as (_ & _ & _ & _ & _ & Hr & _); rewrite (proj1 (Hr r0)) |]; exact (F17 c0 Hc0).
          -- intros q0 s0 Hin; destruct (Q7 q0 s0 Hin) as (k0 & c0 & r0 & x0 & Hk0 & Hc0 & Hr0 & Eq0 & Es0 & Hx0 & Hrr).
             exists k0, c0, r0, x0; split_and; try assumption.
             unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; [destruct (Hpc' c0 Hc0) as (_ & _ & _ & _ & _ & Hr & _); rewrite (proj2 (proj2 (proj2 (proj2 (Hr r0))))) |]; exact Hrr.
          -- intros k0 r0 x0 Hk0 Hr0 Hx0; cbv zeta; destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [Hsf Hq8]; split.
             ++ unfold slot_store_fenced, role_env; rewrite Msl, Mn; exact Hsf.
             ++ intros mbf Embf; cbv zeta; destruct (Hq8 mbf Embf) as [A1 A2]; split.
                ** intros Hlc; destruct (A1 Hlc) as (B1 & B2 & B3); split_and; [exact B1 | exact B2 | intros e0 He0; eapply Nat.le_trans; [exact (B3 e0 He0) | apply Hvc_ge]].
                ** intros Hlc; destruct (A2 Hlc) as [A2a A2b]; split; [exact A2a|].
                   intros p' Ep'; destruct (A2b p' Ep') as (B1 & B2 & (e0 & B3a & B3b & B3c) & B4); split_and; [exact B1 | exact B2 | |].
                   --- exists e0; split_and; [exact B3a | eapply Nat.le_trans; [exact B3b | apply Hvc_ge] | exact B3c].
                   --- intros rr re Hin; destruct (B4 rr re Hin) as (c' & Hc' & Err & Hle); exists c'; split_and; [exact Hc' | exact Err | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]].
          -- (* Operand slots *)
             intros k0 c0 s1 isB Hk0 Hc0 Hs1 ls s0 sl; unfold sl, s0; clear sl s0.
             destruct (Q9 k0 c0 s1 isB Hk0 Hc0 Hs1) as (A1 & A2 & A3 & A4 & A5 & A6); fold ls in A1, A2, A3, A4, A5, A6.
             split_and.
             ++ eapply owner_eq_wgmma_ext; [|exact A1]; intros q0 _; rewrite (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (Hro_keep q0))))))); reflexivity.
             ++ intros wr we Hw; destruct (A2 wr we Hw) as [-> Hle]; split; [reflexivity | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]].
             ++ intros Hlt; apply A3; unfold cpc' in Hlt; destruct (Nat.eqb_spec k0 k) as [->|]; [destruct (Hpc' c0 Hc0) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hgw & _); rewrite Hgw in Hlt |]; exact Hlt.
             ++ intros Hj; unfold cpc' in Hj |- *; destruct (Nat.eqb_spec k0 k) as [->|].
                ** destruct (Hpc' c0 Hc0) as (_ & _ & _ & _ & _ & _ & _ & _ & Hnjw & _); rewrite Hnjw in Hj; discriminate.
                ** destruct (A4 Hj) as [(we & Ew & Hle) Hp]; split; [exists we; split; [exact Ew | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]] | exact Hp].
             ++ intros Hj; unfold cpc' in Hj; destruct (Nat.eqb_spec k0 k) as [->|].
                ** destruct (op_just_written (cpc k c0) isB s1) eqn:Eold.
                   --- destruct (Hpc' c0 Hc0) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hfen & _).
                       destruct (A4 eq_refl) as [(we0 & Ew0 & Hle0) Hpx]; rewrite (Hfen isB s1 Eold) in Hpx.
                       split; [rewrite Hpx; discriminate | intros we Ew; rewrite Ew0 in Ew; injection Ew as <-; split; [exact Hpx | intros c' Hc'; eapply Nat.le_trans; [exact Hle0 | exact (Hvc_bar1 c0 c' Hc0 Hc')]]].
                   --- destruct (A5 eq_refl) as [Hng Hw]; split; [exact Hng | intros we Ew; destruct (Hw we Ew) as [Hp2 Hle]; split; [exact Hp2 | intros c' Hc'; eapply Nat.le_trans; [exact (Hle c' Hc') | apply Hvc_ge]]].
                ** destruct (A5 Hj) as [Hng Hw]; split; [exact Hng | intros we Ew; destruct (Hw we Ew) as [Hp2 Hle]; split; [exact Hp2 | intros c' Hc'; eapply Nat.le_trans; [exact (Hle c' Hc') | apply Hvc_ge]]].
             ++ intros rr re Hin; destruct (A6 rr re Hin) as (c' & Hc' & Err & Hle & Hdisj); exists c'; split_and; [exact Hc' | exact Err | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]|].
                unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|].
                ** destruct (Hpc' c' Hc') as (_ & _ & _ & _ & _ & _ & Hwgq & _); rewrite Hwgq.
                   destruct Hdisj as [H1 | [H2 | H3]];
                     [left; exact H1
                     |right; right; intros c2 Hc2; subst rr; eapply Nat.le_trans; [exact Hle | exact (Hvc_bar1 c' c2 Hc' Hc2)]
                     |right; right; intros c2 Hc2; eapply Nat.le_trans; [exact (H3 c2 Hc2) | apply Hvc_ge]].
                ** destruct Hdisj as [H1 | [H2 | H3]];
                     [left; exact H1 | right; left; exact H2 | right; right; intros c2 Hc2; eapply Nat.le_trans; [exact (H3 c2 Hc2) | apply Hvc_ge]].
          -- (* Vote slots *)
             intros k0 c0 p_par isB Hk0 Hc0 Hpp ls sl; unfold sl; clear sl.
             pose proof (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp) as Q10'; cbv zeta in Q10'; fold ls in Q10'.
             assert (Hvg : vote_gen (cpc' k0 c0) p_par isB = vote_gen (cpc k0 c0) p_par isB)
               by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; [destruct (Hpc' c0 Hc0) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hvg0 & _); apply Hvg0 | reflexivity]).
             rewrite Hvg; destruct (vote_gen (cpc k0 c0) p_par isB) as [|t']; [exact Q10'|].
             destruct Q10' as (stmp & rds & Esl & Hstmp & Hpre & Hrds); exists stmp, rds; split_and; [exact Esl | cbn [length]; lia | |].
             ++ intros Hpb c' Hc'; unfold cpc' in Hpb; destruct (Nat.eqb_spec k0 k) as [->|].
                ** apply synced_since_cons_here; [exact Hstmp | unfold tr_cons_roles; destruct c0 as [|[|?]]; cbn; auto; lia | unfold tr_cons_roles; destruct c' as [|[|?]]; cbn; auto; lia].
                ** apply synced_since_cons_mono; [exact Hstmp | exact (Hpre Hpb c' Hc')].
             ++ intros rr rsmp Hin; destruct (Hrds rr rsmp Hin) as (Hle & (c' & Hc' & Err) & Hsyn); split_and; [cbn [length]; lia | exists c'; split; assumption|].
                intros Hlt; unfold cpc' in Hlt; destruct (Nat.eqb_spec k0 k) as [->|].
                ** subst rr; apply synced_since_cons_here; [exact Hle | unfold tr_cons_roles; destruct c' as [|[|?]]; cbn; auto; lia | unfold tr_cons_roles; destruct c0 as [|[|?]]; cbn; auto; lia].
                ** apply synced_since_cons_mono; [exact Hle | exact (Hsyn Hlt)].
          -- intros k0 Hk0; cbv zeta; destruct (Hro_keep (tr_prod k0)) as (R1 & R2 & R3 & _ & R5 & R6 & _); rewrite R1, R2, R3, R5, R6; exact (Q11 k0 Hk0).
          -- intros k0 c0 Hk0 Hc0; cbv zeta; destruct (Q12 k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
             destruct (Hro_keep (tr_role k0 c0)) as (R1 & R2 & R3 & R4 & R5 & R6 & _); rewrite R1, R2, R3, R4, R5, R6.
             unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|].
             ++ destruct (Hpc' c0 Hc0) as (_ & _ & _ & _ & _ & Hraw & Hwgq & Hwgp & _ & _ & _ & _ & Hbs & Hc3 & Hc4).
                rewrite Hwgq, Hwgp, Hbs; split_and; try exact C1; try exact C2.
                ** intros t0 ck0 sub0 Hpc0; pose proof (Hc3 t0 ck0 sub0 Hpc0) as H3; destruct sub0; try exact I;
                     (destruct H3 as (sub_old & Eold & Hnot); pose proof (C3 t0 ck0 sub_old Eold) as C3'; destruct sub_old; try contradiction;
                      (intros mbf0 cvc0 Embf0 Hcvc0 q0; eapply Nat.le_trans; [exact (C3' mbf0 cvc0 Embf0 Hcvc0 q0) | apply Hvc_ge])).
                ** intros t0 ck0 rem0 Hpc0; exfalso; exact (Hc4 t0 ck0 rem0 Hpc0).
                ** intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (proj1 (proj2 (Hraw r0))) in Hfen; eapply raw_slot_vc_dom_mono; [apply Hvc_ge | exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0)].
                ** intros wr we Hw; destruct (C6 wr we Hw) as [-> Hle]; split; [reflexivity | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]].
                ** intros rr re Hin; destruct (C7 rr re Hin) as [-> Hle]; split; [reflexivity | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]].
                ** destruct (cons_bulk_stage (cpc k c0)) as [|[|[|[|?]]]]; try exact C8;
                     (destruct C8 as (B1 & B2 & B3 & B4 & (we & B5a & B5b)); split_and; try assumption;
                      exists we; split; [exact B5a | eapply Nat.le_trans; [exact B5b | apply Hvc_ge]]).
             ++ split_and; try exact C1; try exact C2; try exact C4.
                ** intros t0 ck0 sub0 Hpc0; pose proof (C3 t0 ck0 sub0 Hpc0) as C3'; destruct sub0; try exact I;
                     (intros mbf0 cvc0 Embf0 Hcvc0 q0; eapply Nat.le_trans; [exact (C3' mbf0 cvc0 Embf0 Hcvc0 q0) | apply Hvc_ge]).
                ** intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; eapply raw_slot_vc_dom_mono; [apply Hvc_ge | exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0)].
                ** intros wr we Hw; destruct (C6 wr we Hw) as [-> Hle]; split; [reflexivity | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]].
                ** intros rr re Hin; destruct (C7 rr re Hin) as [-> Hle]; split; [reflexivity | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]].
                ** destruct (cons_bulk_stage (cpc k0 c0)) as [|[|[|[|?]]]]; try exact C8;
                     (destruct C8 as (B1 & B2 & B3 & B4 & (we & B5a & B5b)); split_and; try assumption;
                      exists we; split; [exact B5a | eapply Nat.le_trans; [exact B5b | apply Hvc_ge]]).
      + (* Case B: [tr_cons_bar k c] single-consumer barrier at [TEIBulkBar1] or [TEIBulkBar2] *)
        rewrite Eps in Hps_hd |- *.
        set (rid := tr_role k c).
        assert (Hpc' : exists pc',
          cons_pc_acts k c pc' = tl (cons_pc_acts k c (cpc k c)) /\
          cpc_wf k c pc' /\
          tcp_in_init pc' = false /\
          (tr_clustered tp = true -> pc' <> TCPDone) /\
          bar1_epoch pc' = bar1_epoch (cpc k c) /\
          (forall r0, c_entered pc' r0 = c_entered (cpc k c) r0 /\ c_fenced pc' r0 = c_fenced (cpc k c) r0 /\
                      c_arrL pc' r0 = c_arrL (cpc k c) r0 /\ c_arrR pc' r0 = c_arrR (cpc k c) r0 /\
                      cons_reading_raw pc' r0 = cons_reading_raw (cpc k c) r0) /\
          cons_wgmma_queued pc' = cons_wgmma_queued (cpc k c) /\
          cons_wgmma_pending pc' = cons_wgmma_pending (cpc k c) /\
          (forall s0, op_just_retired pc' s0 = op_just_retired (cpc k c) s0) /\
          (forall isB s0, op_just_written pc' isB s0 = op_just_written (cpc k c) isB s0) /\
          (forall s0, op_fenced_since_write pc' s0 = op_fenced_since_write (cpc k c) s0) /\
          (forall isB, c_g_written pc' isB = c_g_written (cpc k c) isB) /\
          (forall p0 isB, vote_gen pc' p0 isB = vote_gen (cpc k c) p0 isB) /\
          (forall t0 isB, vote_pre_bar1 pc' t0 isB = vote_pre_bar1 (cpc k c) t0 isB) /\
          cons_bulk_stage pc' = cons_bulk_stage (cpc k c) /\
          (forall t0 ck0 sub0, pc' = TCPChunk t0 ck0 sub0 -> False)).
        { pose proof (ti_cpc_wf _ _ _ _ _ Hinv k c Hk Hc) as Hwfkc.
          destruct Hbar_c as [(wr_sc & post_sc & Epc) | (post_sc & Epc)]; rewrite Epc in Hwfkc |- *.
          - exists (TCPEpi t (Some (TEIBulkWrSc wr_sc post_sc)) rest_e); split_and; try exact Hwfkc; try reflexivity; try (intro; discriminate); try solve [intros; repeat split]; try solve [intros ? ? ? H; discriminate].
          - exists (TCPEpi t (Some (TEIBulkIssue post_sc)) rest_e); split_and; try exact Hwfkc; try reflexivity; try (intro; discriminate); try solve [intros; repeat split]; try solve [intros ? ? ? H; discriminate]. }
        destruct Hpc' as (pc' & Hacts' & Hwf' & Hni' & Hnd' & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & Hnot_ck).
        assert (Hwf_b : act_wf st (ActBarSync (tr_cons_bar k c) [rid] 128) = true)
          by (apply tr_cons_bar_wf; [exact (ti_n_roles _ _ _ _ _ Hinv) | exact (ti_n_slots _ _ _ _ _ Hinv) | exact (ti_threads _ _ _ _ _ Hinv) | exact Hk | exact Hc]).
        assert (Hbok : bar_ok st (tr_cons_bar k c) [rid] 128 = true).
        { destruct (Q13 (tr_cons_bar k c)) as [Hn | [(k' & Hk' & Eb & _) | [(k' & Hk' & Eb & _) | (k' & c' & Hk' & Hc' & Eb & Hs')]]].
          - apply bar_ok_fresh; exact Hn.
          - unfold tr_cons_bar, tr_bar0_id in Eb; destruct (tr_bar_inj k (2 + c) k' 0 ltac:(unfold tr_n_bars_cta; lia) ltac:(unfold tr_n_bars_cta; lia) Eb); lia.
          - unfold tr_cons_bar, tr_bar1_id in Eb; destruct (tr_bar_inj k (2 + c) k' 1 ltac:(unfold tr_n_bars_cta; lia) ltac:(unfold tr_n_bars_cta; lia) Eb); lia.
          - unfold tr_cons_bar in Eb; destruct (tr_bar_inj k (2 + c) k' (2 + c') ltac:(unfold tr_n_bars_cta; lia) ltac:(unfold tr_n_bars_cta; lia) Eb) as [-> Ec']; replace c' with c in Hs' by lia; apply bar_ok_bound_same; exact Hs'. }
        set (stB := bar_bind st (tr_cons_bar k c) [rid] 128).
        set (st1 := bar_sync_apply stB [rid]).
        assert (Hstep : epoch_step st (ActBarSync (tr_cons_bar k c) [rid] 128) = Some st1)
          by (rewrite epoch_step_unfold_wf by exact Hwf_b; cbn [epoch_step_core]; rewrite Hbok; reflexivity).
        split; [apply (epoch_step_outcome_of_some _ _ st1 Hstep)|].
        intros st' Hst'; rewrite Hstep in Hst'; injection Hst' as <-.
        assert (HstB_meta : es_n_roles stB = es_n_roles st /\ es_n_slots stB = es_n_slots st /\
                            es_role_threads stB = es_role_threads st /\ es_roles stB = es_roles st /\
                            es_slots stB = es_slots st /\ es_mbars stB = es_mbars st /\
                            es_syncs stB = es_syncs st /\ es_unfenced stB = es_unfenced st)
          by (unfold stB, bar_bind; destruct (es_bars st (tr_cons_bar k c)); cbn; repeat split).
        destruct HstB_meta as (Bn & Bs & Bth & Bro & Bsl & Bmb & Bsyn & Bunf).
        assert (Hmeta1 : es_n_roles st1 = es_n_roles st /\ es_n_slots st1 = es_n_slots st /\
                         es_role_threads st1 = es_role_threads st /\ es_slots st1 = es_slots st /\
                         es_mbars st1 = es_mbars st /\ es_bars st1 = es_bars stB /\
                         es_syncs st1 = [rid] :: es_syncs st /\ es_unfenced st1 = es_unfenced st).
        { destruct (bar_sync_keeps_queues stB [rid] 0) as (_ & _ & _ & A4 & A5 & _ & A7 & A8 & A9 & A10 & A11).
          destruct (bar_sync_keeps_bulk_syncs stB [rid] 0) as (_ & _ & B3).
          fold st1 in A4, A5, A7, A8, A9, A10, A11, B3; rewrite Bn, Bs, Bth, Bsl, Bmb, Bsyn, Bunf in *; repeat split; assumption. }
        destruct Hmeta1 as (Mn & Ms & Mth & Msl & Mmb & Mba & Msyn & Munf).
        assert (Hro_keep : forall q,
          rs_wgmma_queue (es_roles st1 q) = rs_wgmma_queue (es_roles st q) /\
          rs_wgmma_pending_smem (es_roles st1 q) = rs_wgmma_pending_smem (es_roles st q) /\
          rs_wgmma_pending_regs (es_roles st1 q) = rs_wgmma_pending_regs (es_roles st q) /\
          rs_wgmma_touched_regs (es_roles st1 q) = rs_wgmma_touched_regs (es_roles st q) /\
          rs_bulk_queue (es_roles st1 q) = rs_bulk_queue (es_roles st q) /\
          rs_bulk_pending (es_roles st1 q) = rs_bulk_pending (es_roles st q) /\
          wgq_of (es_roles st1 q) = wgq_of (es_roles st q)).
        { intro q; destruct (bar_sync_keeps_queues stB [rid] q) as (A1 & A2 & A3 & _).
          destruct (bar_sync_keeps_bulk_syncs stB [rid] q) as (B1 & B2 & _).
          pose proof (bar_sync_keeps_touched stB [rid] q) as Ht1.
          fold st1 in A1, A2, A3, B1, B2, Ht1; rewrite Bro in A1, A2, A3, B1, B2, Ht1;
            repeat split; try assumption; unfold wgq_of; rewrite A1, A2; reflexivity. }
        assert (Hvc_ge : forall q x, rs_vc (es_roles st q) x <= rs_vc (es_roles st1 q) x).
        { intros q x; destruct (in_dec Nat.eq_dec q [rid]) as [Hin | Hni].
          - pose proof (bar_sync_vc_mono stB [rid] q x Hin) as Hm; fold st1 in Hm; rewrite Bro in Hm; exact Hm.
          - pose proof (bar_sync_vc_outside stB [rid] q Hni) as Ho; fold st1 in Ho; rewrite Bro in Ho; rewrite Ho; lia. }
        assert (Hbars1 : forall b0, es_bars st1 b0 = None \/
          (exists k0, k0 < NC /\ b0 = tr_bar0_id k0 /\ es_bars st1 b0 = Some (tr_cta_roles k0, tr_cta_threads)) \/
          (exists k0, k0 < NC /\ b0 = tr_bar1_id k0 /\ es_bars st1 b0 = Some (tr_cons_roles k0, 256)) \/
          (exists k0 c0, k0 < NC /\ c0 < 2 /\ b0 = tr_cons_bar k0 c0 /\ es_bars st1 b0 = Some ([tr_role k0 c0], 128))).
        { intro b0; rewrite Mba; unfold stB, bar_bind; destruct (es_bars st (tr_cons_bar k c)) eqn:Eold; [exact (Q13 b0)|].
          cbn [es_bars upd_bar]; destruct (Nat.eqb_spec b0 (tr_cons_bar k c)) as [-> | Hne];
            [right; right; right; exists k, c; repeat split; assumption | exact (Q13 b0)]. }
        clearbody st1.
        set (cpc' := fun k0 c0 => if (k0 =? k) && (c0 =? c) then pc' else cpc k0 c0).
        exists ppc, cpc', 1; constructor;
          try (rewrite Mn; exact (ti_n_roles _ _ _ _ _ Hinv)); try (rewrite Ms; exact (ti_n_slots _ _ _ _ _ Hinv));
          try (rewrite Mth; exact (ti_threads _ _ _ _ _ Hinv)); try exact (ti_ppc_wf _ _ _ _ _ Hinv);
          try exact (ti_gphase_bound _ _ _ _ _ Hinv); try (intros; discriminate).
        * intros k0 Hk0; unfold pass_barrier, nat_in_list; cbn [existsb orb].
          rewrite (proj2 (Nat.eqb_neq (tr_prod k0) rid) ltac:(clear - Hc; unfold rid, tr_prod, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_prod _ _ _ _ _ Hinv k0 Hk0).
        * intros k0 c0 Hk0 Hc0; unfold pass_barrier, cpc', nat_in_list; cbn [existsb orb].
          destruct (Nat.eqb_spec k0 k) as [->|Hnek]; destruct (Nat.eqb_spec c0 c) as [->|Hnec]; cbn;
            [rewrite Nat.eqb_refl, (ti_progs_cons _ _ _ _ _ Hinv k c Hk Hc); symmetry; exact Hacts'
            |rewrite (proj2 (Nat.eqb_neq (tr_role k c0) rid) ltac:(clear - Hc Hc0 Hnec; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k c0 Hk0 Hc0)
            |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c Hk0 Hc0)
            |rewrite (proj2 (Nat.eqb_neq (tr_role k0 c0) rid) ltac:(clear - Hc Hc0 Hnek; unfold rid, tr_role, tr_n_roles_cta; lia)); exact (ti_progs_cons _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
        * intros r1 Hr1; unfold pass_barrier; rewrite (ti_progs_oob _ _ _ _ _ Hinv r1 Hr1); destruct (nat_in_list _ _); reflexivity.
        * intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [exact Hwf' | exact (ti_cpc_wf _ _ _ _ _ Hinv k c0 Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c Hk0 Hc0) | exact (ti_cpc_wf _ _ _ _ _ Hinv k0 c0 Hk0 Hc0)].
        * intros _; rewrite Msl, Mmb, Msyn, Munf; split_and; try exact Q1; try exact Q4; try exact Hbars1.
          -- intros k0 c0 Hk0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn; [split; assumption | exact (Q2 k c0 Hk0 Hc0) | exact (Q2 k0 c Hk0 Hc0) | exact (Q2 k0 c0 Hk0 Hc0)].
          -- intros k0 Hk0; assert (Hb1 : forall c0, bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0))
               by (intro c0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [exact S1 | reflexivity | reflexivity | reflexivity]);
             rewrite !Hb1; exact (Q3 k0 Hk0).
          -- intros k0 r0 Hk0 Hr0; destruct (Q5 k0 r0 Hk0 Hr0) as (mbe & Embe & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
             assert (Hsame : forall k1 c1, c_arrL (cpc' k1 c1) r0 = c_arrL (cpc k1 c1) r0 /\ c_arrR (cpc' k1 c1) r0 = c_arrR (cpc k1 c1) r0 /\ c_fenced (cpc' k1 c1) r0 = c_fenced (cpc k1 c1) r0)
               by (intros k1 c1; unfold cpc'; destruct (Nat.eqb_spec k1 k) as [->|]; destruct (Nat.eqb_spec c1 c) as [->|]; cbn [andb]; [destruct (S2 r0) as (_ & A & B & C0 & _); repeat split; assumption | repeat split | repeat split | repeat split]).
             exists mbe; split; [exact Embe | cbv zeta; split_and; try assumption].
             ++ intros q0 Hq0; eapply mbar_visible_to_mono; [exact (Hvc_ge q0) | exact (E6 q0 Hq0)].
             ++ intros c0 Hc0; rewrite (proj1 (Hsame k0 c0)), (proj1 (proj2 (Hsame (1 - k0) c0))); exact (E7 c0 Hc0).
             ++ rewrite (proj1 (Hsame k0 0)), (proj1 (Hsame k0 1)), (proj1 (proj2 (Hsame (1 - k0) 0))), (proj1 (proj2 (Hsame (1 - k0) 1))); exact E8.
             ++ intros c0 Hc0 Harr; rewrite (proj1 (Hsame k0 c0)) in Harr; exact (E13 c0 Hc0 Harr).
             ++ intros Hcl c0 Hc0 Harr; rewrite (proj1 (proj2 (Hsame (1 - k0) c0))) in Harr; exact (E14 Hcl c0 Hc0 Harr).
             ++ intros p' cvc0 Hp' Hcvc0; destruct (E15 p' cvc0 Hp' Hcvc0) as (A1 & A2 & A3); split_and.
                ** intros Hst0 Hsp q0; eapply Nat.le_trans; [exact (A1 Hst0 Hsp q0) | apply Hvc_ge].
                ** intros c0 Hc0 Hfen; rewrite (proj2 (proj2 (Hsame k0 c0))) in Hfen; exact (A2 c0 Hc0 Hfen).
                ** intros Hcl c0 Hc0 Hfen; rewrite (proj2 (proj2 (Hsame (1 - k0) c0))) in Hfen; exact (A3 Hcl c0 Hc0 Hfen).
          -- intros k0 r0 Hk0 Hr0; destruct (Q6 k0 r0 Hk0 Hr0) as (mbf & Embf & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18).
             exists mbf; split; [exact Embf | cbv zeta; split_and; try assumption].
             ++ intros q0 Hq0; eapply mbar_visible_to_mono; [exact (Hvc_ge q0) | exact (F3 q0 Hq0)].
             ++ intros c0 Hc0; unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite (proj1 (S2 r0)) | | |]; exact (F17 _ Hc0).
          -- intros q0 s0 Hin; destruct (Q7 q0 s0 Hin) as (k0 & c0 & r0 & x0 & Hk0 & Hc0 & Hr0 & Eq0 & Es0 & Hx0 & Hrr).
             exists k0, c0, r0, x0; split_and; try assumption.
             unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [rewrite (proj2 (proj2 (proj2 (proj2 (S2 r0))))) | | |]; exact Hrr.
          -- intros k0 r0 x0 Hk0 Hr0 Hx0; cbv zeta; destruct (Q8 k0 r0 x0 Hk0 Hr0 Hx0) as [Hsf Hq8]; split.
             ++ unfold slot_store_fenced, role_env; rewrite Msl, Mn; exact Hsf.
             ++ intros mbf Embf; cbv zeta; destruct (Hq8 mbf Embf) as [A1 A2]; split.
                ** intros Hlc; destruct (A1 Hlc) as (B1 & B2 & B3); split_and; [exact B1 | exact B2 | intros e0 He0; eapply Nat.le_trans; [exact (B3 e0 He0) | apply Hvc_ge]].
                ** intros Hlc; destruct (A2 Hlc) as [A2a A2b]; split; [exact A2a|].
                   intros p' Ep'; destruct (A2b p' Ep') as (B1 & B2 & (e0 & B3a & B3b & B3c) & B4); split_and; [exact B1 | exact B2 | |].
                   --- exists e0; split_and; [exact B3a | eapply Nat.le_trans; [exact B3b | apply Hvc_ge] | exact B3c].
                   --- intros rr re Hin; destruct (B4 rr re Hin) as (c' & Hc' & Err & Hle); exists c'; split_and; [exact Hc' | exact Err | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]].
          -- intros k0 c0 s1 isB Hk0 Hc0 Hs1 ls s0 sl; unfold sl, s0; clear sl s0.
             destruct (Q9 k0 c0 s1 isB Hk0 Hc0 Hs1) as (A1 & A2 & A3 & A4 & A5 & A6); fold ls in A1, A2, A3, A4, A5, A6.
             assert (Hsame : op_just_written (cpc' k0 c0) isB s1 = op_just_written (cpc k0 c0) isB s1 /\
                             op_fenced_since_write (cpc' k0 c0) s1 = op_fenced_since_write (cpc k0 c0) s1 /\
                             c_g_written (cpc' k0 c0) isB = c_g_written (cpc k0 c0) isB)
               by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [split_and; [apply S6 | apply S7 | apply S8] | repeat split | repeat split | repeat split]).
             rewrite (proj1 Hsame), (proj1 (proj2 Hsame)), (proj2 (proj2 Hsame)); split_and; try exact A3.
             ++ eapply owner_eq_wgmma_ext; [|exact A1]; intros q0 _; rewrite (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (Hro_keep q0))))))); reflexivity.
             ++ intros wr we Hw; destruct (A2 wr we Hw) as [-> Hle]; split; [reflexivity | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]].
             ++ intros Hj; destruct (A4 Hj) as [(we & Ew & Hle) Hp]; split; [exists we; split; [exact Ew | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]] | exact Hp].
             ++ intros Hj; destruct (A5 Hj) as [Hp Hw]; split; [exact Hp | intros we Ew; destruct (Hw we Ew) as [Hp2 Hle]; split; [exact Hp2 | intros c' Hc'; eapply Nat.le_trans; [exact (Hle c' Hc') | apply Hvc_ge]]].
             ++ intros rr re Hin; destruct (A6 rr re Hin) as (c' & Hc' & Err & Hle & Hdisj); exists c'; split_and; [exact Hc' | exact Err | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]|].
                assert (Hq : cons_wgmma_queued (cpc' k0 c') = cons_wgmma_queued (cpc k0 c') /\ op_just_retired (cpc' k0 c') s1 = op_just_retired (cpc k0 c') s1)
                  by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c' c) as [->|]; cbn [andb]; [split; [exact S3 | apply S5] | split; reflexivity | split; reflexivity | split; reflexivity]).
                rewrite (proj1 Hq), (proj2 Hq); destruct Hdisj as [H1 | [H2 | H3]]; [left; exact H1 | right; left; exact H2 | right; right; intros c2 Hc2; eapply Nat.le_trans; [exact (H3 c2 Hc2) | apply Hvc_ge]].
          -- intros k0 c0 p_par isB Hk0 Hc0 Hpp ls sl; unfold sl; clear sl.
             pose proof (Q10 k0 c0 p_par isB Hk0 Hc0 Hpp) as Q10'; cbv zeta in Q10'; fold ls in Q10'.
             assert (Hsame : vote_gen (cpc' k0 c0) p_par isB = vote_gen (cpc k0 c0) p_par isB /\
                             bar1_epoch (cpc' k0 c0) = bar1_epoch (cpc k0 c0) /\
                             forall t', vote_pre_bar1 (cpc' k0 c0) t' isB = vote_pre_bar1 (cpc k0 c0) t' isB)
               by (unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb]; [split_and; [apply S9 | exact S1 | intro; apply S10] | repeat split | repeat split | repeat split]).
             rewrite (proj1 Hsame); destruct (vote_gen (cpc k0 c0) p_par isB) as [|t']; [exact Q10'|].
             destruct Q10' as (stmp & rds & Esl & Hstmp & Hpre & Hrds); exists stmp, rds; split_and; [exact Esl | cbn [length]; lia | |].
             ++ intros Hpb c' Hc'; rewrite (proj2 (proj2 Hsame)) in Hpb; apply synced_since_cons_mono; [exact Hstmp | exact (Hpre Hpb c' Hc')].
             ++ intros rr rsmp Hin; destruct (Hrds rr rsmp Hin) as (Hle & Hrr & Hsyn); rewrite (proj1 (proj2 Hsame)); split_and; [cbn [length]; lia | exact Hrr | intros Hlt; apply synced_since_cons_mono; [exact Hle | exact (Hsyn Hlt)]].
          -- intros k0 Hk0; cbv zeta; destruct (Hro_keep (tr_prod k0)) as (R1 & R2 & R3 & _ & R5 & R6 & _); rewrite R1, R2, R3, R5, R6; exact (Q11 k0 Hk0).
          -- intros k0 c0 Hk0 Hc0; cbv zeta; destruct (Q12 k0 c0 Hk0 Hc0) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
             destruct (Hro_keep (tr_role k0 c0)) as (R1 & R2 & R3 & R4 & R5 & R6 & _); rewrite R1, R2, R3, R4, R5, R6.
             unfold cpc'; destruct (Nat.eqb_spec k0 k) as [->|]; destruct (Nat.eqb_spec c0 c) as [->|]; cbn [andb].
             ++ rewrite S3, S4, S11; split_and; try exact C1; try exact C2.
                ** intros t0 ck0 sub0 Hpc0; exfalso; exact (Hnot_ck t0 ck0 sub0 Hpc0).
                ** intros t0 ck0 rem0 Hpc0; exfalso; exact (Hnot_ck t0 ck0 (TCCWgIss rem0) Hpc0).
                ** intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; rewrite (proj1 (proj2 (S2 r0))) in Hfen; eapply raw_slot_vc_dom_mono; [apply Hvc_ge | exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0)].
                ** intros wr we Hw; destruct (C6 wr we Hw) as [-> Hle]; split; [reflexivity | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]].
                ** intros rr re Hin; destruct (C7 rr re Hin) as [-> Hle]; split; [reflexivity | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]].
                ** destruct (cons_bulk_stage (cpc k c)) as [|[|[|[|?]]]]; try exact C8;
                     (destruct C8 as (B1 & B2 & B3 & B4 & (we & B5a & B5b)); split_and; try assumption;
                      exists we; split; [exact B5a | eapply Nat.le_trans; [exact B5b | apply Hvc_ge]]).
             ++ split_and; try exact C1; try exact C2; try exact C4;
                  [intros t0 ck0 sub0 Hpc0; pose proof (C3 t0 ck0 sub0 Hpc0) as C3'; destruct sub0; try exact I; (intros mbf0 cvc0 Embf0 Hcvc0 q0; eapply Nat.le_trans; [exact (C3' mbf0 cvc0 Embf0 Hcvc0 q0) | apply Hvc_ge])
                  |intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; eapply raw_slot_vc_dom_mono; [apply Hvc_ge | exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0)]
                  |intros wr we Hw; destruct (C6 wr we Hw) as [-> Hle]; split; [reflexivity | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]]
                  |intros rr re Hin; destruct (C7 rr re Hin) as [-> Hle]; split; [reflexivity | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]]
                  |destruct (cons_bulk_stage (cpc k c0)) as [|[|[|[|?]]]]; try exact C8; (destruct C8 as (B1 & B2 & B3 & B4 & (we & B5a & B5b)); split_and; try assumption; exists we; split; [exact B5a | eapply Nat.le_trans; [exact B5b | apply Hvc_ge]])].
             ++ split_and; try exact C1; try exact C2; try exact C4;
                  [intros t0 ck0 sub0 Hpc0; pose proof (C3 t0 ck0 sub0 Hpc0) as C3'; destruct sub0; try exact I; (intros mbf0 cvc0 Embf0 Hcvc0 q0; eapply Nat.le_trans; [exact (C3' mbf0 cvc0 Embf0 Hcvc0 q0) | apply Hvc_ge])
                  |intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; eapply raw_slot_vc_dom_mono; [apply Hvc_ge | exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0)]
                  |intros wr we Hw; destruct (C6 wr we Hw) as [-> Hle]; split; [reflexivity | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]]
                  |intros rr re Hin; destruct (C7 rr re Hin) as [-> Hle]; split; [reflexivity | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]]
                  |destruct (cons_bulk_stage (cpc k0 c)) as [|[|[|[|?]]]]; try exact C8; (destruct C8 as (B1 & B2 & B3 & B4 & (we & B5a & B5b)); split_and; try assumption; exists we; split; [exact B5a | eapply Nat.le_trans; [exact B5b | apply Hvc_ge]])].
             ++ split_and; try exact C1; try exact C2; try exact C4;
                  [intros t0 ck0 sub0 Hpc0; pose proof (C3 t0 ck0 sub0 Hpc0) as C3'; destruct sub0; try exact I; (intros mbf0 cvc0 Embf0 Hcvc0 q0; eapply Nat.le_trans; [exact (C3' mbf0 cvc0 Embf0 Hcvc0 q0) | apply Hvc_ge])
                  |intros r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0; eapply raw_slot_vc_dom_mono; [apply Hvc_ge | exact (C5 r0 p' Hr0 Hfen mbf0 Embf0 Hphf x0 Hx0)]
                  |intros wr we Hw; destruct (C6 wr we Hw) as [-> Hle]; split; [reflexivity | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]]
                  |intros rr re Hin; destruct (C7 rr re Hin) as [-> Hle]; split; [reflexivity | eapply Nat.le_trans; [exact Hle | apply Hvc_ge]]
                  |destruct (cons_bulk_stage (cpc k0 c0)) as [|[|[|[|?]]]]; try exact C8; (destruct C8 as (B1 & B2 & B3 & B4 & (we & B5a & B5b)); split_and; try assumption; exists we; split; [exact B5a | eapply Nat.le_trans; [exact B5b | apply Hvc_ge]])].
  Qed.

  (** Phase 1 Closing Cluster Barrier ([csync L]): proves [tma_quiet st = true] and advances to Phase 2. *)
  Lemma tr_inv_p1_csync_end : forall st p ppc cpc ps th,
    tr_inv_body st p ppc cpc 1 ->
    (forall k, k < NC -> prod_pc_head (ppc k)) ->
    (forall k c, k < NC -> c < 2 -> cons_pc_head (cpc k c)) ->
    ps <> [] ->
    (forall r, In r ps -> exists rest, p r = ActClusterSync ps th :: rest) ->
    epoch_step_outcome st (ActClusterSync ps th) <> StepErr /\
    (forall st', epoch_step st (ActClusterSync ps th) = Some st' ->
      tr_inv st' (pass_barrier p ps)).
  Proof.
    intros st p ppc cpc ps th Hinv Hphd Hchd Hps_ne Hps_hd.
    destruct (ti_phase1 _ _ _ _ _ Hinv eq_refl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13).
    destruct ps as [|r0 ps_tl]; [contradiction|].
    destruct (Hps_hd r0 (or_introl eq_refl)) as (rest0 & Hr0_eq).
    assert (Hr0_lt : r0 < NC * tr_n_roles_cta).
    { destruct (Nat.lt_ge_cases r0 (NC * tr_n_roles_cta)); [assumption|].
      rewrite (ti_progs_oob _ _ _ _ _ Hinv r0 H) in Hr0_eq; discriminate. }
    assert (Hcs_cl : ActClusterSync (r0 :: ps_tl) th = csync L /\ tr_clustered tp = true).
    { destruct (tr_role_decomp r0 Hr0_lt) as [(k & Hk & ->) | (k & c & Hk & Hc & ->)].
      - rewrite (ti_progs_prod _ _ _ _ _ Hinv k Hk) in Hr0_eq.
        destruct (prod_p1_head_csync k (ppc k) (tr_prod k :: ps_tl) th rest0 (proj1 (Q1 k Hk)) (ti_ppc_wf _ _ _ _ _ Hinv k Hk) (Hphd k Hk) Hr0_eq) as (_ & Ea & Hcl); split; assumption.
      - rewrite (ti_progs_cons _ _ _ _ _ Hinv k c Hk Hc) in Hr0_eq.
        destruct (cons_p1_head_csync k c (cpc k c) (tr_role k c :: ps_tl) th rest0 (proj1 (Q2 k c Hk Hc)) (ti_cpc_wf _ _ _ _ _ Hinv k c Hk Hc) (Hchd k c Hk Hc) Hr0_eq) as (_ & Ea & Hcl); split; assumption. }
    destruct Hcs_cl as [Ecs Hcl].
    assert (HNC : NC = 2) by (unfold NC, tr_n_ctas; rewrite Hcl; reflexivity).
    assert (Eps : r0 :: ps_tl = PtxClusterWf.all_roles L) by (change (csync L) with (ActClusterSync (PtxClusterWf.all_roles L) (2 * tr_cta_threads)) in Ecs; congruence).
    assert (Eth : th = 2 * tr_cta_threads) by (change (csync L) with (ActClusterSync (PtxClusterWf.all_roles L) (2 * tr_cta_threads)) in Ecs; congruence).
    subst th; rewrite Eps in Hps_hd |- *.
    assert (Hin_cl : forall q, q < 6 -> In q (PtxClusterWf.all_roles L))
      by (intros q Hq; unfold PtxClusterWf.all_roles, L, tr_layout; cbn; lia).
    assert (Hprod_end : forall k, k < NC -> ppc k = TPPCSyncEnd).
    { intros k Hk; destruct (Hps_hd (tr_prod k) (Hin_cl (tr_prod k) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia))) as (rest & Ep).
      rewrite (ti_progs_prod _ _ _ _ _ Hinv k Hk) in Ep.
      exact (proj1 (prod_p1_head_csync k (ppc k) _ _ rest (proj1 (Q1 k Hk)) (ti_ppc_wf _ _ _ _ _ Hinv k Hk) (Hphd k Hk) Ep)). }
    assert (Hcons_end : forall k c, k < NC -> c < 2 -> cpc k c = TCPCSyncEnd).
    { intros k c Hk Hc; destruct (Hps_hd (tr_role k c) (Hin_cl (tr_role k c) ltac:(unfold tr_role, tr_n_roles_cta; lia))) as (rest & Ep).
      rewrite (ti_progs_cons _ _ _ _ _ Hinv k c Hk Hc) in Ep.
      exact (proj1 (cons_p1_head_csync k c (cpc k c) _ _ rest (proj1 (Q2 k c Hk Hc)) (ti_cpc_wf _ _ _ _ _ Hinv k c Hk Hc) (Hchd k c Hk Hc) Ep)). }
    assert (Hmb_zero : forall m mb, es_mbars st m = Some mb -> mb_completed_tmas mb = mb_issued_tmas mb).
    { intros m mb Em; destruct (tr_mbar_dec m) as [(k & r & Hk & Hr & ->) | [(k & r & Hk & Hr & ->) | Hoth]].
      - destruct (Q6 k r Hk Hr) as (mbf & Emf & _ & _ & _ & Fpf_le & _ & _ & _ & _ & _ & _ & _ & Fiss & _ & Fcmp_le & _ & _ & Fent & _).
        rewrite Emf in Em; injection Em as <-.
        pose proof (Fent 0 ltac:(lia)) as Hent0;
        rewrite (Hcons_end k 0 Hk ltac:(lia)) in Hent0;
        rewrite (Hprod_end k Hk) in Fpf_le, Fiss;
        rewrite (Hprod_end (1 - k) ltac:(lia)) in Fiss;
        unfold tpp_exp, tpp_leg_rawA, tpp_leg_ownB, tpp_leg_peerB in Fpf_le, Fiss;
        cbn [c_entered tpp_g tpp_past_exp tpp_issued_rawA tpp_issued_ownB tpp_issued_peerB] in Hent0, Fpf_le, Fiss;
        rewrite !Bool.andb_false_r in Fpf_le, Fiss; rewrite Hcl in Fiss; cbv iota in Fpf_le, Fiss; lia.
      - destruct (Q5 k r Hk Hr) as (mbe & Eme & _ & _ & _ & Hiss & Hcmp & _); rewrite Eme in Em; injection Em as <-; lia.
      - rewrite (Q4 m Hoth) in Em; discriminate. }
    assert (Htq : tma_quiet st = true).
    { apply tr_tma_quiet_from_zero; [|exact Q4].
      intros k r Hk Hr; split; intros mb Em; exact (Hmb_zero _ mb Em). }
    assert (Hwf_cs : act_wf st (csync L) = true)
      by (apply tr_csync_wf; [exact Hcl | exact (ti_n_roles _ _ _ _ _ Hinv) | exact (ti_n_slots _ _ _ _ _ Hinv) | exact (ti_threads _ _ _ _ _ Hinv)]).
    set (st1 := bar_sync_apply st (PtxClusterWf.all_roles L)).
    assert (Hstep : epoch_step st (csync L) = Some st1).
    { rewrite epoch_step_unfold_wf by exact Hwf_cs; unfold csync, PtxClusterWf.all_roles, L, tr_layout; cbn [epoch_step_core]; fold (PtxClusterWf.all_roles L); rewrite Htq; reflexivity. }
    split; [apply (epoch_step_outcome_of_some _ _ st1 Hstep)|].
    intros st' Hst'; change (ActClusterSync (PtxClusterWf.all_roles L) (2 * tr_cta_threads)) with (csync L) in Hst'; rewrite Hstep in Hst'; injection Hst' as <-.
    destruct (bar_sync_keeps_queues st (PtxClusterWf.all_roles L) 0) as (_ & _ & _ & _ & Emb1 & Embi1 & _ & _ & Enr1 & Ens1 & Eth1).
    fold st1 in Emb1, Embi1, Enr1, Ens1, Eth1.
    exists (fun _ => TPPDone), (fun _ _ => TCPDone), 2; constructor;
      try (rewrite Enr1; exact (ti_n_roles _ _ _ _ _ Hinv));
      try (rewrite Ens1; exact (ti_n_slots _ _ _ _ _ Hinv));
      try (rewrite Eth1; exact (ti_threads _ _ _ _ _ Hinv));
      try (rewrite Hcl; lia); try (intros; exact I); try (intros; discriminate).
    - intros k Hk; unfold pass_barrier; rewrite (proj2 (nat_in_list_true_iff _ _) (Hin_cl (tr_prod k) ltac:(unfold tr_prod, tr_role, tr_n_roles_cta; lia))), (ti_progs_prod _ _ _ _ _ Hinv k Hk), (Hprod_end k Hk); reflexivity.
    - intros k c Hk Hc; unfold pass_barrier; rewrite (proj2 (nat_in_list_true_iff _ _) (Hin_cl (tr_role k c) ltac:(unfold tr_role, tr_n_roles_cta; lia))), (ti_progs_cons _ _ _ _ _ Hinv k c Hk Hc), (Hcons_end k c Hk Hc); reflexivity.
    - intros r1 Hr1; unfold pass_barrier; rewrite (ti_progs_oob _ _ _ _ _ Hinv r1 Hr1); destruct (nat_in_list _ _); reflexivity.
    - intros _; split_and; [exact Hcl | intros; reflexivity | intros; reflexivity | unfold tma_quiet; rewrite Embi1, Emb1; exact Htq | intros m mb Em; rewrite Emb1 in Em; exact (Hmb_zero m mb Em)].
  Qed.

  (* =================================================================== *)
  (* Section 11: Main Preservation Theorem & Safety Corollaries          *)
  (* =================================================================== *)

  Lemma tr_inv_step : forall st p a p',
    tr_inv st p ->
    tr_ready st p a p' ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> tr_inv st' p').
  Proof.
    intros st p a p' Hinv Hrd.
    destruct Hinv as (ppc0 & cpc0 & gphase & Hbody0).
    destruct (tr_inv_norm_all st p ppc0 cpc0 gphase Hbody0) as (ppc & cpc & Hphd & Hchd & Hbody).
    destruct gphase as [|[|[|?]]].
    - exact (tr_inv_step_phase0 st p ppc cpc a p' Hbody Hphd Hchd Hrd).
    - destruct (tr_ready_cases st p a p' Hrd)
        as [(r & rest & Hp & Hra & ->)
          | [(b & ps & th & -> & Hps_ne & Hps_hd & ->)
          | [(ps & th & -> & Hps_ne & Hps_hd & ->)
          | (m & mb & -> & Em & Hlt & Htx & ->)]]].
      + assert (Hr_lt : r < NC * tr_n_roles_cta).
        { destruct (Nat.lt_ge_cases r (NC * tr_n_roles_cta)); [assumption|].
          rewrite (ti_progs_oob _ _ _ _ _ Hbody r H) in Hp; discriminate. }
        destruct (tr_role_decomp r Hr_lt) as [(k & Hk & ->) | (k & c & Hk & Hc & ->)].
        * apply (tr_inv_p1_prod_step st p ppc cpc k a rest Hbody Hk (Hphd k Hk) Hp);
            [intros b ps th ->; cbn in Hra; discriminate | intros ps th ->; cbn in Hra; discriminate].
        * exact (tr_inv_p1_cons_step st p ppc cpc k c a rest Hbody Hk Hc (Hchd k c Hk Hc) Hp Hra).
      + exact (tr_inv_p1_bar_step st p ppc cpc b ps th Hbody Hphd Hchd Hps_ne Hps_hd).
      + exact (tr_inv_p1_csync_end st p ppc cpc ps th Hbody Hphd Hchd Hps_ne Hps_hd).
      + exact (tr_inv_p1_tma_complete st p ppc cpc m mb Hbody Em Hlt Htx).
    - exfalso; destruct (ti_phase2 _ _ _ _ _ Hbody eq_refl) as (Hcl & Hp2 & Hc2 & _ & Hmbt).
      assert (Hnil : forall r, p r = []).
      { intro r; destruct (Nat.lt_ge_cases r (NC * tr_n_roles_cta)) as [Hr | Hr];
          [|exact (ti_progs_oob _ _ _ _ _ Hbody r Hr)].
        destruct (tr_role_decomp r Hr) as [(k & Hk & ->) | (k & c & Hk & Hc & ->)];
          [rewrite (ti_progs_prod _ _ _ _ _ Hbody k Hk), (Hp2 k Hk); reflexivity
          |rewrite (ti_progs_cons _ _ _ _ _ Hbody k c Hk Hc), (Hc2 k c Hk Hc); reflexivity]. }
      destruct (tr_ready_cases st p a p' Hrd)
        as [(r & rest & Hp & _ & _)
          | [(b & ps & th & _ & Hps_ne & Hps_hd & _)
          | [(ps & th & _ & Hps_ne & Hps_hd & _)
          | (m & mb & _ & Em & Hlt & _ & _)]]].
      + rewrite (Hnil r) in Hp; discriminate.
      + destruct ps as [|r0 ?]; [contradiction|]; destruct (Hps_hd r0 (or_introl eq_refl)) as (? & E); rewrite (Hnil r0) in E; discriminate.
      + destruct ps as [|r0 ?]; [contradiction|]; destruct (Hps_hd r0 (or_introl eq_refl)) as (? & E); rewrite (Hnil r0) in E; discriminate.
      + pose proof (Hmbt m mb Em); lia.
    - exfalso; pose proof (ti_gphase_bound _ _ _ _ _ Hbody) as Hgb; destruct (tr_clustered tp) in Hgb; lia.
  Qed.

End TrSafeDef.

(** ** Top-Level Safety Theorems (1-CTA & 2-CTA Cluster) *)

Theorem tr_program_safe_one_cta : forall tp P,
  tr_clustered tp = false ->
  tr_wf tp ->
  tr_program_ok tp P ->
  bridge_safe (tr_st0 tp) (tr_progs tp P).
Proof.
  intros tp P Hcl Hwf Hpok acts st p a p' Hsched Hrd.
  assert (Hinv : tr_inv tp P st p).
  { clear Hrd. generalize (tr_inv_init tp P Hpok).
    induction Hsched as [st0 p0 | st0 p0 a0 st1 p1 acts0 st2 p2 Hrd0 Hs0 Hrest IH]; intro Hi; [exact Hi|].
    apply IH; apply (proj2 (tr_inv_step tp P Hwf Hpok st0 p0 a0 p1 Hi ltac:(unfold tr_ready; rewrite Hcl; exact Hrd0)) st1 Hs0). }
  exact (proj1 (tr_inv_step tp P Hwf Hpok st p a p' Hinv ltac:(unfold tr_ready; rewrite Hcl; exact Hrd))).
Qed.

Theorem tr_program_safe_cluster : forall tp P,
  tr_clustered tp = true ->
  tr_wf tp ->
  tr_program_ok tp P ->
  cluster_safe (tr_st0 tp) (tr_progs tp P).
Proof.
  intros tp P Hcl Hwf Hpok acts st p a p' Hsched Hrd.
  assert (Hinv : tr_inv tp P st p).
  { clear Hrd. generalize (tr_inv_init tp P Hpok).
    induction Hsched as [st0 p0 | st0 p0 a0 st1 p1 acts0 st2 p2 Hrd0 Hs0 Hrest IH]; intro Hi; [exact Hi|].
    apply IH; apply (proj2 (tr_inv_step tp P Hwf Hpok st0 p0 a0 p1 Hi ltac:(unfold tr_ready; rewrite Hcl; exact Hrd0)) st1 Hs0). }
  exact (proj1 (tr_inv_step tp P Hwf Hpok st p a p' Hinv ltac:(unfold tr_ready; rewrite Hcl; exact Hrd))).
Qed.

