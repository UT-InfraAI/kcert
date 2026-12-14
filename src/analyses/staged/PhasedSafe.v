(** * Schedule-independent monitor safety ([bridge_safe]) for S3 producer/consumer rings (KCert #1706 Wave 3)

    Proves [pc_program_safe : pc_ring_wf rp -> pc_program_ok rp P -> bridge_safe (pc_st0 rp) (pc_progs rp P)]
    for any [n_cons >= 1] consumers (128 threads each), 1 producer (any positive warp-aligned thread count),
    any ring depth [R >= 2], arbitrary disjoint stage slot sets, SS or RS (Option A generic-read + proxy-fence)
    mode, pipelined [wait_group 1] + tile-end [wait_group 0] drain, and optional trailing producer-drain barrier. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge.
From Kcert.Analyses.staged Require Import PhasedRingDef.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Arguments Nat.mul _ _ : simpl never.

Section SafeProof.
  Variable rp : pc_ring_params.
  Variable P : pc_program.
  Hypothesis Hwf : pc_ring_wf rp.
  Hypothesis Hpok : pc_program_ok rp P.

  (** ** Remaining program suffixes *)

  Definition role_tail_full (r : role_id) : list epoch_action :=
    pcp_tail_pre P r ++ (if pcr_trailing_bar rp then [pc_bar0 rp] else []) ++ pcp_tail_post P r.

  Definition prod_chunks_from (g : nat) : list epoch_action :=
    flat_map (fun k => prod_chunk_acts rp k (pcp_prod P k)) (seq g (pcp_total P - g)).

  Definition cons_chunks_from (c g : nat) : list epoch_action :=
    flat_map (fun k => cons_chunk_acts rp c k (has_prev_of (pcp_drain P) k) (pcp_drain P k) (pcp_cons P c k))
             (seq g (pcp_total P - g)).

  Lemma prod_chunks_from_unfold : forall g, g < pcp_total P ->
    prod_chunks_from g = prod_chunk_acts rp g (pcp_prod P g) ++ prod_chunks_from (S g).
  Proof.
    intros g Hg. unfold prod_chunks_from.
    replace (pcp_total P - g) with (S (pcp_total P - S g)) by lia.
    reflexivity.
  Qed.

  Lemma prod_chunks_from_done : prod_chunks_from (pcp_total P) = [].
  Proof. unfold prod_chunks_from; rewrite Nat.sub_diag; reflexivity. Qed.

  Lemma cons_chunks_from_unfold : forall c g, g < pcp_total P ->
    cons_chunks_from c g =
      cons_chunk_acts rp c g (has_prev_of (pcp_drain P) g) (pcp_drain P g) (pcp_cons P c g) ++
      cons_chunks_from c (S g).
  Proof.
    intros c g Hg. unfold cons_chunks_from.
    replace (pcp_total P - g) with (S (pcp_total P - S g)) by lia.
    reflexivity.
  Qed.

  Lemma cons_chunks_from_done : forall c, cons_chunks_from c (pcp_total P) = [].
  Proof. intros c; unfold cons_chunks_from; rewrite Nat.sub_diag; reflexivity. Qed.

  Lemma role_main_prod :
    role_main_acts rp P (prod_role rp) = prod_chunks_from 0 ++ role_tail_full (prod_role rp).
  Proof.
    unfold role_main_acts, prod_role, prod_chunks_from, role_tail_full.
    rewrite Nat.ltb_irrefl, Nat.sub_0_r, app_assoc. reflexivity.
  Qed.

  Lemma role_main_cons : forall c, c < pcr_n_cons rp ->
    role_main_acts rp P c = cons_chunks_from c 0 ++ role_tail_full c.
  Proof.
    intros c Hc. unfold role_main_acts, cons_chunks_from, role_tail_full.
    rewrite (proj2 (Nat.ltb_lt c (pcr_n_cons rp)) Hc), Nat.sub_0_r, app_assoc. reflexivity.
  Qed.

  (** ** Init-phase PC and invariant *)

  Definition m_tma (s : nat) : mbar_id :=
    if pcr_conv_mode rp then m_raw rp s else m_full s.

  Definition tma_slots (s : nat) : list slot_id :=
    if pcr_conv_mode rp then pcr_raw_slots rp s else pcr_stage_slots rp s.

  Definition full_writer : role_id :=
    if pcr_conv_mode rp then prod_role rp else env_role rp.

  Inductive init_pc : Type :=
  | IPre (rem : list epoch_action)
  | IMbarFull (k : nat)
  | IMbarEmpty (k : nat)
  | IMbarRaw (k : nat) (* only when [pcr_conv_mode rp = true] *)
  | IFence
  | IBar.

  Definition mbar_init_from (k : nat) : list epoch_action :=
    flat_map (fun s =>
      [ActMbarInit (pcr_init_role rp) (m_full s) (m_full_arrivals rp);
       ActMbarInit (pcr_init_role rp) (m_empty rp s) (128 * pcr_n_cons rp)] ++
      (if pcr_conv_mode rp then [ActMbarInit (pcr_init_role rp) (m_raw rp s) 1] else []))
             (seq k (pcr_R rp - k)) ++
    [ActFenceMbarInit (pcr_init_role rp)].

  Lemma mbar_init_from_0 : mbar_init_from 0 = mbar_init_acts rp.
  Proof. unfold mbar_init_from, mbar_init_acts; rewrite Nat.sub_0_r; reflexivity. Qed.

  Lemma mbar_init_from_unfold : forall k, k < pcr_R rp ->
    mbar_init_from k =
      ActMbarInit (pcr_init_role rp) (m_full k) (m_full_arrivals rp) ::
      ActMbarInit (pcr_init_role rp) (m_empty rp k) (128 * pcr_n_cons rp) ::
      ((if pcr_conv_mode rp then [ActMbarInit (pcr_init_role rp) (m_raw rp k) 1] else []) ++
       mbar_init_from (S k)).
  Proof.
    intros k Hk; unfold mbar_init_from.
    replace (pcr_R rp - k) with (S (pcr_R rp - S k)) by lia.
    cbn [seq flat_map app]. rewrite <- app_assoc. reflexivity.
  Qed.

  Lemma mbar_init_from_done : mbar_init_from (pcr_R rp) = [ActFenceMbarInit (pcr_init_role rp)].
  Proof. unfold mbar_init_from; rewrite Nat.sub_diag; reflexivity. Qed.

  Definition init_role_prog (ipc : init_pc) : list epoch_action :=
    match ipc with
    | IPre rem => rem ++ mbar_init_acts rp ++ [pc_bar0 rp] ++ role_main_acts rp P (pcr_init_role rp)
    | IMbarFull k => mbar_init_from k ++ [pc_bar0 rp] ++ role_main_acts rp P (pcr_init_role rp)
    | IMbarEmpty k =>
        ActMbarInit (pcr_init_role rp) (m_empty rp k) (128 * pcr_n_cons rp) ::
        ((if pcr_conv_mode rp then [ActMbarInit (pcr_init_role rp) (m_raw rp k) 1] else []) ++
         mbar_init_from (S k)) ++ [pc_bar0 rp] ++ role_main_acts rp P (pcr_init_role rp)
    | IMbarRaw k =>
        ActMbarInit (pcr_init_role rp) (m_raw rp k) 1 ::
        mbar_init_from (S k) ++ [pc_bar0 rp] ++ role_main_acts rp P (pcr_init_role rp)
    | IFence => ActFenceMbarInit (pcr_init_role rp) :: pc_bar0 rp :: role_main_acts rp P (pcr_init_role rp)
    | IBar => pc_bar0 rp :: role_main_acts rp P (pcr_init_role rp)
    end.

  Definition init_mbar_ok (st : epoch_state) (m arr : nat) (fenced : bool) : Prop :=
    exists mb,
      es_mbars st m = Some mb /\
      mb_init_arrivals mb = arr /\
      mb_init_role mb = pcr_init_role rp /\
      mb_fenced_init mb = fenced /\
      mb_init_vc mb (pcr_init_role rp) <= rs_vc (es_roles st (pcr_init_role rp)) (pcr_init_role rp) /\
      mb_phase mb = 0 /\ mb_arrived mb = 0 /\ mb_pending_tx mb = 0 /\
      mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\
      mb_phase_slots mb = [] /\ (forall p, mb_completed_vcs mb p = None).

  Definition init_stage_ok (st : epoch_state) (s : nat) (fenced : bool) : Prop :=
    init_mbar_ok st (m_full s) (m_full_arrivals rp) fenced /\
    init_mbar_ok st (m_empty rp s) (128 * pcr_n_cons rp) fenced /\
    (pcr_conv_mode rp = true -> init_mbar_ok st (m_raw rp s) 1 fenced).

  Definition mbar_not_in_prefix (k : nat) (m : mbar_id) : Prop :=
    forall s, s < k -> m <> m_full s /\ m <> m_empty rp s /\ (pcr_conv_mode rp = true -> m <> m_raw rp s).

  Definition init_inv (st : epoch_state) (p : role_progs) : Prop :=
    es_n_roles st = n_roles rp /\
    es_n_slots st = pcr_n_slots rp /\
    es_role_threads st = pc_threads rp /\
    es_unfenced st = [] /\
    (forall b, es_bars st b = None) /\
    (forall s, es_slots st s = empty_slot_record) /\
    (forall r, rs_wgmma_queue (es_roles st r) = [] /\
               rs_wgmma_pending_smem (es_roles st r) = [] /\
               rs_wgmma_pending_regs (es_roles st r) = [] /\
               rs_bulk_queue (es_roles st r) = [] /\
               rs_bulk_pending (es_roles st r) = []) /\
    (forall r, n_roles rp <= r -> p r = []) /\
    (forall r, r < n_roles rp -> r <> pcr_init_role rp ->
      exists rem, forallb (is_sc_r r) rem = true /\
        p r = rem ++ [pc_bar0 rp] ++ role_main_acts rp P r) /\
    exists ipc,
      p (pcr_init_role rp) = init_role_prog ipc /\
      match ipc with
      | IPre rem =>
          forallb (is_sc_r (pcr_init_role rp)) rem = true /\
          (forall m, es_mbars st m = None)
      | IMbarFull k =>
          k < pcr_R rp /\
          (forall s, s < k -> init_stage_ok st s false) /\
          (forall m, mbar_not_in_prefix k m -> es_mbars st m = None)
      | IMbarEmpty k =>
          k < pcr_R rp /\
          init_mbar_ok st (m_full k) (m_full_arrivals rp) false /\
          (forall s, s < k -> init_stage_ok st s false) /\
          (forall m, m <> m_full k -> mbar_not_in_prefix k m -> es_mbars st m = None)
      | IMbarRaw k =>
          k < pcr_R rp /\ pcr_conv_mode rp = true /\
          init_mbar_ok st (m_full k) (m_full_arrivals rp) false /\
          init_mbar_ok st (m_empty rp k) (128 * pcr_n_cons rp) false /\
          (forall s, s < k -> init_stage_ok st s false) /\
          (forall m, m <> m_full k -> m <> m_empty rp k -> mbar_not_in_prefix k m -> es_mbars st m = None)
      | IFence =>
          (forall s, s < pcr_R rp -> init_stage_ok st s false) /\
          (forall m, mbar_not_in_prefix (pcr_R rp) m -> es_mbars st m = None)
      | IBar =>
          (forall s, s < pcr_R rp -> init_stage_ok st s true) /\
          (forall m, mbar_not_in_prefix (pcr_R rp) m -> es_mbars st m = None)
      end.

  (** ** Normalized Main-phase PCs *)

  Inductive prod_conv_pc : Type :=
  | PCWaitRaw
  | PCConv (vis dr dw wr : list slot_id) (rem_sc : list epoch_action) (steps : list pc_conv_step)
  | PCFence
  | PCArrFull.

  Inductive prod_pc : Type :=
  | PPre (g : nat) (rem : list epoch_action)
  | PMid (g : nat) (rem : list epoch_action)
  | PTma (g : nat) (done_slots : list slot_id) (rem_sc : list epoch_action) (cur_s : slot_id) (rest : list (list epoch_action * slot_id))
  | PConv (g : nat) (cpc : prod_conv_pc) (* only when [pcr_conv_mode rp = true] *)
  | PPost (g : nat) (rem : list epoch_action) (* non-empty [rem] *)
  | PTailPre (rem : list epoch_action) (* only when [pcr_trailing_bar = true] *)
  | PTailPost (rem : list epoch_action).

  Inductive epi_pc : Type :=
  | EpSc (rem : list epoch_action) (* non-empty *)
  | EpVote (vs : slot_id) (gen : nat) (stg : nat) (* 0=Store, 1=Bar1, 2=Read, 3=Bar2 *)
  | EpBulkWr (done_s : list slot_id) (rem_sc : list epoch_action) (cur_s : slot_id)
             (rem_w : list (list epoch_action * slot_id)) (post_sc : list epoch_action)
  | EpBulkSync (slots : list slot_id) (stg : nat) (post_sc : list epoch_action) (* 0..5 *)
  | EpScrWr (s : slot_id) (rem_sc : list epoch_action) (rds : list (list epoch_action)) (mid_sc post_sc : list epoch_action)
  | EpScrBar1 (s : slot_id) (rds : list (list epoch_action)) (mid_sc post_sc : list epoch_action)
  | EpScrRd (s : slot_id) (cur_sc : list epoch_action) (rem_rds : list (list epoch_action)) (mid_sc post_sc : list epoch_action)
  | EpScrFence (s : slot_id) (rem_sc post_sc : list epoch_action)
  | EpScrBar2 (s : slot_id) (post_sc : list epoch_action).

  Inductive cons_pc : Type :=
  | CPre (g : nat) (rem : list epoch_action)
  | CRd (g : nat) (rem : list epoch_action)
  | CFence (g : nat)
  | CWgFence (g : nat)
  | CIss (g : nat) (rem : list epoch_action)
  | CMid (g : nat) (rem : list epoch_action) (* non-empty [rem] *)
  | CWaitPrev (g : nat)
  | CArrPrev (g : nat)
  | CWaitDrain (g : nat)
  | CArrDrain (g : nat)
  | CEpi (g : nat) (epc : epi_pc) (rest : list pc_epi_item)
  | CTailPre (rem : list epoch_action) (* only when [pcr_trailing_bar = true] *)
  | CTailPost (rem : list epoch_action).

  Definition prod_tail_start : prod_pc :=
    if pcr_trailing_bar rp
    then PTailPre (pcp_tail_pre P (prod_role rp))
    else PTailPost (pcp_tail_pre P (prod_role rp) ++ pcp_tail_post P (prod_role rp)).

  Definition prod_chunk_start (g : nat) : prod_pc :=
    if g <? pcp_total P then PPre g (ppc_pre (pcp_prod P g)) else prod_tail_start.

  Definition prod_post_pc (g : nat) (rem : list epoch_action) : prod_pc :=
    match rem with
    | [] => prod_chunk_start (S g)
    | _ :: _ => PPost g rem
    end.

  Definition prod_after_tma (g : nat) : prod_pc :=
    if pcr_conv_mode rp then PConv g PCWaitRaw else prod_post_pc g (ppc_post (pcp_prod P g)).

  Definition cons_tail_start (c : role_id) : cons_pc :=
    if pcr_trailing_bar rp
    then CTailPre (pcp_tail_pre P c)
    else CTailPost (pcp_tail_pre P c ++ pcp_tail_post P c).

  Definition cons_chunk_start (c g : nat) : cons_pc :=
    if g <? pcp_total P then CPre g (pcc_pre (pcp_cons P c g)) else cons_tail_start c.

  Definition cons_after_rd (g : nat) : cons_pc :=
    CWgFence g.

  Definition cons_after_prev (c g : nat) : cons_pc :=
    if pcp_drain P g then CWaitDrain g else cons_chunk_start c (S g).

  Definition cons_after_mid (c g : nat) : cons_pc :=
    if has_prev_of (pcp_drain P) g then CWaitPrev g else cons_after_prev c g.

  Definition cons_mid_pc (c g : nat) (rem : list epoch_action) : cons_pc :=
    match rem with
    | [] => cons_after_mid c g
    | _ :: _ => CMid g rem
    end.

  Definition cons_after_commit (c g : nat) : cons_pc :=
    if pcr_read_mode rp then CFence g else cons_mid_pc c g (pcc_mid (pcp_cons P c g)).

  Fixpoint cons_epi_items_pc (c g : nat) (items : list pc_epi_item) : cons_pc :=
    match items with
    | [] => cons_chunk_start c (S g)
    | EpiSc [] :: rest => cons_epi_items_pc c g rest
    | EpiSc (a :: rem) :: rest => CEpi g (EpSc (a :: rem)) rest
    | EpiVote vs gen :: rest => CEpi g (EpVote vs gen 0) rest
    | EpiBulk [] post_sc :: rest =>
        match post_sc with
        | [] => cons_epi_items_pc c g rest
        | _ :: _ => CEpi g (EpSc post_sc) rest
        end
    | EpiBulk ((sc, s0) :: rem_w) post_sc :: rest =>
        CEpi g (EpBulkWr [] sc s0 rem_w post_sc) rest
    | EpiScratch s pre_sc rds mid_sc post_sc :: rest =>
        CEpi g (EpScrWr s pre_sc rds mid_sc post_sc) rest
    end.

  Definition epi_pc_acts (c : role_id) (epc : epi_pc) : list epoch_action :=
    match epc with
    | EpSc rem => rem
    | EpVote vs gen 0 =>
        [ActVoteStore c vs 4 gen false; ActBarSync (cons_bar c) [c] 128;
         ActVoteRead c vs 4 gen; ActBarSync (cons_bar c) [c] 128]
    | EpVote vs gen 1 =>
        [ActBarSync (cons_bar c) [c] 128; ActVoteRead c vs 4 gen; ActBarSync (cons_bar c) [c] 128]
    | EpVote vs gen 2 =>
        [ActVoteRead c vs 4 gen; ActBarSync (cons_bar c) [c] 128]
    | EpVote _ _ _ =>
        [ActBarSync (cons_bar c) [c] 128]
    | EpBulkWr done_s rem_sc cur_s rem_w post_sc =>
        rem_sc ++ [ActGenericWrite c cur_s] ++
        flat_map (fun p => fst p ++ [ActGenericWrite c (snd p)]) rem_w ++
        [ActFenceProxyAsync c false; ActBarSync (cons_bar c) [c] 128;
         ActBulkStoreIssue c (done_s ++ cur_s :: map snd rem_w);
         ActBulkCommit c; ActBulkWait c 0; ActBarSync (cons_bar c) [c] 128] ++
        post_sc
    | EpBulkSync slots 0 post_sc =>
        [ActFenceProxyAsync c false; ActBarSync (cons_bar c) [c] 128;
         ActBulkStoreIssue c slots; ActBulkCommit c; ActBulkWait c 0; ActBarSync (cons_bar c) [c] 128] ++ post_sc
    | EpBulkSync slots 1 post_sc =>
        [ActBarSync (cons_bar c) [c] 128; ActBulkStoreIssue c slots;
         ActBulkCommit c; ActBulkWait c 0; ActBarSync (cons_bar c) [c] 128] ++ post_sc
    | EpBulkSync slots 2 post_sc =>
        [ActBulkStoreIssue c slots; ActBulkCommit c; ActBulkWait c 0; ActBarSync (cons_bar c) [c] 128] ++ post_sc
    | EpBulkSync _ 3 post_sc =>
        [ActBulkCommit c; ActBulkWait c 0; ActBarSync (cons_bar c) [c] 128] ++ post_sc
    | EpBulkSync _ 4 post_sc =>
        [ActBulkWait c 0; ActBarSync (cons_bar c) [c] 128] ++ post_sc
    | EpBulkSync _ _ post_sc =>
        [ActBarSync (cons_bar c) [c] 128] ++ post_sc
    | EpScrWr s rem_sc rds mid_sc post_sc =>
        rem_sc ++ [ActGenericWrite c s; ActBarSync (cons_bar c) [c] 128] ++
        flat_map (fun sc => sc ++ [ActGenericRead c s]) rds ++ mid_sc ++
        [ActFenceProxyAsync c false; ActBarSync (cons_bar c) [c] 128] ++ post_sc
    | EpScrBar1 s rds mid_sc post_sc =>
        [ActBarSync (cons_bar c) [c] 128] ++
        flat_map (fun sc => sc ++ [ActGenericRead c s]) rds ++ mid_sc ++
        [ActFenceProxyAsync c false; ActBarSync (cons_bar c) [c] 128] ++ post_sc
    | EpScrRd s cur_sc rem_rds mid_sc post_sc =>
        cur_sc ++ [ActGenericRead c s] ++
        flat_map (fun sc => sc ++ [ActGenericRead c s]) rem_rds ++ mid_sc ++
        [ActFenceProxyAsync c false; ActBarSync (cons_bar c) [c] 128] ++ post_sc
    | EpScrFence s rem_sc post_sc =>
        rem_sc ++ [ActFenceProxyAsync c false; ActBarSync (cons_bar c) [c] 128] ++ post_sc
    | EpScrBar2 _ post_sc =>
        [ActBarSync (cons_bar c) [c] 128] ++ post_sc
    end.

  Definition prod_conv_tail (g : nat) : list epoch_action :=
    let s := g mod pcr_R rp in let q := g / pcr_R rp in let ch := pcp_prod P g in
    (if pcr_conv_mode rp then
       [ActMbarTryWait (prod_role rp) (m_raw rp s) (Nat.odd q) false] ++
       flat_map (conv_step_acts rp) (ppc_conv ch) ++
       [ActFenceProxyAsync (prod_role rp) false; ActMbarArrive (prod_role rp) (m_full s) 1 false]
     else []) ++
    ppc_post ch ++ prod_chunks_from (S g) ++ role_tail_full (prod_role rp).

  Definition prod_pc_prog (ppc : prod_pc) : list epoch_action :=
    match ppc with
    | PPre g rem =>
        let s := g mod pcr_R rp in let q := g / pcr_R rp in let ch := pcp_prod P g in
        rem ++ [ActMbarTryWait (prod_role rp) (m_empty rp s) (negb (Nat.odd q)) true] ++
        ppc_mid ch ++ [ActMbarExpectTx (prod_role rp) (m_tma s) (length (tma_slots s)) true] ++
        flat_map (fun p => fst p ++ [ActMbarTmaIssue (prod_role rp) (m_tma s) [snd p]]) (ppc_tma ch) ++
        prod_conv_tail g
    | PMid g rem =>
        let s := g mod pcr_R rp in let ch := pcp_prod P g in
        rem ++ [ActMbarExpectTx (prod_role rp) (m_tma s) (length (tma_slots s)) true] ++
        flat_map (fun p => fst p ++ [ActMbarTmaIssue (prod_role rp) (m_tma s) [snd p]]) (ppc_tma ch) ++
        prod_conv_tail g
    | PTma g _ rem_sc cur_s rest =>
        let s := g mod pcr_R rp in
        rem_sc ++ [ActMbarTmaIssue (prod_role rp) (m_tma s) [cur_s]] ++
        flat_map (fun p => fst p ++ [ActMbarTmaIssue (prod_role rp) (m_tma s) [snd p]]) rest ++
        prod_conv_tail g
    | PConv g cpc =>
        let s := g mod pcr_R rp in let q := g / pcr_R rp in let ch := pcp_prod P g in
        (match cpc with
         | PCWaitRaw =>
             [ActMbarTryWait (prod_role rp) (m_raw rp s) (Nat.odd q) false] ++
             flat_map (conv_step_acts rp) (ppc_conv ch) ++
             [ActFenceProxyAsync (prod_role rp) false; ActMbarArrive (prod_role rp) (m_full s) 1 false]
         | PCConv _ _ _ _ rem_sc steps =>
             rem_sc ++ flat_map (conv_step_acts rp) steps ++
             [ActFenceProxyAsync (prod_role rp) false; ActMbarArrive (prod_role rp) (m_full s) 1 false]
         | PCFence =>
             [ActFenceProxyAsync (prod_role rp) false; ActMbarArrive (prod_role rp) (m_full s) 1 false]
         | PCArrFull =>
             [ActMbarArrive (prod_role rp) (m_full s) 1 false]
         end) ++ ppc_post ch ++ prod_chunks_from (S g) ++ role_tail_full (prod_role rp)
    | PPost g rem =>
        rem ++ prod_chunks_from (S g) ++ role_tail_full (prod_role rp)
    | PTailPre rem => rem ++ [pc_bar0 rp] ++ pcp_tail_post P (prod_role rp)
    | PTailPost rem => rem
    end.

  Definition cons_pc_prog (c : role_id) (cpc : cons_pc) : list epoch_action :=
    let tail_c := role_tail_full c in
    match cpc with
    | CPre g rem =>
        let s := g mod pcr_R rp in let q := g / pcr_R rp in let ch := pcp_cons P c g in
        let hp := has_prev_of (pcp_drain P) g in let dr := pcp_drain P g in
        rem ++ [ActMbarTryWait c (m_full s) (Nat.odd q) false] ++
        pcc_rd ch ++
        [ActWgmmaFence c] ++ pcc_iss ch ++ [ActWgmmaCommit c] ++
        (if pcr_read_mode rp then [ActFenceProxyAsync c false] else []) ++ pcc_mid ch ++
        (if hp then [ActWgmmaWait c 1; ActMbarArrive c (m_empty rp ((g - 1) mod pcr_R rp)) 1 false] else []) ++
        (if dr then [ActWgmmaWait c 0; ActMbarArrive c (m_empty rp s) 1 false] ++ pcc_epi_acts c ch else []) ++
        cons_chunks_from c (S g) ++ tail_c
    | CRd g rem =>
        let s := g mod pcr_R rp in let ch := pcp_cons P c g in
        let hp := has_prev_of (pcp_drain P) g in let dr := pcp_drain P g in
        rem ++
        [ActWgmmaFence c] ++ pcc_iss ch ++ [ActWgmmaCommit c] ++
        (if pcr_read_mode rp then [ActFenceProxyAsync c false] else []) ++ pcc_mid ch ++
        (if hp then [ActWgmmaWait c 1; ActMbarArrive c (m_empty rp ((g - 1) mod pcr_R rp)) 1 false] else []) ++
        (if dr then [ActWgmmaWait c 0; ActMbarArrive c (m_empty rp s) 1 false] ++ pcc_epi_acts c ch else []) ++
        cons_chunks_from c (S g) ++ tail_c
    | CFence g =>
        let s := g mod pcr_R rp in let ch := pcp_cons P c g in
        let hp := has_prev_of (pcp_drain P) g in let dr := pcp_drain P g in
        ActFenceProxyAsync c false :: pcc_mid ch ++
        (if hp then [ActWgmmaWait c 1; ActMbarArrive c (m_empty rp ((g - 1) mod pcr_R rp)) 1 false] else []) ++
        (if dr then [ActWgmmaWait c 0; ActMbarArrive c (m_empty rp s) 1 false] ++ pcc_epi_acts c ch else []) ++
        cons_chunks_from c (S g) ++ tail_c
    | CWgFence g =>
        let s := g mod pcr_R rp in let ch := pcp_cons P c g in
        let hp := has_prev_of (pcp_drain P) g in let dr := pcp_drain P g in
        ActWgmmaFence c :: pcc_iss ch ++ [ActWgmmaCommit c] ++
        (if pcr_read_mode rp then [ActFenceProxyAsync c false] else []) ++ pcc_mid ch ++
        (if hp then [ActWgmmaWait c 1; ActMbarArrive c (m_empty rp ((g - 1) mod pcr_R rp)) 1 false] else []) ++
        (if dr then [ActWgmmaWait c 0; ActMbarArrive c (m_empty rp s) 1 false] ++ pcc_epi_acts c ch else []) ++
        cons_chunks_from c (S g) ++ tail_c
    | CIss g rem =>
        let s := g mod pcr_R rp in let ch := pcp_cons P c g in
        let hp := has_prev_of (pcp_drain P) g in let dr := pcp_drain P g in
        rem ++ [ActWgmmaCommit c] ++
        (if pcr_read_mode rp then [ActFenceProxyAsync c false] else []) ++ pcc_mid ch ++
        (if hp then [ActWgmmaWait c 1; ActMbarArrive c (m_empty rp ((g - 1) mod pcr_R rp)) 1 false] else []) ++
        (if dr then [ActWgmmaWait c 0; ActMbarArrive c (m_empty rp s) 1 false] ++ pcc_epi_acts c ch else []) ++
        cons_chunks_from c (S g) ++ tail_c
    | CMid g rem =>
        let s := g mod pcr_R rp in let ch := pcp_cons P c g in
        let hp := has_prev_of (pcp_drain P) g in let dr := pcp_drain P g in
        rem ++
        (if hp then [ActWgmmaWait c 1; ActMbarArrive c (m_empty rp ((g - 1) mod pcr_R rp)) 1 false] else []) ++
        (if dr then [ActWgmmaWait c 0; ActMbarArrive c (m_empty rp s) 1 false] ++ pcc_epi_acts c ch else []) ++
        cons_chunks_from c (S g) ++ tail_c
    | CWaitPrev g =>
        let s := g mod pcr_R rp in let ch := pcp_cons P c g in let dr := pcp_drain P g in
        ActWgmmaWait c 1 :: ActMbarArrive c (m_empty rp ((g - 1) mod pcr_R rp)) 1 false ::
        (if dr then [ActWgmmaWait c 0; ActMbarArrive c (m_empty rp s) 1 false] ++ pcc_epi_acts c ch else []) ++
        cons_chunks_from c (S g) ++ tail_c
    | CArrPrev g =>
        let s := g mod pcr_R rp in let ch := pcp_cons P c g in let dr := pcp_drain P g in
        ActMbarArrive c (m_empty rp ((g - 1) mod pcr_R rp)) 1 false ::
        (if dr then [ActWgmmaWait c 0; ActMbarArrive c (m_empty rp s) 1 false] ++ pcc_epi_acts c ch else []) ++
        cons_chunks_from c (S g) ++ tail_c
    | CWaitDrain g =>
        let s := g mod pcr_R rp in let ch := pcp_cons P c g in
        ActWgmmaWait c 0 :: ActMbarArrive c (m_empty rp s) 1 false ::
        pcc_epi_acts c ch ++ cons_chunks_from c (S g) ++ tail_c
    | CArrDrain g =>
        let s := g mod pcr_R rp in let ch := pcp_cons P c g in
        ActMbarArrive c (m_empty rp s) 1 false ::
        pcc_epi_acts c ch ++ cons_chunks_from c (S g) ++ tail_c
    | CEpi g epc rest =>
        epi_pc_acts c epc ++ flat_map (epi_item_acts c) rest ++ cons_chunks_from c (S g) ++ tail_c
    | CTailPre rem => rem ++ [pc_bar0 rp] ++ pcp_tail_post P c
    | CTailPost rem => rem
    end.

  (** ** Revolution counters *)

  Definition p_start_of (ppc : prod_pc) (s : nat) : nat :=
    match ppc with
    | PPre g _ => rev_of (pcr_R rp) g s
    | PMid g _ | PTma g _ _ _ _ | PConv g _ | PPost g _ => rev_of (pcr_R rp) (S g) s
    | PTailPre _ | PTailPost _ => rev_of (pcr_R rp) (pcp_total P) s
    end.

  Definition p_exp_of (ppc : prod_pc) (s : nat) : nat :=
    match ppc with
    | PPre g _ | PMid g _ => rev_of (pcr_R rp) g s
    | PTma g _ _ _ _ | PConv g _ | PPost g _ => rev_of (pcr_R rp) (S g) s
    | PTailPre _ | PTailPost _ => rev_of (pcr_R rp) (pcp_total P) s
    end.

  Definition p_raw_pass_of (ppc : prod_pc) (s : nat) : nat :=
    if pcr_conv_mode rp then
      match ppc with
      | PPre g _ | PMid g _ | PTma g _ _ _ _ | PConv g PCWaitRaw => rev_of (pcr_R rp) g s
      | PConv g (PCConv _ _ _ _ _ _) | PConv g PCFence | PConv g PCArrFull | PPost g _ => rev_of (pcr_R rp) (S g) s
      | PTailPre _ | PTailPost _ => rev_of (pcr_R rp) (pcp_total P) s
      end
    else p_exp_of ppc s.

  Definition p_full_of (ppc : prod_pc) (s : nat) : nat :=
    if pcr_conv_mode rp then
      match ppc with
      | PPre g _ | PMid g _ | PTma g _ _ _ _ | PConv g _ => rev_of (pcr_R rp) g s
      | PPost g _ => rev_of (pcr_R rp) (S g) s
      | PTailPre _ | PTailPost _ => rev_of (pcr_R rp) (pcp_total P) s
      end
    else p_exp_of ppc s.

  Definition c_pass_of (cpc : cons_pc) (s : nat) : nat :=
    match cpc with
    | CPre g _ => rev_of (pcr_R rp) g s
    | CRd g _ | CFence g | CWgFence g | CIss g _ | CMid g _
    | CWaitPrev g | CArrPrev g | CWaitDrain g | CArrDrain g | CEpi g _ _ =>
        rev_of (pcr_R rp) (S g) s
    | CTailPre _ | CTailPost _ => rev_of (pcr_R rp) (pcp_total P) s
    end.

  Definition c_arr_of (cpc : cons_pc) (s : nat) : nat :=
    match cpc with
    | CPre g _ | CRd g _ | CFence g | CWgFence g | CIss g _ | CMid g _ =>
        if has_prev_of (pcp_drain P) g then rev_of (pcr_R rp) (g - 1) s else rev_of (pcr_R rp) g s
    | CWaitPrev g | CArrPrev g => rev_of (pcr_R rp) (g - 1) s
    | CWaitDrain g | CArrDrain g => rev_of (pcr_R rp) g s
    | CEpi g _ _ => rev_of (pcr_R rp) (S g) s
    | CTailPre _ | CTailPost _ => rev_of (pcr_R rp) (pcp_total P) s
    end.

  Definition prod_pc_wf (ppc : prod_pc) : Prop :=
    match ppc with
    | PPre g rem | PMid g rem =>
        g < pcp_total P /\ forallb (is_sc_r (prod_role rp)) rem = true
    | PTma g done_s rem_sc cur_s rest =>
        g < pcp_total P /\
        forallb (is_sc_r (prod_role rp)) rem_sc = true /\
        Forall (fun p => forallb (is_sc_r (prod_role rp)) (fst p) = true) rest /\
        done_s ++ cur_s :: map snd rest = tma_slots (g mod pcr_R rp)
    | PConv g cpc =>
        g < pcp_total P /\ pcr_conv_mode rp = true /\
        match cpc with
        | PCWaitRaw => True
        | PCConv vis dr dw wr rem_sc steps =>
            forallb (is_sc_r (prod_role rp)) rem_sc = true /\
            (rem_sc = [] -> match steps with ConvSc _ :: _ => False | _ => True end) /\
            conv_steps_ok rp (g mod pcr_R rp) vis dr dw wr steps /\
            Forall (fun x => In x (pcr_stage_slots rp (g mod pcr_R rp))) vis /\
            Forall (fun x => In x (pcr_stage_slots rp (g mod pcr_R rp))) dr /\
            Forall (fun x => In x (pcr_stage_slots rp (g mod pcr_R rp))) dw /\
            Forall (fun x => In x (pcr_stage_slots rp (g mod pcr_R rp))) wr /\
            Forall (fun x => In x wr) dw
        | PCFence | PCArrFull => True
        end
    | PPost g rem =>
        g < pcp_total P /\ rem <> [] /\ forallb (is_sc_r (prod_role rp)) rem = true
    | PTailPre rem => pcr_trailing_bar rp = true /\ forallb (is_sc_r (prod_role rp)) rem = true
    | PTailPost rem => forallb (is_sc_r (prod_role rp)) rem = true
    end.

  Definition prod_is_tail_post (ppc : prod_pc) : bool :=
    match ppc with PTailPost _ => pcr_trailing_bar rp | _ => false end.

  Definition cons_is_tail_post (cpc : cons_pc) : bool :=
    match cpc with CTailPost _ => pcr_trailing_bar rp | _ => false end.

  Definition epi_pc_wf (c : role_id) (epc : epi_pc) : Prop :=
    match epc with
    | EpSc rem => rem <> [] /\ forallb (is_sc_r c) rem = true
    | EpVote vs _ stg => pcr_vote_slot rp c = Some vs /\ stg <= 3
    | EpBulkWr done_s rem_sc cur_s rem_w post_sc =>
        NoDup (done_s ++ cur_s :: map snd rem_w) /\
        Forall (fun x => In x (pcr_bulk_slots rp c)) (done_s ++ cur_s :: map snd rem_w) /\
        forallb (is_sc_r c) rem_sc = true /\
        Forall (fun p => forallb (is_sc_r c) (fst p) = true) rem_w /\
        forallb (is_sc_r c) post_sc = true
    | EpBulkSync slots stg post_sc =>
        slots <> [] /\ NoDup slots /\
        Forall (fun x => In x (pcr_bulk_slots rp c)) slots /\
        stg <= 5 /\ forallb (is_sc_r c) post_sc = true
    | EpScrWr s rem_sc rds mid_sc post_sc =>
        In s (pcr_bulk_slots rp c) /\
        forallb (is_sc_r c) rem_sc = true /\
        Forall (fun sc => forallb (is_sc_r c) sc = true) rds /\
        forallb (is_sc_r c) mid_sc = true /\
        forallb (is_sc_r c) post_sc = true
    | EpScrBar1 s rds mid_sc post_sc =>
        In s (pcr_bulk_slots rp c) /\
        Forall (fun sc => forallb (is_sc_r c) sc = true) rds /\
        forallb (is_sc_r c) mid_sc = true /\
        forallb (is_sc_r c) post_sc = true
    | EpScrRd s cur_sc rem_rds mid_sc post_sc =>
        In s (pcr_bulk_slots rp c) /\
        forallb (is_sc_r c) cur_sc = true /\
        Forall (fun sc => forallb (is_sc_r c) sc = true) rem_rds /\
        forallb (is_sc_r c) mid_sc = true /\
        forallb (is_sc_r c) post_sc = true
    | EpScrFence s rem_sc post_sc =>
        In s (pcr_bulk_slots rp c) /\
        forallb (is_sc_r c) rem_sc = true /\
        forallb (is_sc_r c) post_sc = true
    | EpScrBar2 s post_sc =>
        In s (pcr_bulk_slots rp c) /\
        forallb (is_sc_r c) post_sc = true
    end.

  Definition epi_pc_has_vote (epc : epi_pc) : bool :=
    match epc with EpVote _ _ _ => true | _ => false end.

  Definition cons_pc_wf (c : role_id) (cpc : cons_pc) : Prop :=
    match cpc with
    | CPre g rem =>
        g < pcp_total P /\
        forallb (if has_prev_of (pcp_drain P) g then is_scx_r (pcr_AR rp) c else is_sc_r c) rem = true
    | CRd g rem =>
        g < pcp_total P /\
        forallb (if pcr_read_mode rp then is_rd_r rp c (g mod pcr_R rp) else is_scx_r (pcr_AR rp) c) rem = true
    | CFence g => g < pcp_total P /\ pcr_read_mode rp = true
    | CWgFence g => g < pcp_total P
    | CIss g rem => g < pcp_total P /\ forallb (is_iss_r rp c (g mod pcr_R rp)) rem = true
    | CMid g rem => g < pcp_total P /\ rem <> [] /\ forallb (is_scx_r (pcr_AR rp) c) rem = true
    | CWaitPrev g | CArrPrev g => g < pcp_total P /\ has_prev_of (pcp_drain P) g = true
    | CWaitDrain g | CArrDrain g => g < pcp_total P /\ pcp_drain P g = true
    | CEpi g epc rest =>
        g < pcp_total P /\ pcp_drain P g = true /\
        epi_pc_wf c epc /\ Forall (epi_item_ok rp c) rest /\
        (if epi_pc_has_vote epc then epi_vote_count rest = 0 else epi_vote_count rest <= 1) /\
        (forall vs gen, epc = EpVote vs gen 0 -> In (EpiVote vs gen) (pcc_epi (pcp_cons P c g))) /\
        (forall vs gen, In (EpiVote vs gen) rest -> In (EpiVote vs gen) (pcc_epi (pcp_cons P c g)))
    | CTailPre rem => pcr_trailing_bar rp = true /\ forallb (is_sc_r c) rem = true
    | CTailPost rem => forallb (is_sc_r c) rem = true
    end.

  (** ** Helper lemmas on normalized PC constructors *)

  Lemma prod_chunk_start_prog : forall g, g <= pcp_total P ->
    prod_pc_prog (prod_chunk_start g) = prod_chunks_from g ++ role_tail_full (prod_role rp).
  Proof.
    intros g Hg. unfold prod_chunk_start, prod_tail_start.
    destruct (Nat.ltb_spec g (pcp_total P)) as [Hlt|Hge].
    - rewrite prod_chunks_from_unfold by exact Hlt. cbn [prod_pc_prog].
      unfold prod_chunk_acts, prod_conv_tail, m_tma, tma_slots; rewrite !app_assoc; reflexivity.
    - replace g with (pcp_total P) by lia. rewrite prod_chunks_from_done. cbn [app].
      unfold role_tail_full. destruct (pcr_trailing_bar rp); cbn [prod_pc_prog app]; reflexivity.
  Qed.

  Lemma prod_chunk_start_wf : forall g, g <= pcp_total P -> prod_pc_wf (prod_chunk_start g).
  Proof.
    intros g Hg. unfold prod_chunk_start, prod_tail_start.
    destruct (Nat.ltb_spec g (pcp_total P)) as [Hlt|Hge].
    - destruct Hpok as (_ & _ & Hpr & _). destruct (Hpr g Hlt) as [Hpre _]. split; assumption.
    - destruct Hpok as (_ & _ & _ & _ & _ & Ht1 & Ht2).
      assert (Hpr : prod_role rp < n_roles rp) by (unfold prod_role, n_roles; lia).
      destruct (pcr_trailing_bar rp) eqn:Etb; cbn [prod_pc_wf].
      + split; [exact Etb|apply Ht1; exact Hpr].
      + rewrite forallb_app, Ht1, Ht2 by exact Hpr; reflexivity.
  Qed.

  Lemma prod_chunk_start_counters : forall g s, g <= pcp_total P ->
    p_start_of (prod_chunk_start g) s = rev_of (pcr_R rp) g s /\
    p_exp_of (prod_chunk_start g) s = rev_of (pcr_R rp) g s /\
    p_raw_pass_of (prod_chunk_start g) s = rev_of (pcr_R rp) g s /\
    p_full_of (prod_chunk_start g) s = rev_of (pcr_R rp) g s /\
    prod_is_tail_post (prod_chunk_start g) = false.
  Proof.
    intros g s Hg. unfold prod_chunk_start, prod_tail_start, p_raw_pass_of, p_full_of.
    destruct (Nat.ltb_spec g (pcp_total P)) as [Hlt|Hge].
    - destruct (pcr_conv_mode rp); repeat split.
    - replace g with (pcp_total P) by lia.
      destruct (pcr_trailing_bar rp) eqn:Etb; destruct (pcr_conv_mode rp); cbn; repeat split; assumption.
  Qed.

  Lemma cons_chunk_start_prog : forall c g, c < pcr_n_cons rp -> g <= pcp_total P ->
    cons_pc_prog c (cons_chunk_start c g) = cons_chunks_from c g ++ role_tail_full c.
  Proof.
    intros c g Hc Hg. unfold cons_chunk_start, cons_tail_start.
    destruct (Nat.ltb_spec g (pcp_total P)) as [Hlt|Hge].
    - rewrite cons_chunks_from_unfold by exact Hlt. cbn [cons_pc_prog].
      unfold cons_chunk_acts; rewrite !app_assoc; reflexivity.
    - replace g with (pcp_total P) by lia. rewrite cons_chunks_from_done. cbn [app].
      unfold role_tail_full. destruct (pcr_trailing_bar rp); cbn [cons_pc_prog app]; reflexivity.
  Qed.

  Lemma cons_chunk_start_wf : forall c g, c < pcr_n_cons rp -> g <= pcp_total P -> cons_pc_wf c (cons_chunk_start c g).
  Proof.
    intros c g Hc Hg. unfold cons_chunk_start, cons_tail_start.
    destruct (Nat.ltb_spec g (pcp_total P)) as [Hlt|Hge].
    - destruct Hpok as (_ & _ & _ & Hco & _). destruct (Hco c g Hc Hlt) as [Hpre _]. split; assumption.
    - destruct Hpok as (_ & _ & _ & _ & _ & Ht1 & Ht2).
      assert (Hcr : c < n_roles rp) by (unfold n_roles; lia).
      destruct (pcr_trailing_bar rp) eqn:Etb; cbn [cons_pc_wf].
      + split; [exact Etb|apply Ht1; exact Hcr].
      + rewrite forallb_app, Ht1, Ht2 by exact Hcr; reflexivity.
  Qed.

  Lemma cons_chunk_start_counters : forall c g s, g <= pcp_total P ->
    c_pass_of (cons_chunk_start c g) s = rev_of (pcr_R rp) g s /\
    c_arr_of (cons_chunk_start c g) s =
      (if (g <? pcp_total P) && has_prev_of (pcp_drain P) g then rev_of (pcr_R rp) (g - 1) s else rev_of (pcr_R rp) g s) /\
    cons_is_tail_post (cons_chunk_start c g) = false.
  Proof.
    intros c g s Hg. unfold cons_chunk_start, cons_tail_start.
    destruct (Nat.ltb_spec g (pcp_total P)) as [Hlt|Hge]; [cbn; repeat split|].
    replace g with (pcp_total P) by lia.
    destruct (pcr_trailing_bar rp) eqn:Etb; cbn; repeat split; assumption.
  Qed.

  (** ** Consumer arrival count *)

  Fixpoint count_cons_arr (cpcs : role_id -> cons_pc) (s ph k : nat) : nat :=
    match k with
    | 0 => 0
    | S k' => count_cons_arr cpcs s ph k' + (if ph <? c_arr_of (cpcs k') s then 1 else 0)
    end.

  Lemma count_cons_arr_le : forall cpcs s ph k, count_cons_arr cpcs s ph k <= k.
  Proof. induction k as [|k IH]; cbn [count_cons_arr]; [lia|destruct (ph <? c_arr_of (cpcs k) s); lia]. Qed.

  Lemma count_cons_arr_zero : forall cpcs s ph k,
    (forall c, c < k -> c_arr_of (cpcs c) s <= ph) -> count_cons_arr cpcs s ph k = 0.
  Proof.
    induction k as [|k IH]; intros H; cbn [count_cons_arr]; [reflexivity|].
    rewrite IH by (intros c Hc; apply H; lia).
    destruct (Nat.ltb_spec ph (c_arr_of (cpcs k) s)); [pose proof (H k ltac:(lia)); lia|reflexivity].
  Qed.

  Lemma count_cons_arr_full_iff : forall cpcs s ph k,
    count_cons_arr cpcs s ph k = k <-> (forall c, c < k -> ph < c_arr_of (cpcs c) s).
  Proof.
    induction k as [|k IH]; cbn [count_cons_arr].
    - split; [intros _ c Hc; lia|intros _; reflexivity].
    - pose proof (count_cons_arr_le cpcs s ph k).
      destruct (Nat.ltb_spec ph (c_arr_of (cpcs k) s)); split; intro Hx.
      + intros c Hc. destruct (Nat.eq_dec c k) as [->|Hne]; [lia|apply (proj1 IH); lia].
      + assert (He : count_cons_arr cpcs s ph k = k) by (apply (proj2 IH); intros c Hc; apply Hx; lia). lia.
      + lia.
      + pose proof (Hx k ltac:(lia)); lia.
  Qed.

  Lemma count_cons_arr_lt_if : forall cpcs s ph k c,
    c < k -> c_arr_of (cpcs c) s <= ph -> count_cons_arr cpcs s ph k < k.
  Proof.
    intros cpcs s ph k c Hc Hle.
    pose proof (count_cons_arr_le cpcs s ph k).
    destruct (Nat.eq_dec (count_cons_arr cpcs s ph k) k) as [Heq|]; [|lia].
    apply (proj1 (count_cons_arr_full_iff cpcs s ph k) Heq) in Hc. lia.
  Qed.

  Lemma count_cons_arr_ext : forall cpcs1 cpcs2 s ph k,
    (forall c, c < k -> c_arr_of (cpcs1 c) s = c_arr_of (cpcs2 c) s) ->
    count_cons_arr cpcs1 s ph k = count_cons_arr cpcs2 s ph k.
  Proof.
    induction k as [|k IH]; intros H; cbn [count_cons_arr]; [reflexivity|].
    rewrite IH, H by (intros; try apply H; lia); reflexivity.
  Qed.

  Lemma count_cons_arr_inc : forall cpcs1 cpcs2 s ph k c0,
    c0 < k ->
    c_arr_of (cpcs1 c0) s = ph ->
    c_arr_of (cpcs2 c0) s = S ph ->
    (forall c, c < k -> c <> c0 -> c_arr_of (cpcs2 c) s = c_arr_of (cpcs1 c) s) ->
    count_cons_arr cpcs2 s ph k = S (count_cons_arr cpcs1 s ph k).
  Proof.
    induction k as [|k IH]; intros c0 Hc0 H1 H2 Hoth; [lia|cbn [count_cons_arr]].
    destruct (Nat.eq_dec c0 k) as [->|Hne].
    - rewrite (count_cons_arr_ext cpcs2 cpcs1 s ph k) by (intros c Hc; apply Hoth; lia).
      rewrite H1, H2, Nat.ltb_irrefl.
      rewrite (proj2 (Nat.ltb_lt ph (S ph)) ltac:(lia)). lia.
    - rewrite (IH c0 ltac:(lia) H1 H2 ltac:(intros c Hc Hn; apply Hoth; lia)).
      rewrite (Hoth k ltac:(lia) ltac:(lia)). lia.
  Qed.

  (** ** Consumer WGMMA queue and unfenced-read invariants *)

  Definition cons_queue_ok (st : epoch_state) (c : role_id) (cpc : cons_pc) : Prop :=
    let rs := es_roles st c in
    match cpc with
    | CPre g _ | CRd g _ | CWgFence g =>
        rs_wgmma_pending_smem rs = [] /\
        rs_wgmma_pending_regs rs = [] /\
        (if has_prev_of (pcp_drain P) g then
           exists grp, rs_wgmma_queue rs = [grp] /\
             Forall (fun x => In x (pcr_stage_slots rp ((g - 1) mod pcr_R rp))) (wg_smem_slots grp) /\
             Forall (fun rg => In rg (pcr_AR rp)) (wg_regs grp)
         else rs_wgmma_queue rs = [])
    | CIss g _ =>
        Forall (fun x => In x (pcr_stage_slots rp (g mod pcr_R rp))) (rs_wgmma_pending_smem rs) /\
        Forall (fun rg => In rg (pcr_AR rp)) (rs_wgmma_pending_regs rs) /\
        Forall (fun rg => ~ In rg (pcr_AR rp)) (rs_wgmma_touched_regs rs) /\
        (if has_prev_of (pcp_drain P) g then
           exists grp, rs_wgmma_queue rs = [grp] /\
             Forall (fun x => In x (pcr_stage_slots rp ((g - 1) mod pcr_R rp))) (wg_smem_slots grp) /\
             Forall (fun rg => In rg (pcr_AR rp)) (wg_regs grp)
         else rs_wgmma_queue rs = [])
    | CFence g | CMid g _ =>
        rs_wgmma_pending_smem rs = [] /\
        rs_wgmma_pending_regs rs = [] /\
        (if has_prev_of (pcp_drain P) g then
           exists grp0 grp1, rs_wgmma_queue rs = [grp0; grp1] /\
             Forall (fun x => In x (pcr_stage_slots rp ((g - 1) mod pcr_R rp))) (wg_smem_slots grp0) /\
             Forall (fun rg => In rg (pcr_AR rp)) (wg_regs grp0) /\
             Forall (fun x => In x (pcr_stage_slots rp (g mod pcr_R rp))) (wg_smem_slots grp1) /\
             Forall (fun rg => In rg (pcr_AR rp)) (wg_regs grp1)
         else
           exists grp1, rs_wgmma_queue rs = [grp1] /\
             Forall (fun x => In x (pcr_stage_slots rp (g mod pcr_R rp))) (wg_smem_slots grp1) /\
             Forall (fun rg => In rg (pcr_AR rp)) (wg_regs grp1))
    | CWaitPrev g =>
        rs_wgmma_pending_smem rs = [] /\
        rs_wgmma_pending_regs rs = [] /\
        exists grp0 grp1, rs_wgmma_queue rs = [grp0; grp1] /\
          Forall (fun x => In x (pcr_stage_slots rp ((g - 1) mod pcr_R rp))) (wg_smem_slots grp0) /\
          Forall (fun rg => In rg (pcr_AR rp)) (wg_regs grp0) /\
          Forall (fun x => In x (pcr_stage_slots rp (g mod pcr_R rp))) (wg_smem_slots grp1) /\
          Forall (fun rg => In rg (pcr_AR rp)) (wg_regs grp1)
    | CArrPrev g | CWaitDrain g =>
        rs_wgmma_pending_smem rs = [] /\
        rs_wgmma_pending_regs rs = [] /\
        exists grp1, rs_wgmma_queue rs = [grp1] /\
          Forall (fun x => In x (pcr_stage_slots rp (g mod pcr_R rp))) (wg_smem_slots grp1) /\
          Forall (fun rg => In rg (pcr_AR rp)) (wg_regs grp1)
    | CArrDrain _ | CEpi _ _ _ | CTailPre _ | CTailPost _ =>
        rs_wgmma_pending_smem rs = [] /\
        rs_wgmma_pending_regs rs = [] /\
        rs_wgmma_queue rs = []
    end.

  Definition cons_unfenced_ok (st : epoch_state) (c : role_id) (cpc : cons_pc) : Prop :=
    forall x, In (c, x) (es_unfenced st) ->
      match cpc with
      | CRd g _ | CWgFence g | CIss g _ | CFence g =>
          pcr_read_mode rp = true /\ In x (pcr_stage_slots rp (g mod pcr_R rp))
      | CEpi _ (EpScrRd s _ _ _ _) _ | CEpi _ (EpScrFence s _ _) _ =>
          x = s /\ forall s0, s0 < pcr_R rp -> ~ In x (pcr_stage_slots rp s0)
      | _ => False
      end.

  (** ** Consumer-private epilogue invariants (vote slot, bulk store slots, private barrier) *)

  Definition epi_has_vote_item (it : pc_epi_item) : bool :=
    match it with EpiVote _ _ => true | _ => false end.

  Definition c_vote_next_g (cpc : cons_pc) : nat :=
    match cpc with
    | CPre g _ | CRd g _ | CFence g | CWgFence g | CIss g _ | CMid g _
    | CWaitPrev g | CArrPrev g | CWaitDrain g | CArrDrain g => g
    | CEpi g (EpVote _ _ 0) _ => g
    | CEpi g (EpVote _ _ _) _ => S g
    | CEpi g _ rest => if existsb epi_has_vote_item rest then g else S g
    | CTailPre _ | CTailPost _ => pcp_total P
    end.

  Definition cons_vote_idle (st : epoch_state) (c : role_id) (vs : slot_id) (next_g : nat) : Prop :=
    sl_writer (es_slots st vs) = None /\ sl_readers (es_slots st vs) = [] /\ sl_proxy (es_slots st vs) = VisNone /\
    match sl_owner (es_slots st vs) with
    | OwnerNone => True
    | OwnerFlag fb =>
        fb_role fb = c /\
        (forall g' gen', next_g <= g' -> g' < pcp_total P -> In (EpiVote vs gen') (pcc_epi (pcp_cons P c g')) -> fb_gen fb < gen') /\
        forallb (fun '(rr, k) => (rr =? c) && (k <=? length (es_syncs st)) && synced_since (es_syncs st) k rr c) (fb_readers fb) = true
    | _ => False
    end.

  Definition cons_vote_ok (st : epoch_state) (c : role_id) (cpc : cons_pc) : Prop :=
    match pcr_vote_slot rp c with
    | None => True
    | Some vs =>
        match cpc with
        | CEpi g (EpVote vs0 gen 1) _ =>
            vs0 = vs /\
            sl_writer (es_slots st vs) = None /\ sl_readers (es_slots st vs) = [] /\ sl_proxy (es_slots st vs) = VisNone /\
            exists fb, sl_owner (es_slots st vs) = OwnerFlag fb /\
              fb_role fb = c /\ fb_gen fb = gen /\ fb_stamp fb <= length (es_syncs st) /\
              (forall g' gen', S g <= g' -> g' < pcp_total P -> In (EpiVote vs gen') (pcc_epi (pcp_cons P c g')) -> gen < gen') /\
              forallb (fun '(rr, k) => (rr =? c) && (k <=? length (es_syncs st))) (fb_readers fb) = true
        | CEpi g (EpVote vs0 gen 2) _ =>
            vs0 = vs /\
            sl_writer (es_slots st vs) = None /\ sl_readers (es_slots st vs) = [] /\ sl_proxy (es_slots st vs) = VisNone /\
            exists fb, sl_owner (es_slots st vs) = OwnerFlag fb /\
              fb_role fb = c /\ fb_gen fb = gen /\ fb_stamp fb <= length (es_syncs st) /\
              synced_since (es_syncs st) (fb_stamp fb) c c = true /\
              (forall g' gen', S g <= g' -> g' < pcp_total P -> In (EpiVote vs gen') (pcc_epi (pcp_cons P c g')) -> gen < gen') /\
              forallb (fun '(rr, k) => (rr =? c) && (k <=? length (es_syncs st))) (fb_readers fb) = true
        | CEpi g (EpVote vs0 gen 3) _ =>
            vs0 = vs /\
            sl_writer (es_slots st vs) = None /\ sl_readers (es_slots st vs) = [] /\ sl_proxy (es_slots st vs) = VisNone /\
            exists fb, sl_owner (es_slots st vs) = OwnerFlag fb /\
              fb_role fb = c /\ fb_gen fb = gen /\
              (forall g' gen', S g <= g' -> g' < pcp_total P -> In (EpiVote vs gen') (pcc_epi (pcp_cons P c g')) -> gen < gen') /\
              forallb (fun '(rr, k) => (rr =? c) && (k <=? length (es_syncs st))) (fb_readers fb) = true
        | _ => cons_vote_idle st c vs (c_vote_next_g cpc)
        end
    end.

  Definition bulk_slot_idle (st : epoch_state) (c : role_id) (x : slot_id) : Prop :=
    sl_owner (es_slots st x) = OwnerNone /\ sl_proxy (es_slots st x) <> VisGeneric /\
    (match sl_writer (es_slots st x) with None => True | Some (wr, we) => wr = c /\ we <= rs_vc (es_roles st c) c end) /\
    (forall rr re, In (rr, re) (sl_readers (es_slots st x)) -> rr = c /\ re <= rs_vc (es_roles st c) c).

  Definition bulk_slot_written (st : epoch_state) (c : role_id) (x : slot_id) (px : proxy_vis) (own : async_owner) : Prop :=
    sl_owner (es_slots st x) = own /\ sl_proxy (es_slots st x) = px /\
    (exists we, sl_writer (es_slots st x) = Some (c, we) /\ we <= rs_vc (es_roles st c) c) /\
    sl_readers (es_slots st x) = [].

  Definition bulk_slot_scratch_rd (st : epoch_state) (c : role_id) (x : slot_id) : Prop :=
    sl_owner (es_slots st x) = OwnerNone /\ sl_proxy (es_slots st x) = VisGeneric /\
    (exists we, sl_writer (es_slots st x) = Some (c, we) /\ we <= rs_vc (es_roles st c) c) /\
    (forall rr re, In (rr, re) (sl_readers (es_slots st x)) -> rr = c /\ re <= rs_vc (es_roles st c) c).

  Definition cons_bulk_ok (st : epoch_state) (c : role_id) (cpc : cons_pc) : Prop :=
    match cpc with
    | CEpi _ (EpBulkWr done_s _ _ _ _) _ =>
        rs_bulk_queue (es_roles st c) = [] /\ rs_bulk_pending (es_roles st c) = [] /\
        (forall x, In x (pcr_bulk_slots rp c) ->
          if nat_in_list x done_s then bulk_slot_written st c x VisGeneric OwnerNone
          else bulk_slot_idle st c x)
    | CEpi _ (EpBulkSync slots 0 _) _ =>
        rs_bulk_queue (es_roles st c) = [] /\ rs_bulk_pending (es_roles st c) = [] /\
        (forall x, In x (pcr_bulk_slots rp c) ->
          if nat_in_list x slots then bulk_slot_written st c x VisGeneric OwnerNone
          else bulk_slot_idle st c x)
    | CEpi _ (EpBulkSync slots 1 _) _ | CEpi _ (EpBulkSync slots 2 _) _ =>
        rs_bulk_queue (es_roles st c) = [] /\ rs_bulk_pending (es_roles st c) = [] /\
        (forall x, In x (pcr_bulk_slots rp c) ->
          if nat_in_list x slots then bulk_slot_written st c x VisBoth OwnerNone
          else bulk_slot_idle st c x)
    | CEpi _ (EpBulkSync slots 3 _) _ =>
        rs_bulk_queue (es_roles st c) = [] /\ rs_bulk_pending (es_roles st c) = slots /\
        (forall x, In x (pcr_bulk_slots rp c) ->
          if nat_in_list x slots then bulk_slot_written st c x VisBoth (OwnerBulkStore c)
          else bulk_slot_idle st c x)
    | CEpi _ (EpBulkSync slots 4 _) _ =>
        rs_bulk_queue (es_roles st c) = [slots] /\ rs_bulk_pending (es_roles st c) = [] /\
        (forall x, In x (pcr_bulk_slots rp c) ->
          if nat_in_list x slots then bulk_slot_written st c x VisBoth (OwnerBulkStore c)
          else bulk_slot_idle st c x)
    | CEpi _ (EpScrBar1 s _ _ _) _ =>
        rs_bulk_queue (es_roles st c) = [] /\ rs_bulk_pending (es_roles st c) = [] /\
        (forall x, In x (pcr_bulk_slots rp c) ->
          if x =? s then bulk_slot_written st c x VisGeneric OwnerNone
          else bulk_slot_idle st c x)
    | CEpi _ (EpScrRd s _ _ _ _) _ | CEpi _ (EpScrFence s _ _) _ =>
        rs_bulk_queue (es_roles st c) = [] /\ rs_bulk_pending (es_roles st c) = [] /\
        (forall x, In x (pcr_bulk_slots rp c) ->
          if x =? s then bulk_slot_scratch_rd st c x
          else bulk_slot_idle st c x)
    | _ =>
        rs_bulk_queue (es_roles st c) = [] /\ rs_bulk_pending (es_roles st c) = [] /\
        (forall x, In x (pcr_bulk_slots rp c) -> bulk_slot_idle st c x)
    end.

  Definition cons_priv_ok (st : epoch_state) (c : role_id) (cpc : cons_pc) : Prop :=
    cons_vote_ok st c cpc /\
    cons_bulk_ok st c cpc /\
    ((pcr_vote_slot rp c <> None \/ pcr_bulk_slots rp c <> []) ->
     es_bars st (cons_bar c) = None \/ es_bars st (cons_bar c) = Some ([c], 128)).

  Definition prod_bar_ok (st : epoch_state) : Prop :=
    pcr_conv_mode rp = true ->
    es_bars st (prod_bar rp) = None \/ es_bars st (prod_bar rp) = Some ([prod_role rp], pcr_prod_threads rp).

  (** ** Per-stage invariant *)

  Definition stage_tma_open_inv (st : epoch_state) (ppc : prod_pc) (mbf mbt : mbar_record) (s : nat) : Prop :=
    mb_arrived mbt = 1 /\
    mb_pending_tx mbt + mb_completed_tmas mbt = length (tma_slots s) /\
    mb_completed_tmas mbt <= mb_issued_tmas mbt /\
    mb_issued_tmas mbt <= length (tma_slots s) /\
    (match ppc with
     | PTma g done_s _ _ _ =>
         if g mod pcr_R rp =? s then
           mb_issued_tmas mbt = length done_s /\
           (forall x, In x done_s -> In x (mb_phase_slots mbt) /\ sl_owner (es_slots st x) = OwnerTma (m_tma s) (mb_phase mbt)) /\
           (forall x, In x (tma_slots s) -> ~ In x done_s ->
             sl_owner (es_slots st x) = OwnerNone /\
             (forall ph0, mb_phase mbt = S ph0 ->
                exists we cvc, sl_writer (es_slots st x) = Some (full_writer, we) /\
                  mb_completed_vcs mbf ph0 = Some cvc /\ we <= cvc full_writer) /\
             (mb_phase mbt = 0 -> sl_writer (es_slots st x) = None))
         else
           mb_issued_tmas mbt = length (tma_slots s) /\
           (forall x, In x (tma_slots s) -> In x (mb_phase_slots mbt) /\ sl_owner (es_slots st x) = OwnerTma (m_tma s) (mb_phase mbt))
     | _ =>
         mb_issued_tmas mbt = length (tma_slots s) /\
         (forall x, In x (tma_slots s) -> In x (mb_phase_slots mbt) /\ sl_owner (es_slots st x) = OwnerTma (m_tma s) (mb_phase mbt))
     end).

  Definition conv_slot_inv (st : epoch_state) (ppc : prod_pc) (mbf mbr : mbar_record) (s : nat) : Prop :=
    match ppc with
    | PConv g cpc =>
        g mod pcr_R rp = s /\
        match cpc with
        | PCWaitRaw =>
            forall x, In x (pcr_stage_slots rp s) ->
              sl_owner (es_slots st x) = OwnerNone /\
              (if nat_in_list x (pcr_raw_slots rp s) then
                 sl_proxy (es_slots st x) = VisBoth /\
                 exists we cvc, sl_writer (es_slots st x) = Some (env_role rp, we) /\
                   mb_completed_vcs mbr (mb_phase mbf) = Some cvc /\ we <= cvc (env_role rp)
               else
                 (mb_phase mbf = 0 -> sl_writer (es_slots st x) = None /\ sl_proxy (es_slots st x) = VisNone) /\
                 (forall ph0, mb_phase mbf = S ph0 ->
                   sl_proxy (es_slots st x) = VisBoth /\
                   exists we cvc, sl_writer (es_slots st x) = Some (prod_role rp, we) /\
                     mb_completed_vcs mbf ph0 = Some cvc /\ we <= cvc (prod_role rp)))
        | PCConv vis dr dw wr _ _ =>
            forall x, In x (pcr_stage_slots rp s) ->
              sl_owner (es_slots st x) = OwnerNone /\
              (match sl_writer (es_slots st x) with
               | None => ~ In x vis /\ ~ In x wr
               | Some (q, we) =>
                   (q = env_role rp /\ In x (pcr_raw_slots rp s) /\ ~ In x wr /\ sl_proxy (es_slots st x) = VisBoth /\
                    we <= rs_vc (es_roles st (prod_role rp)) (env_role rp)) \/
                   (q = prod_role rp /\ we <= rs_vc (es_roles st (prod_role rp)) (prod_role rp) /\
                    (if nat_in_list x wr then sl_proxy (es_slots st x) = VisGeneric /\ sl_readers (es_slots st x) = []
                     else sl_proxy (es_slots st x) = VisGeneric \/ sl_proxy (es_slots st x) = VisBoth))
               end) /\
              (In x vis -> sl_writer (es_slots st x) <> None /\ sl_proxy (es_slots st x) <> VisNone) /\
              (In x wr -> sl_proxy (es_slots st x) = VisGeneric /\ sl_readers (es_slots st x) = [] /\
                exists we, sl_writer (es_slots st x) = Some (prod_role rp, we) /\ we <= rs_vc (es_roles st (prod_role rp)) (prod_role rp)) /\
              (forall rr re, In (rr, re) (sl_readers (es_slots st x)) ->
                (rr < pcr_n_cons rp /\ re <= rs_vc (es_roles st (prod_role rp)) rr) \/
                (rr = prod_role rp /\ re <= rs_vc (es_roles st (prod_role rp)) (prod_role rp)))
        | PCFence =>
            forall x, In x (pcr_stage_slots rp s) ->
              sl_owner (es_slots st x) = OwnerNone /\ sl_proxy (es_slots st x) = VisGeneric /\
              sl_readers (es_slots st x) = [] /\
              exists we, sl_writer (es_slots st x) = Some (prod_role rp, we) /\ we <= rs_vc (es_roles st (prod_role rp)) (prod_role rp)
        | PCArrFull =>
            forall x, In x (pcr_stage_slots rp s) ->
              sl_owner (es_slots st x) = OwnerNone /\ sl_proxy (es_slots st x) = VisBoth /\
              sl_readers (es_slots st x) = [] /\
              exists we, sl_writer (es_slots st x) = Some (prod_role rp, we) /\ we <= rs_vc (es_roles st (prod_role rp)) (prod_role rp)
        end
    | _ => False
    end.

  Definition stage_closed_slots (st : epoch_state) (mbf : mbar_record) (s : nat) : Prop :=
    forall x, In x (pcr_stage_slots rp s) ->
      owner_eq_wgmma rp st x (sl_owner (es_slots st x)) /\
      (mb_phase mbf = 0 -> sl_writer (es_slots st x) = None /\ sl_proxy (es_slots st x) = VisNone) /\
      (forall ph0, mb_phase mbf = S ph0 ->
        sl_proxy (es_slots st x) = VisBoth /\
        exists we cvc, sl_writer (es_slots st x) = Some (full_writer, we) /\
          mb_completed_vcs mbf ph0 = Some cvc /\ we <= cvc full_writer).

  Definition stage_inv (st : epoch_state) (ppc : prod_pc) (cpcs : role_id -> cons_pc) (s : nat) : Prop :=
    exists mbf mbe,
      es_mbars st (m_full s) = Some mbf /\
      es_mbars st (m_empty rp s) = Some mbe /\
      mb_init_arrivals mbf = m_full_arrivals rp /\ mb_init_role mbf = pcr_init_role rp /\ mb_fenced_init mbf = true /\
      mb_init_arrivals mbe = 128 * pcr_n_cons rp /\ mb_init_role mbe = pcr_init_role rp /\ mb_fenced_init mbe = true /\
      (forall r, r < n_roles rp ->
        mb_init_vc mbf (pcr_init_role rp) <= rs_vc (es_roles st r) (pcr_init_role rp) /\
        mb_init_vc mbe (pcr_init_role rp) <= rs_vc (es_roles st r) (pcr_init_role rp)) /\
      (* Linear revolution chain *)
      (forall c, c < pcr_n_cons rp ->
        mb_phase mbe <= c_arr_of (cpcs c) s /\
        c_arr_of (cpcs c) s <= c_pass_of (cpcs c) s /\
        c_pass_of (cpcs c) s <= mb_phase mbf /\
        mb_phase mbf <= p_full_of ppc s /\
        p_full_of ppc s <= p_raw_pass_of ppc s /\
        p_raw_pass_of ppc s <= p_exp_of ppc s /\
        p_exp_of ppc s <= p_start_of ppc s /\
        p_start_of ppc s <= S (mb_phase mbe)) /\
      (* Completed VCs exist for every past phase, and their env-epoch is <= current env-epoch *)
      (forall ph, ph < mb_phase mbf -> exists cvc, mb_completed_vcs mbf ph = Some cvc) /\
      (forall ph cvc, mb_completed_vcs mbf ph = Some cvc -> cvc (env_role rp) <= rs_vc (es_roles st (env_role rp)) (env_role rp)) /\
      (forall ph, ph < mb_phase mbe -> exists cvc, mb_completed_vcs mbe ph = Some cvc) /\
      (* Empty-mbar exact open-phase state *)
      mb_arrived mbe = 128 * count_cons_arr cpcs s (mb_phase mbe) (pcr_n_cons rp) /\
      mb_pending_tx mbe = 0 /\ mb_issued_tmas mbe = 0 /\ mb_completed_tmas mbe = 0 /\ mb_phase_slots mbe = [] /\
      (* Mode-specific full / raw / TMA invariant *)
      (if pcr_conv_mode rp then
         mb_phase mbf = p_full_of ppc s /\
         mb_arrived mbf = 0 /\ mb_pending_tx mbf = 0 /\ mb_issued_tmas mbf = 0 /\ mb_completed_tmas mbf = 0 /\ mb_phase_slots mbf = [] /\
         exists mbr,
           es_mbars st (m_raw rp s) = Some mbr /\
           mb_init_arrivals mbr = 1 /\ mb_init_role mbr = pcr_init_role rp /\ mb_fenced_init mbr = true /\
           (forall r, r < n_roles rp -> mb_init_vc mbr (pcr_init_role rp) <= rs_vc (es_roles st r) (pcr_init_role rp)) /\
           p_raw_pass_of ppc s <= mb_phase mbr /\ mb_phase mbr <= p_exp_of ppc s /\
           (forall ph, ph < mb_phase mbr -> exists cvc, mb_completed_vcs mbr ph = Some cvc) /\
           (forall ph cvc, mb_completed_vcs mbr ph = Some cvc -> cvc (env_role rp) <= rs_vc (es_roles st (env_role rp)) (env_role rp)) /\
           (forall ph cvc, ph < p_raw_pass_of ppc s -> mb_completed_vcs mbr ph = Some cvc ->
             forall q, cvc q <= rs_vc (es_roles st (prod_role rp)) q) /\
           (match ppc with PTma g _ _ _ _ => g mod pcr_R rp = s -> mb_phase mbr < p_exp_of ppc s | _ => True end) /\
           (mb_phase mbr = p_exp_of ppc s ->
             mb_arrived mbr = 0 /\ mb_pending_tx mbr = 0 /\ mb_issued_tmas mbr = 0 /\ mb_completed_tmas mbr = 0 /\ mb_phase_slots mbr = [] /\
             (mb_phase mbf = mb_phase mbr -> stage_closed_slots st mbf s) /\
             (mb_phase mbf < mb_phase mbr -> conv_slot_inv st ppc mbf mbr s)) /\
           (mb_phase mbr < p_exp_of ppc s ->
             stage_tma_open_inv st ppc mbf mbr s /\
             (forall x, In x (pcr_stage_slots rp s) -> ~ In x (pcr_raw_slots rp s) ->
               sl_owner (es_slots st x) = OwnerNone /\
               (mb_phase mbf = 0 -> sl_writer (es_slots st x) = None /\ sl_proxy (es_slots st x) = VisNone) /\
               (forall ph0, mb_phase mbf = S ph0 ->
                 sl_proxy (es_slots st x) = VisBoth /\
                 exists we cvc, sl_writer (es_slots st x) = Some (prod_role rp, we) /\
                   mb_completed_vcs mbf ph0 = Some cvc /\ we <= cvc (prod_role rp))))
       else
         (match ppc with PTma g _ _ _ _ => g mod pcr_R rp = s -> mb_phase mbf < p_exp_of ppc s | _ => True end) /\
         (mb_phase mbf = p_exp_of ppc s ->
            mb_arrived mbf = 0 /\ mb_pending_tx mbf = 0 /\ mb_issued_tmas mbf = 0 /\ mb_completed_tmas mbf = 0 /\
            stage_closed_slots st mbf s) /\
         (mb_phase mbf < p_exp_of ppc s ->
            stage_tma_open_inv st ppc mbf mbf s)) /\
      (* VC monotonicity chain across full_ph -> consumer -> empty_ph -> producer *)
      (forall c ph cvc, c < pcr_n_cons rp -> ph < c_pass_of (cpcs c) s ->
        mb_completed_vcs mbf ph = Some cvc ->
        forall q, cvc q <= rs_vc (es_roles st c) q) /\
      (forall ph cvc, ph < mb_phase mbe ->
        mb_completed_vcs mbf ph = Some cvc ->
        exists cvce, mb_completed_vcs mbe ph = Some cvce /\ forall q, cvc q <= cvce q) /\
      (forall c ph cvc, c < pcr_n_cons rp -> ph = mb_phase mbe -> c_arr_of (cpcs c) s = S ph ->
        mb_completed_vcs mbf ph = Some cvc ->
        forall q, cvc q <= mb_phase_vc mbe q) /\
      (forall ph cvce, S ph < p_start_of ppc s ->
        mb_completed_vcs mbe ph = Some cvce ->
        forall q, cvce q <= rs_vc (es_roles st (prod_role rp)) q) /\
      (* Reader-epoch bound on stage-s slots (outside active converter PCConv) *)
      (p_full_of ppc s = p_raw_pass_of ppc s ->
       forall x rr re, In x (pcr_stage_slots rp s) -> In (rr, re) (sl_readers (es_slots st x)) ->
        rr < pcr_n_cons rp /\
        re <= rs_vc (es_roles st rr) rr /\
        (c_pass_of (cpcs rr) s = c_arr_of (cpcs rr) s ->
          0 < c_arr_of (cpcs rr) s /\
          (c_arr_of (cpcs rr) s = S (mb_phase mbe) -> re <= mb_phase_vc mbe rr) /\
          (c_arr_of (cpcs rr) s = mb_phase mbe ->
             exists cvce, mb_completed_vcs mbe (mb_phase mbe - 1) = Some cvce /\ re <= cvce rr))).

  Definition stage_no_generic (st : epoch_state) (ppc : prod_pc) : Prop :=
    forall s x, s < pcr_R rp -> In x (pcr_stage_slots rp s) ->
      sl_proxy (es_slots st x) = VisGeneric ->
      pcr_conv_mode rp = true /\
      match ppc with
      | PConv g (PCConv _ _ _ _ _ _) | PConv g PCFence => g mod pcr_R rp = s
      | _ => False
      end.

  Definition main_inv (st : epoch_state) (p : role_progs) : Prop :=
    es_n_roles st = n_roles rp /\
    es_n_slots st = pcr_n_slots rp /\
    es_role_threads st = pc_threads rp /\
    es_bars st 0 = Some (all_roles rp, total_threads rp) /\
    prod_bar_ok st /\
    (forall r, n_roles rp <= r -> p r = []) /\
    (rs_wgmma_queue (es_roles st (prod_role rp)) = [] /\
     rs_wgmma_pending_smem (es_roles st (prod_role rp)) = [] /\
     rs_wgmma_pending_regs (es_roles st (prod_role rp)) = [] /\
     rs_bulk_queue (es_roles st (prod_role rp)) = [] /\
     rs_bulk_pending (es_roles st (prod_role rp)) = []) /\
    (forall m, mbar_not_in_prefix (pcr_R rp) m -> es_mbars st m = None) /\
    exists (ppc : prod_pc) (cpcs : role_id -> cons_pc),
      stage_no_generic st ppc /\
      (forall r x, In (r, x) (es_unfenced st) ->
        r < pcr_n_cons rp \/
        (pcr_conv_mode rp = true /\ r = prod_role rp /\
         match ppc with
         | PConv g (PCConv _ _ _ _ _ _) | PConv g PCFence => In x (pcr_stage_slots rp (g mod pcr_R rp))
         | _ => False
         end)) /\
      p (prod_role rp) = prod_pc_prog ppc /\
      prod_pc_wf ppc /\
      (forall c, c < pcr_n_cons rp -> p c = cons_pc_prog c (cpcs c) /\ cons_pc_wf c (cpcs c) /\
                                      cons_queue_ok st c (cpcs c) /\ cons_unfenced_ok st c (cpcs c) /\
                                      cons_priv_ok st c (cpcs c)) /\
      (forall c, c < pcr_n_cons rp -> cons_is_tail_post (cpcs c) = prod_is_tail_post ppc) /\
      (forall s, s < pcr_R rp -> stage_inv st ppc cpcs s).

  Definition safe_inv (st : epoch_state) (p : role_progs) : Prop :=
    init_inv st p \/ main_inv st p.

  (** ** Auxiliary lemmas *)

  Lemma stage_slot_unique : forall s1 s2 x,
    s1 < pcr_R rp -> s2 < pcr_R rp ->
    In x (pcr_stage_slots rp s1) -> In x (pcr_stage_slots rp s2) -> s1 = s2.
  Proof.
    intros s1 s2 x Hs1 Hs2 H1 H2.
    destruct (Nat.eq_dec s1 s2); [assumption|].
    exfalso; exact (pcr_Hslots_disj rp Hwf s1 s2 x Hs1 Hs2 n H1 H2).
  Qed.

  Lemma fence_proxy_no_generic : forall st r l,
    (forall x, sl_proxy (es_slots st x) <> VisGeneric) ->
    fold_left
      (fun acc s =>
         let sl := es_slots acc s in
         match sl_proxy sl, sl_writer sl with
         | VisGeneric, Some (wr, we) =>
             if Nat.eqb wr r && vc_happens_after (rs_vc (es_roles st r)) wr we then
               upd_slot acc s (mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl))
             else acc
         | _, _ => acc
         end) l st = st.
  Proof.
    intros st r l Hng. induction l as [|x l IH]; [reflexivity|].
    cbn [fold_left]. destruct (sl_proxy (es_slots st x)) eqn:Ep; try exact IH.
    exfalso; exact (Hng x Ep).
  Qed.

  Lemma slot_store_fenced_no_generic : forall st x,
    sl_proxy (es_slots st x) <> VisGeneric -> slot_store_fenced st x = true.
  Proof.
    intros st x H. unfold slot_store_fenced.
    destruct (sl_writer (es_slots st x)) as [[q e]|]; [|reflexivity].
    destruct (sl_proxy (es_slots st x)); try reflexivity; contradiction.
  Qed.

  Lemma act_role_sc : forall r a, is_sc_r r a = true -> act_role a = Some r.
  Proof. intros r a H; destruct a; try discriminate; cbn in H; apply Nat.eqb_eq in H; subst; reflexivity. Qed.

  Lemma prod_pc_head_bar : forall ppc b ps n rest,
    prod_pc_wf ppc ->
    prod_pc_prog ppc = ActBarSync b ps n :: rest ->
    (ppc = PTailPre [] /\ pcr_trailing_bar rp = true /\
     b = 0 /\ ps = all_roles rp /\ n = total_threads rp /\ rest = pcp_tail_post P (prod_role rp)) \/
    (exists g vis dr dw wr steps,
     ppc = PConv g (PCConv vis dr dw wr [] (ConvBar :: steps)) /\ pcr_conv_mode rp = true /\
     b = prod_bar rp /\ ps = [prod_role rp] /\ n = pcr_prod_threads rp /\
     rest = flat_map (conv_step_acts rp) steps ++
            [ActFenceProxyAsync (prod_role rp) false; ActMbarArrive (prod_role rp) (m_full (g mod pcr_R rp)) 1 false] ++
            ppc_post (pcp_prod P g) ++ prod_chunks_from (S g) ++ role_tail_full (prod_role rp)).
  Proof.
    intros ppc b ps n rest Hpwf Heq.
    destruct ppc as [g rem|g rem|g ds rem_sc cs rst|g cpc|g rem|rem|rem]; cbn [prod_pc_prog prod_pc_wf] in *.
    - destruct rem as [|a rem]; [discriminate|].
      cbn in Heq, Hpwf; destruct Hpwf as [_ Hsc]; apply andb_prop in Hsc as [Ha _];
      injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
    - destruct rem as [|a rem]; [discriminate|].
      cbn in Heq, Hpwf; destruct Hpwf as [_ Hsc]; apply andb_prop in Hsc as [Ha _];
      injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
    - destruct rem_sc as [|a rem]; [discriminate|].
      cbn in Heq, Hpwf; destruct Hpwf as (_ & Hsc & _); apply andb_prop in Hsc as [Ha _];
      injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
    - destruct Hpwf as (Hg & Hcm & Hcpc).
      destruct cpc as [|vis dr dw wr rem_sc steps| |]; cbn in Heq; try discriminate.
      destruct rem_sc as [|a rem_sc].
      + destruct Hcpc as (_ & Hnorm & _).
        destruct steps as [|[acts|x|x|] steps]; cbn in Heq; try discriminate.
        * exfalso; exact (Hnorm eq_refl).
        * right; exists g, vis, dr, dw, wr, steps.
          injection Heq as <- <- <- <-. rewrite !app_assoc. repeat split; assumption.
      + destruct Hcpc as [Hsc _]; cbn in Heq, Hsc; apply andb_prop in Hsc as [Ha _];
        injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
    - destruct rem as [|a rem]; [destruct Hpwf as (_ & Hne & _); congruence|].
      cbn in Heq, Hpwf; destruct Hpwf as (_ & _ & Hsc); apply andb_prop in Hsc as [Ha _];
      injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
    - destruct rem as [|a rem].
      + destruct Hpwf as [Htb _]. cbn in Heq; injection Heq as <- <- <- <-; left; repeat split; assumption.
      + cbn in Heq, Hpwf; destruct Hpwf as [_ Hsc]; apply andb_prop in Hsc as [Ha _];
        injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
    - destruct rem as [|a rem]; [discriminate|].
      cbn in Heq, Hpwf; apply andb_prop in Hpwf as [Ha _];
      injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
  Qed.

  Lemma cons_pc_head_bar : forall c cpc b ps n rest,
    cons_pc_wf c cpc ->
    cons_pc_prog c cpc = ActBarSync b ps n :: rest ->
    (cpc = CTailPre [] /\ pcr_trailing_bar rp = true /\
     b = 0 /\ ps = all_roles rp /\ n = total_threads rp /\ rest = pcp_tail_post P c) \/
    (exists g epc erest,
     cpc = CEpi g epc erest /\
     b = cons_bar c /\ ps = [c] /\ n = 128 /\
     ((exists vs gen, epc = EpVote vs gen 1 /\
        rest = ActVoteRead c vs 4 gen :: ActBarSync (cons_bar c) [c] 128 ::
               flat_map (epi_item_acts c) erest ++ cons_chunks_from c (S g) ++ role_tail_full c) \/
      (exists vs gen, epc = EpVote vs gen 3 /\
        rest = flat_map (epi_item_acts c) erest ++ cons_chunks_from c (S g) ++ role_tail_full c) \/
      (exists slots post_sc, epc = EpBulkSync slots 1 post_sc /\
        rest = [ActBulkStoreIssue c slots; ActBulkCommit c; ActBulkWait c 0; ActBarSync (cons_bar c) [c] 128] ++
               post_sc ++ flat_map (epi_item_acts c) erest ++ cons_chunks_from c (S g) ++ role_tail_full c) \/
      (exists slots post_sc, epc = EpBulkSync slots 5 post_sc /\
        rest = post_sc ++ flat_map (epi_item_acts c) erest ++ cons_chunks_from c (S g) ++ role_tail_full c) \/
      (exists s rds mid_sc post_sc, epc = EpScrBar1 s rds mid_sc post_sc /\
        rest = flat_map (fun sc => sc ++ [ActGenericRead c s]) rds ++ mid_sc ++
               [ActFenceProxyAsync c false; ActBarSync (cons_bar c) [c] 128] ++
               post_sc ++ flat_map (epi_item_acts c) erest ++ cons_chunks_from c (S g) ++ role_tail_full c) \/
      (exists s post_sc, epc = EpScrBar2 s post_sc /\
        rest = post_sc ++ flat_map (epi_item_acts c) erest ++ cons_chunks_from c (S g) ++ role_tail_full c))).
  Proof.
    intros c cpc b ps n rest Hcwf Heq.
    destruct cpc as [g rem|g rem|g|g|g rem|g rem|g|g|g|g|g epc erest|rem|rem]; cbn [cons_pc_prog cons_pc_wf] in *; try discriminate.
    - destruct rem as [|a rem]; [discriminate|].
      cbn in Heq, Hcwf; destruct Hcwf as [_ Hsc]; apply andb_prop in Hsc as [Ha _]; injection Heq as Ea _; subst a.
      destruct (has_prev_of (pcp_drain P) g); [apply is_scx_imp_sc in Ha|]; apply act_role_sc in Ha; discriminate.
    - destruct rem as [|a rem]; [destruct (pcr_read_mode rp); discriminate|].
      cbn in Heq, Hcwf; destruct Hcwf as [_ Hsc]; apply andb_prop in Hsc as [Ha _]; injection Heq as Ea _; subst a.
      destruct (pcr_read_mode rp); [unfold is_rd_r in Ha; apply orb_true_iff in Ha as [Ha|Ha]; [apply is_scx_imp_sc, act_role_sc in Ha; discriminate|discriminate]|apply is_scx_imp_sc, act_role_sc in Ha; discriminate].
    - destruct rem as [|a rem]; [discriminate|].
      cbn in Heq, Hcwf; destruct Hcwf as [_ Hsc]; apply andb_prop in Hsc as [Ha _]; injection Heq as Ea _; subst a.
      unfold is_iss_r in Ha; apply orb_true_iff in Ha as [Ha|Ha]; [apply is_scx_imp_sc, act_role_sc in Ha; discriminate|discriminate].
    - destruct rem as [|a rem]; [destruct Hcwf as (_ & Hne & _); congruence|].
      cbn in Heq, Hcwf; destruct Hcwf as (_ & _ & Hsc); apply andb_prop in Hsc as [Ha _]; injection Heq as Ea _; subst a.
      apply is_scx_imp_sc, act_role_sc in Ha; discriminate.
    - destruct Hcwf as (Hg & Hdr & Hepwf & _).
      destruct epc as [rem|vs gen stg|ds rsc cs rw psc|slots stg psc|s rsc rds msc psc|s rds msc psc|s csc rrds msc psc|s rsc psc|s psc]; cbn [epi_pc_acts epi_pc_wf] in *.
      + destruct rem as [|a rem]; [destruct Hepwf as [Hne _]; congruence|].
        destruct Hepwf as [_ Hsc]; cbn in Heq, Hsc; apply andb_prop in Hsc as [Ha _];
        injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
      + destruct stg as [|[|[|[|stg']]]]; cbn in Heq; try discriminate; [| |destruct Hepwf as [_ Hle]; lia].
        * injection Heq as <- <- <- <-. right; exists g, (EpVote vs gen 1), erest.
          repeat split; left; exists vs, gen; split; reflexivity.
        * injection Heq as <- <- <- <-. right; exists g, (EpVote vs gen 3), erest.
          repeat split; right; left; exists vs, gen; split; reflexivity.
      + destruct rsc as [|a rsc]; [discriminate|].
        destruct Hepwf as (_ & _ & Hsc & _); cbn in Heq, Hsc; apply andb_prop in Hsc as [Ha _];
        injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
      + destruct stg as [|[|[|[|[|[|stg']]]]]]; cbn in Heq; try discriminate; [| |destruct Hepwf as (_ & _ & _ & Hle & _); lia].
        * injection Heq as <- <- <- <-. right; exists g, (EpBulkSync slots 1 psc), erest.
          repeat split; right; right; left; exists slots, psc; split; [reflexivity|rewrite !app_assoc; reflexivity].
        * injection Heq as <- <- <- <-. right; exists g, (EpBulkSync slots 5 psc), erest.
          repeat split; right; right; right; left; exists slots, psc; split; [reflexivity|rewrite !app_assoc; reflexivity].
      + destruct rsc as [|a rsc]; [discriminate|].
        destruct Hepwf as (_ & Hsc & _); cbn in Heq, Hsc; apply andb_prop in Hsc as [Ha _];
        injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
      + injection Heq as <- <- <- <-. right; exists g, (EpScrBar1 s rds msc psc), erest.
        repeat split; right; right; right; right; left; exists s, rds, msc, psc; split; [reflexivity|rewrite <- !app_assoc; reflexivity].
      + destruct csc as [|a csc]; [discriminate|].
        destruct Hepwf as (_ & Hsc & _); cbn in Heq, Hsc; apply andb_prop in Hsc as [Ha _];
        injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
      + destruct rsc as [|a rsc]; [discriminate|].
        destruct Hepwf as (_ & Hsc & _); cbn in Heq, Hsc; apply andb_prop in Hsc as [Ha _];
        injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
      + injection Heq as <- <- <- <-. right; exists g, (EpScrBar2 s psc), erest.
        repeat split; right; right; right; right; right; exists s, psc; split; [reflexivity|rewrite !app_assoc; reflexivity].
    - destruct rem as [|a rem].
      + destruct Hcwf as [Htb _]. cbn in Heq; injection Heq as <- <- <- <-; left; repeat split; assumption.
      + cbn in Heq, Hcwf; destruct Hcwf as [_ Hsc]; apply andb_prop in Hsc as [Ha _];
        injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
    - destruct rem as [|a rem]; [discriminate|].
      cbn in Heq, Hcwf; apply andb_prop in Hcwf as [Ha _];
      injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
  Qed.

  Lemma cons_wgq_in_active_stage : forall st c cpc s x,
    cons_pc_wf c cpc ->
    cons_queue_ok st c cpc ->
    s < pcr_R rp -> In x (pcr_stage_slots rp s) ->
    c_arr_of cpc s = c_pass_of cpc s ->
    occ (wgq_of (es_roles st c)) x = 0.
  Proof.
    intros st c cpc s x Hcwf Hq Hs Hx Heq.
    pose proof (pcr_HR rp Hwf) as HR.
    apply occ_zero_notin. unfold wgq_of. intro Hin.
    apply in_app_or in Hin as [Hin|Hin].
    - apply in_concat in Hin as (l & Hl & Hxl). apply in_map_iff in Hl as (grp & <- & Hg).
      destruct cpc; cbn [cons_queue_ok c_arr_of c_pass_of cons_pc_wf] in *;
        try (destruct Hq as (_ & _ & Hq); rewrite Hq in Hg; destruct Hg).
      + destruct (has_prev_of (pcp_drain P) g) eqn:Ehp; [|destruct Hq as (_ & _ & Hq); rewrite Hq in Hg; destruct Hg].
        destruct Hq as (_ & _ & grp0 & Hq & Hsl0 & _). rewrite Hq in Hg; destruct Hg as [<-|[]].
        rewrite Forall_forall in Hsl0; specialize (Hsl0 x Hxl).
        assert (Hgpos : 0 < g) by (unfold has_prev_of in Ehp; apply andb_prop in Ehp as [E1 _]; apply negb_true_iff, Nat.eqb_neq in E1; lia).
        pose proof (stage_slot_unique s ((g - 1) mod pcr_R rp) x Hs (Nat.mod_upper_bound _ (pcr_R rp) ltac:(lia)) Hx Hsl0) as Es.
        subst s. rewrite rev_of_prev in Heq by lia. rewrite rev_of_at in Heq by lia. lia.
      + destruct (has_prev_of (pcp_drain P) g) eqn:Ehp; [|destruct Hq as (_ & _ & Hq); rewrite Hq in Hg; destruct Hg].
        destruct Hq as (_ & _ & grp0 & Hq & Hsl0 & _). rewrite Hq in Hg; destruct Hg as [<-|[]].
        rewrite Forall_forall in Hsl0; specialize (Hsl0 x Hxl).
        assert (Hgpos : 0 < g) by (unfold has_prev_of in Ehp; apply andb_prop in Ehp as [E1 _]; apply negb_true_iff, Nat.eqb_neq in E1; lia).
        pose proof (stage_slot_unique s ((g - 1) mod pcr_R rp) x Hs (Nat.mod_upper_bound _ (pcr_R rp) ltac:(lia)) Hx Hsl0) as Es.
        subst s. rewrite rev_of_succ, rev_of_prev in Heq by (try apply Nat.mod_upper_bound; lia).
        rewrite rev_of_at in Heq by lia. destruct (((g - 1) mod pcr_R rp) =? g mod pcr_R rp); lia.
      + destruct (has_prev_of (pcp_drain P) g) eqn:Ehp.
        * destruct Hq as (_ & _ & grp0 & grp1 & Hq & Hsl0 & _ & Hsl1 & _). rewrite Hq in Hg.
          assert (Hgpos : 0 < g) by (unfold has_prev_of in Ehp; apply andb_prop in Ehp as [E1 _]; apply negb_true_iff, Nat.eqb_neq in E1; lia).
          destruct Hg as [<-|[<-|[]]].
          -- rewrite Forall_forall in Hsl0; specialize (Hsl0 x Hxl).
             pose proof (stage_slot_unique s ((g - 1) mod pcr_R rp) x Hs (Nat.mod_upper_bound _ (pcr_R rp) ltac:(lia)) Hx Hsl0) as Es.
             subst s. rewrite rev_of_succ, rev_of_prev in Heq by (try apply Nat.mod_upper_bound; lia).
             rewrite rev_of_at in Heq by lia. destruct (((g - 1) mod pcr_R rp) =? g mod pcr_R rp); lia.
          -- rewrite Forall_forall in Hsl1; specialize (Hsl1 x Hxl).
             pose proof (stage_slot_unique s (g mod pcr_R rp) x Hs (Nat.mod_upper_bound _ (pcr_R rp) ltac:(lia)) Hx Hsl1) as Es.
             subst s. rewrite rev_of_succ in Heq by (try exact Hs; lia). rewrite Nat.eqb_refl in Heq.
             pose proof (rev_of_mono (pcr_R rp) (g - 1) g (g mod pcr_R rp) HR (Nat.mod_upper_bound _ (pcr_R rp) ltac:(lia)) ltac:(lia)). lia.
        * destruct Hq as (_ & _ & grp1 & Hq & Hsl1 & _). rewrite Hq in Hg; destruct Hg as [<-|[]].
          rewrite Forall_forall in Hsl1; specialize (Hsl1 x Hxl).
          pose proof (stage_slot_unique s (g mod pcr_R rp) x Hs (Nat.mod_upper_bound _ (pcr_R rp) ltac:(lia)) Hx Hsl1) as Es.
          subst s. rewrite rev_of_succ in Heq by (try exact Hs; lia). rewrite Nat.eqb_refl in Heq. lia.
      + destruct (has_prev_of (pcp_drain P) g) eqn:Ehp; [|destruct Hq as (_ & _ & Hq); rewrite Hq in Hg; destruct Hg].
        destruct Hq as (_ & _ & grp0 & Hq & Hsl0 & _). rewrite Hq in Hg; destruct Hg as [<-|[]].
        rewrite Forall_forall in Hsl0; specialize (Hsl0 x Hxl).
        assert (Hgpos : 0 < g) by (unfold has_prev_of in Ehp; apply andb_prop in Ehp as [E1 _]; apply negb_true_iff, Nat.eqb_neq in E1; lia).
        pose proof (stage_slot_unique s ((g - 1) mod pcr_R rp) x Hs (Nat.mod_upper_bound _ (pcr_R rp) ltac:(lia)) Hx Hsl0) as Es.
        subst s. rewrite rev_of_succ, rev_of_prev in Heq by (try apply Nat.mod_upper_bound; lia).
        rewrite rev_of_at in Heq by lia. destruct (((g - 1) mod pcr_R rp) =? g mod pcr_R rp); lia.
      + destruct (has_prev_of (pcp_drain P) g) eqn:Ehp; [|destruct Hq as (_ & _ & _ & Hq); rewrite Hq in Hg; destruct Hg].
        destruct Hq as (_ & _ & _ & grp0 & Hq & Hsl0 & _). rewrite Hq in Hg; destruct Hg as [<-|[]].
        rewrite Forall_forall in Hsl0; specialize (Hsl0 x Hxl).
        assert (Hgpos : 0 < g) by (unfold has_prev_of in Ehp; apply andb_prop in Ehp as [E1 _]; apply negb_true_iff, Nat.eqb_neq in E1; lia).
        pose proof (stage_slot_unique s ((g - 1) mod pcr_R rp) x Hs (Nat.mod_upper_bound _ (pcr_R rp) ltac:(lia)) Hx Hsl0) as Es.
        subst s. rewrite rev_of_succ, rev_of_prev in Heq by (try apply Nat.mod_upper_bound; lia).
        rewrite rev_of_at in Heq by lia. destruct (((g - 1) mod pcr_R rp) =? g mod pcr_R rp); lia.
      + destruct (has_prev_of (pcp_drain P) g) eqn:Ehp.
        * destruct Hq as (_ & _ & grp0 & grp1 & Hq & Hsl0 & _ & Hsl1 & _). rewrite Hq in Hg.
          assert (Hgpos : 0 < g) by (unfold has_prev_of in Ehp; apply andb_prop in Ehp as [E1 _]; apply negb_true_iff, Nat.eqb_neq in E1; lia).
          destruct Hg as [<-|[<-|[]]].
          -- rewrite Forall_forall in Hsl0; specialize (Hsl0 x Hxl).
             pose proof (stage_slot_unique s ((g - 1) mod pcr_R rp) x Hs (Nat.mod_upper_bound _ (pcr_R rp) ltac:(lia)) Hx Hsl0) as Es.
             subst s. rewrite rev_of_succ, rev_of_prev in Heq by (try apply Nat.mod_upper_bound; lia).
             rewrite rev_of_at in Heq by lia. destruct (((g - 1) mod pcr_R rp) =? g mod pcr_R rp); lia.
          -- rewrite Forall_forall in Hsl1; specialize (Hsl1 x Hxl).
             pose proof (stage_slot_unique s (g mod pcr_R rp) x Hs (Nat.mod_upper_bound _ (pcr_R rp) ltac:(lia)) Hx Hsl1) as Es.
             subst s. rewrite rev_of_succ in Heq by (try exact Hs; lia). rewrite Nat.eqb_refl in Heq.
             pose proof (rev_of_mono (pcr_R rp) (g - 1) g (g mod pcr_R rp) HR (Nat.mod_upper_bound _ (pcr_R rp) ltac:(lia)) ltac:(lia)). lia.
        * destruct Hq as (_ & _ & grp1 & Hq & Hsl1 & _). rewrite Hq in Hg; destruct Hg as [<-|[]].
          rewrite Forall_forall in Hsl1; specialize (Hsl1 x Hxl).
          pose proof (stage_slot_unique s (g mod pcr_R rp) x Hs (Nat.mod_upper_bound _ (pcr_R rp) ltac:(lia)) Hx Hsl1) as Es.
          subst s. rewrite rev_of_succ in Heq by (try exact Hs; lia). rewrite Nat.eqb_refl in Heq. lia.
      + destruct Hq as (_ & _ & grp0 & grp1 & Hq & Hsl0 & _ & Hsl1 & _). rewrite Hq in Hg.
        destruct Hcwf as [_ Ehp].
        assert (Hgpos : 0 < g) by (unfold has_prev_of in Ehp; apply andb_prop in Ehp as [E1 _]; apply negb_true_iff, Nat.eqb_neq in E1; lia).
        destruct Hg as [<-|[<-|[]]].
        * rewrite Forall_forall in Hsl0; specialize (Hsl0 x Hxl).
          pose proof (stage_slot_unique s ((g - 1) mod pcr_R rp) x Hs (Nat.mod_upper_bound _ (pcr_R rp) ltac:(lia)) Hx Hsl0) as Es.
          subst s. rewrite rev_of_succ, rev_of_prev in Heq by (try apply Nat.mod_upper_bound; lia).
          rewrite rev_of_at in Heq by lia. destruct (((g - 1) mod pcr_R rp) =? g mod pcr_R rp); lia.
        * rewrite Forall_forall in Hsl1; specialize (Hsl1 x Hxl).
          pose proof (stage_slot_unique s (g mod pcr_R rp) x Hs (Nat.mod_upper_bound _ (pcr_R rp) ltac:(lia)) Hx Hsl1) as Es.
          subst s. rewrite rev_of_succ in Heq by (try exact Hs; lia). rewrite Nat.eqb_refl in Heq.
          pose proof (rev_of_mono (pcr_R rp) (g - 1) g (g mod pcr_R rp) HR (Nat.mod_upper_bound _ (pcr_R rp) ltac:(lia)) ltac:(lia)). lia.
      + destruct Hq as (_ & _ & grp1 & Hq & Hsl1 & _). rewrite Hq in Hg; destruct Hg as [<-|[]].
        rewrite Forall_forall in Hsl1; specialize (Hsl1 x Hxl).
        pose proof (stage_slot_unique s (g mod pcr_R rp) x Hs (Nat.mod_upper_bound _ (pcr_R rp) ltac:(lia)) Hx Hsl1) as Es.
        subst s. rewrite rev_of_succ in Heq by (try exact Hs; lia). rewrite Nat.eqb_refl in Heq.
        pose proof (rev_of_mono (pcr_R rp) (g - 1) g (g mod pcr_R rp) HR (Nat.mod_upper_bound _ (pcr_R rp) ltac:(lia)) ltac:(lia)). lia.
      + destruct Hq as (_ & _ & grp1 & Hq & Hsl1 & _). rewrite Hq in Hg; destruct Hg as [<-|[]].
        rewrite Forall_forall in Hsl1; specialize (Hsl1 x Hxl).
        pose proof (stage_slot_unique s (g mod pcr_R rp) x Hs (Nat.mod_upper_bound _ (pcr_R rp) ltac:(lia)) Hx Hsl1) as Es.
        subst s. rewrite rev_of_succ in Heq by (try exact Hs; lia). rewrite Nat.eqb_refl in Heq. lia.
    - destruct cpc; cbn [cons_queue_ok c_arr_of c_pass_of cons_pc_wf] in *;
        try (destruct Hq as (Hp & _); rewrite Hp in Hin; destruct Hin).
      destruct Hq as (Hp & _). rewrite Forall_forall in Hp; specialize (Hp x Hin).
      pose proof (stage_slot_unique s (g mod pcr_R rp) x Hs (Nat.mod_upper_bound _ (pcr_R rp) ltac:(lia)) Hx Hp) as Es.
      subst s. rewrite rev_of_succ in Heq by (try exact Hs; lia). rewrite Nat.eqb_refl in Heq.
      destruct (has_prev_of (pcp_drain P) g); [|lia].
      pose proof (rev_of_mono (pcr_R rp) (g - 1) g (g mod pcr_R rp) HR (Nat.mod_upper_bound _ (pcr_R rp) ltac:(lia)) ltac:(lia)). lia.
  Qed.

  Lemma cons_not_unfenced_when_idle : forall st c cpc s x,
    cons_unfenced_ok st c cpc ->
    s < pcr_R rp -> In x (pcr_stage_slots rp s) ->
    c_arr_of cpc s = c_pass_of cpc s ->
    ~ In (c, x) (es_unfenced st).
  Proof.
    intros st c cpc s x Huf Hs Hx Heq Hin.
    pose proof (pcr_HR rp Hwf) as HR.
    specialize (Huf x Hin). destruct cpc; try contradiction;
      try (cbn [c_arr_of c_pass_of] in Heq;
           destruct Huf as [_ Hxg];
           pose proof (stage_slot_unique s (g mod pcr_R rp) x Hs (Nat.mod_upper_bound _ (pcr_R rp) ltac:(lia)) Hx Hxg) as Es;
           subst s; rewrite rev_of_succ in Heq by (try exact Hs; lia); rewrite Nat.eqb_refl in Heq;
           destruct (has_prev_of (pcp_drain P) g);
           [pose proof (rev_of_mono (pcr_R rp) (g - 1) g (g mod pcr_R rp) HR (Nat.mod_upper_bound _ (pcr_R rp) ltac:(lia)) ltac:(lia)); lia|lia]).
    destruct epc; try contradiction; destruct Huf as [_ Hns]; exact (Hns s Hs Hx).
  Qed.

  Lemma cons_reg_not_in_flight : forall st c cpc rg,
    cons_queue_ok st c cpc ->
    ~ In rg (pcr_AR rp) ->
    reg_in_flight (es_roles st c) rg = false.
  Proof.
    intros st c cpc rg Hq Hnr.
    destruct (reg_in_flight (es_roles st c) rg) eqn:E; [|reflexivity].
    exfalso; apply Hnr. eapply reg_in_flight_AR; [| |exact E].
    - destruct cpc; cbn [cons_queue_ok] in Hq;
        try (destruct Hq as (_ & H2 & _); rewrite H2; constructor).
      destruct Hq as (_ & H2 & _ & _); exact H2.
    - destruct cpc; cbn [cons_queue_ok] in Hq;
        try (destruct Hq as (_ & _ & H3); rewrite H3; constructor);
        try (destruct Hq as (_ & _ & H3); destruct (has_prev_of (pcp_drain P) g);
             [destruct H3 as (grp & -> & _ & Hr); constructor; [exact Hr|constructor]|rewrite H3; constructor]);
        try (destruct Hq as (_ & _ & _ & H3); destruct (has_prev_of (pcp_drain P) g);
             [destruct H3 as (grp & -> & _ & Hr); constructor; [exact Hr|constructor]|rewrite H3; constructor]);
        try (destruct Hq as (_ & _ & H3); destruct (has_prev_of (pcp_drain P) g);
             [destruct H3 as (grp0 & grp1 & -> & _ & Hr0 & _ & Hr1); constructor; [exact Hr0|constructor; [exact Hr1|constructor]]
             |destruct H3 as (grp1 & -> & _ & Hr1); constructor; [exact Hr1|constructor]]);
        try (destruct Hq as (_ & _ & grp0 & grp1 & -> & _ & Hr0 & _ & Hr1); constructor; [exact Hr0|constructor; [exact Hr1|constructor]]);
        try (destruct Hq as (_ & _ & grp1 & -> & _ & Hr1); constructor; [exact Hr1|constructor]).
  Qed.

  (** ** Frame preservation for [cons_priv_ok] and [stage_inv] *)

  Lemma cons_priv_ok_frame : forall st1 st2 c cpc,
    c < pcr_n_cons rp ->
    cons_priv_ok st1 c cpc ->
    (forall vs, pcr_vote_slot rp c = Some vs -> es_slots st2 vs = es_slots st1 vs) ->
    (forall x, In x (pcr_bulk_slots rp c) -> es_slots st2 x = es_slots st1 x) ->
    es_bars st2 (cons_bar c) = es_bars st1 (cons_bar c) ->
    rs_bulk_queue (es_roles st2 c) = rs_bulk_queue (es_roles st1 c) ->
    rs_bulk_pending (es_roles st2 c) = rs_bulk_pending (es_roles st1 c) ->
    rs_vc (es_roles st1 c) c <= rs_vc (es_roles st2 c) c ->
    (es_syncs st2 = es_syncs st1 \/ exists ps, es_syncs st2 = ps :: es_syncs st1) ->
    cons_priv_ok st2 c cpc.
  Proof.
    intros st1 st2 c cpc Hc (Hv & Hb & Hbr) Hvs Hbs Ebar Ebq Ebp Evc Esy.
    assert (Hmono_rd : forall rds,
      forallb (fun '(rr, k) => (rr =? c) && (k <=? length (es_syncs st1)) && synced_since (es_syncs st1) k rr c) rds = true ->
      forallb (fun '(rr, k) => (rr =? c) && (k <=? length (es_syncs st2)) && synced_since (es_syncs st2) k rr c) rds = true).
    { intros rds Hr; rewrite forallb_forall in Hr |- *; intros [rr k] Hin; specialize (Hr (rr, k) Hin).
      apply andb_prop in Hr as [H1 H2]; apply andb_prop in H1 as [Hr1 Hk1]; apply Nat.leb_le in Hk1.
      destruct Esy as [->|[ps ->]]; [rewrite Hr1, (proj2 (Nat.leb_le _ _) Hk1), H2; reflexivity|].
      rewrite Hr1, (proj2 (Nat.leb_le k (length (ps :: es_syncs st1))) ltac:(cbn [length]; lia)), (synced_since_cons_mono ps _ k rr c Hk1 H2); reflexivity. }
    assert (Hmono_rd2 : forall rds,
      forallb (fun '(rr, k) => (rr =? c) && (k <=? length (es_syncs st1))) rds = true ->
      forallb (fun '(rr, k) => (rr =? c) && (k <=? length (es_syncs st2))) rds = true).
    { intros rds Hr; rewrite forallb_forall in Hr |- *; intros [rr k] Hin; specialize (Hr (rr, k) Hin).
      apply andb_prop in Hr as [Hr1 Hk1]; apply Nat.leb_le in Hk1.
      destruct Esy as [->|[ps ->]]; [rewrite Hr1, (proj2 (Nat.leb_le _ _) Hk1); reflexivity|].
      rewrite Hr1, (proj2 (Nat.leb_le k (length (ps :: es_syncs st1))) ltac:(cbn [length]; lia)); reflexivity. }
    assert (Hidle_v : forall vs ng, pcr_vote_slot rp c = Some vs -> cons_vote_idle st1 c vs ng -> cons_vote_idle st2 c vs ng).
    { intros vs ng Ev (W & R & Px & Ow); unfold cons_vote_idle; rewrite Hvs by exact Ev; repeat split; try assumption.
      destruct (sl_owner (es_slots st1 vs)) as [|?|? ?|?|?|fb]; try assumption.
      destruct Ow as (Fr & Fg & Frd); repeat split; try assumption; apply Hmono_rd; exact Frd. }
    assert (Hidle_b : forall x, In x (pcr_bulk_slots rp c) -> bulk_slot_idle st1 c x -> bulk_slot_idle st2 c x).
    { intros x Hx (O & Px & W & R); unfold bulk_slot_idle; rewrite Hbs by exact Hx; split; [exact O|split; [exact Px|split]].
      - destruct (sl_writer (es_slots st1 x)) as [[wr we]|]; [destruct W; split; [assumption|lia]|exact I].
      - intros rr0 re0 Hin; destruct (R rr0 re0 Hin); split; [assumption|lia]. }
    assert (Hwr_b : forall x px own, In x (pcr_bulk_slots rp c) -> bulk_slot_written st1 c x px own -> bulk_slot_written st2 c x px own).
    { intros x px own Hx (O & Px & [we [W Hwe]] & R); unfold bulk_slot_written; rewrite Hbs by exact Hx; repeat split; try assumption; exists we; split; [exact W|lia]. }
    assert (Hsr_b : forall x, In x (pcr_bulk_slots rp c) -> bulk_slot_scratch_rd st1 c x -> bulk_slot_scratch_rd st2 c x).
    { intros x Hx (O & Px & [we [W Hwe]] & R); unfold bulk_slot_scratch_rd; rewrite Hbs by exact Hx; split; [exact O|split; [exact Px|split; [exists we; split; [exact W|lia]|intros rr0 re0 Hin; destruct (R rr0 re0 Hin); split; [assumption|lia]]]]. }
    split; [|split; [|rewrite Ebar; exact Hbr]].
    - unfold cons_vote_ok in *. case_eq (pcr_vote_slot rp c); [intros vs Ev|intros _; exact I]. rewrite Ev in Hv.
      destruct cpc as [| | | | | | | | | |g epc erest| |]; try (apply Hidle_v; [exact Ev|exact Hv]).
      destruct epc as [|vs0 gen stg| | | | | | |]; try (apply Hidle_v; [exact Ev|exact Hv]).
      destruct stg as [|[|[|[|stg']]]]; try (apply Hidle_v; [exact Ev|exact Hv]).
      + destruct Hv as (E0 & W & R & Px & fb & Ow & Fr & Fg & Fs & Fnext & Frd).
        rewrite Hvs by exact Ev; repeat split; try assumption.
        exists fb; repeat split; try assumption; [destruct Esy as [->|[ps ->]]; cbn [length]; lia|apply Hmono_rd2; exact Frd].
      + destruct Hv as (E0 & W & R & Px & fb & Ow & Fr & Fg & Fs & Fsy & Fnext & Frd).
        rewrite Hvs by exact Ev; repeat split; try assumption.
        exists fb; repeat split; try assumption;
          [destruct Esy as [->|[ps ->]]; cbn [length]; lia
          |destruct Esy as [->|[ps ->]]; [exact Fsy|apply synced_since_cons_mono; assumption]
          |apply Hmono_rd2; exact Frd].
      + destruct Hv as (E0 & W & R & Px & fb & Ow & Fr & Fg & Fnext & Frd).
        rewrite Hvs by exact Ev; repeat split; try assumption.
        exists fb; repeat split; try assumption; apply Hmono_rd2; exact Frd.
    - unfold cons_bulk_ok in *.
      destruct cpc as [| | | | | | | | | |g epc erest| |]; try (destruct Hb as (Q1 & Q2 & Hx); rewrite Ebq, Ebp; split; [exact Q1|split; [exact Q2|intros x Hxin; exact (Hidle_b x Hxin (Hx x Hxin))]]).
      destruct epc as [| |done_s rsc cs rw psc|slots stg psc|s rsc rds msc psc|s rds msc psc|s csc rrds msc psc|s rsc psc|s psc]; try (destruct Hb as (Q1 & Q2 & Hx); rewrite Ebq, Ebp; split; [exact Q1|split; [exact Q2|intros x Hxin; exact (Hidle_b x Hxin (Hx x Hxin))]]).
      + destruct Hb as (Q1 & Q2 & Hx); rewrite Ebq, Ebp; split; [exact Q1|split; [exact Q2|]].
        intros x Hxin; specialize (Hx x Hxin); destruct (nat_in_list x done_s); [exact (Hwr_b x _ _ Hxin Hx)|exact (Hidle_b x Hxin Hx)].
      + destruct stg as [|[|[|[|[|stg']]]]];
          (destruct Hb as (Q1 & Q2 & Hx); rewrite Ebq, Ebp; split; [exact Q1|split; [exact Q2|]];
           intros x Hxin; specialize (Hx x Hxin); try (destruct (nat_in_list x slots); [exact (Hwr_b x _ _ Hxin Hx)|exact (Hidle_b x Hxin Hx)]);
           exact (Hidle_b x Hxin Hx)).
      + destruct Hb as (Q1 & Q2 & Hx); rewrite Ebq, Ebp; split; [exact Q1|split; [exact Q2|]].
        intros x Hxin; specialize (Hx x Hxin); destruct (x =? s); [exact (Hwr_b x _ _ Hxin Hx)|exact (Hidle_b x Hxin Hx)].
      + destruct Hb as (Q1 & Q2 & Hx); rewrite Ebq, Ebp; split; [exact Q1|split; [exact Q2|]].
        intros x Hxin; specialize (Hx x Hxin); destruct (x =? s); [exact (Hsr_b x Hxin Hx)|exact (Hidle_b x Hxin Hx)].
      + destruct Hb as (Q1 & Q2 & Hx); rewrite Ebq, Ebp; split; [exact Q1|split; [exact Q2|]].
        intros x Hxin; specialize (Hx x Hxin); destruct (x =? s); [exact (Hsr_b x Hxin Hx)|exact (Hidle_b x Hxin Hx)].
  Qed.

  Lemma stage_tma_open_frame : forall st1 st2 ppc1 ppc2 mbf mbt s,
    prod_pc_wf ppc1 ->
    stage_tma_open_inv st1 ppc1 mbf mbt s ->
    (forall x, In x (pcr_stage_slots rp s) -> es_slots st2 x = es_slots st1 x) ->
    (match ppc1 with PTma g _ _ _ _ => g mod pcr_R rp <> s | _ => True end ->
     match ppc2 with PTma g _ _ _ _ => g mod pcr_R rp <> s | _ => True end) ->
    (forall g ds rsc cs rst, ppc1 = PTma g ds rsc cs rst -> g mod pcr_R rp = s ->
     exists rsc' cs' rst', ppc2 = PTma g ds rsc' cs' rst') ->
    s < pcr_R rp ->
    stage_tma_open_inv st2 ppc2 mbf mbt s.
  Proof.
    intros st1 st2 ppc1 ppc2 mbf mbt s Hpwf (A1 & A2 & A3 & A4 & Am) Hsl Hpt1 Hpt2 Hs.
    assert (Htma_in : forall x, In x (tma_slots s) -> In x (pcr_stage_slots rp s)).
    { intros x Hx; unfold tma_slots in Hx; destruct (pcr_conv_mode rp) eqn:Ecm; [|exact Hx].
      destruct (pcr_Hconv_ok rp Hwf Ecm) as [_ Hc]; destruct (Hc s Hs) as (_ & _ & Hf); rewrite Forall_forall in Hf; apply Hf; exact Hx. }
    split; [exact A1|split; [exact A2|split; [exact A3|split; [exact A4|]]]].
    destruct ppc1 eqn:Ep1; try (
      destruct ppc2 eqn:Ep2; try (destruct Am as [Al Aok]; split; [exact Al|intros x Hx; rewrite Hsl by (apply Htma_in; exact Hx); exact (Aok x Hx)]);
      specialize (Hpt1 I); rewrite (proj2 (Nat.eqb_neq _ _) Hpt1);
      destruct Am as [Al Aok]; split; [exact Al|intros x Hx; rewrite Hsl by (apply Htma_in; exact Hx); exact (Aok x Hx)]).
    destruct (Nat.eqb_spec (g mod pcr_R rp) s) as [Es|Hne].
    - destruct (Hpt2 _ _ _ _ _ eq_refl Es) as (rsc' & cs' & rst' & ->).
      rewrite (proj2 (Nat.eqb_eq _ _) Es).
      destruct Am as (Al & Ad & An).
      split; [exact Al|split].
      + intros x Hx; assert (Hxs : In x (tma_slots s)).
        { cbn [prod_pc_wf] in Hpwf; destruct Hpwf as (_ & _ & _ & Heqs); rewrite <- Es, <- Heqs; apply in_or_app; left; exact Hx. }
        rewrite Hsl by (apply Htma_in; exact Hxs); exact (Ad x Hx).
      + intros x Hx Hnd; rewrite Hsl by (apply Htma_in; exact Hx); exact (An x Hx Hnd).
    - specialize (Hpt1 Hne).
      destruct ppc2 eqn:Ep2; try (destruct Am as [Al Aok]; split; [exact Al|intros x Hx; rewrite Hsl by (apply Htma_in; exact Hx); exact (Aok x Hx)]).
      rewrite (proj2 (Nat.eqb_neq _ _) Hpt1).
      destruct Am as [Al Aok]; split; [exact Al|intros x Hx; rewrite Hsl by (apply Htma_in; exact Hx); exact (Aok x Hx)].
  Qed.

  Lemma conv_slot_inv_frame : forall st1 st2 ppc1 ppc2 mbf mbr s,
    conv_slot_inv st1 ppc1 mbf mbr s ->
    (forall x, In x (pcr_stage_slots rp s) -> es_slots st2 x = es_slots st1 x) ->
    (forall q, rs_vc (es_roles st1 (prod_role rp)) q <= rs_vc (es_roles st2 (prod_role rp)) q) ->
    (match ppc1 with PConv g cpc => g mod pcr_R rp = s -> ppc2 = PConv g cpc | _ => True end) ->
    conv_slot_inv st2 ppc2 mbf mbr s.
  Proof.
    intros st1 st2 ppc1 ppc2 mbf mbr s Hc Hsl Hvc Hp.
    destruct ppc1 as [| | |g cpc| | |]; try contradiction.
    destruct Hc as [Es Hc]; rewrite (Hp Es). split; [exact Es|].
    destruct cpc as [|vis dr dw wr rsc stps| |].
    - intros x Hx; rewrite Hsl by exact Hx; exact (Hc x Hx).
    - intros x Hx; rewrite Hsl by exact Hx; destruct (Hc x Hx) as (O & W & V & Wr & Rd).
      split; [exact O|split; [|split; [exact V|split]]].
      + destruct (sl_writer (es_slots st1 x)) as [[q we]|]; [|exact W].
        destruct W as [(E1 & E2 & E3 & E4 & E5)|(E1 & E2 & E3)]; [left; repeat split; try assumption; eapply Nat.le_trans; [exact E5|apply Hvc]|right; repeat split; try assumption; eapply Nat.le_trans; [exact E2|apply Hvc]].
      + intros Hin; destruct (Wr Hin) as (P1 & R1 & we & W1 & Hwe); repeat split; try assumption; exists we; split; [exact W1|eapply Nat.le_trans; [exact Hwe|apply Hvc]].
      + intros rr re Hin; destruct (Rd rr re Hin) as [[H1 H2]|[H1 H2]]; [left; split; [exact H1|eapply Nat.le_trans; [exact H2|apply Hvc]]|right; split; [exact H1|eapply Nat.le_trans; [exact H2|apply Hvc]]].
    - intros x Hx; rewrite Hsl by exact Hx; destruct (Hc x Hx) as (O & Px & R & we & W & Hwe); repeat split; try assumption; exists we; split; [exact W|eapply Nat.le_trans; [exact Hwe|apply Hvc]].
    - intros x Hx; rewrite Hsl by exact Hx; destruct (Hc x Hx) as (O & Px & R & we & W & Hwe); repeat split; try assumption; exists we; split; [exact W|eapply Nat.le_trans; [exact Hwe|apply Hvc]].
  Qed.

  Lemma stage_inv_frame : forall st1 st2 ppc1 ppc2 cpcs1 cpcs2 s,
    s < pcr_R rp ->
    prod_pc_wf ppc1 ->
    stage_inv st1 ppc1 cpcs1 s ->
    es_mbars st2 (m_full s) = es_mbars st1 (m_full s) ->
    es_mbars st2 (m_empty rp s) = es_mbars st1 (m_empty rp s) ->
    (pcr_conv_mode rp = true -> es_mbars st2 (m_raw rp s) = es_mbars st1 (m_raw rp s)) ->
    (forall x, In x (pcr_stage_slots rp s) -> es_slots st2 x = es_slots st1 x) ->
    (forall c x, c < pcr_n_cons rp -> In x (pcr_stage_slots rp s) ->
      occ (wgq_of (es_roles st2 c)) x = occ (wgq_of (es_roles st1 c)) x) ->
    (forall r q, r <= n_roles rp -> rs_vc (es_roles st1 r) q <= rs_vc (es_roles st2 r) q) ->
    p_start_of ppc2 s = p_start_of ppc1 s ->
    p_exp_of ppc2 s = p_exp_of ppc1 s ->
    p_raw_pass_of ppc2 s = p_raw_pass_of ppc1 s ->
    p_full_of ppc2 s = p_full_of ppc1 s ->
    (forall c, c < pcr_n_cons rp -> c_pass_of (cpcs2 c) s = c_pass_of (cpcs1 c) s) ->
    (forall c, c < pcr_n_cons rp -> c_arr_of (cpcs2 c) s = c_arr_of (cpcs1 c) s) ->
    (match ppc1 with PTma g _ _ _ _ => g mod pcr_R rp <> s | _ => True end ->
     match ppc2 with PTma g _ _ _ _ => g mod pcr_R rp <> s | _ => True end) ->
    (forall g ds rsc cs rst, ppc1 = PTma g ds rsc cs rst -> g mod pcr_R rp = s ->
     exists rsc' cs' rst', ppc2 = PTma g ds rsc' cs' rst') ->
    (match ppc1 with PConv g cpc => g mod pcr_R rp = s -> ppc2 = PConv g cpc | _ => True end) ->
    stage_inv st2 ppc2 cpcs2 s.
  Proof.
    intros st1 st2 ppc1 ppc2 cpcs1 cpcs2 s Hs Hpwf Hsi Hmf Hme Hmr Hsl Hwg Hvc Hps Hpe Hprp Hpf Hcp Hca Hpt1 Hpt2 Hpcv.
    destruct Hsi as (mbf & mbe & Emf & Eme & If1 & If2 & If3 & Ie1 & Ie2 & Ie3 & Hvis &
                     Hch & Hcvf & Henvf & Hcve & Hea & Hep & Hei & Hec & Hesl & Hmode &
                     Hvc1 & Hvc2 & Hvc3 & Hvc4 & Hrd).
    exists mbf, mbe. rewrite Hmf, Hme.
    split; [exact Emf|split; [exact Eme|]].
    split; [exact If1|split; [exact If2|split; [exact If3|]]].
    split; [exact Ie1|split; [exact Ie2|split; [exact Ie3|]]].
    split. { intros r Hr; destruct (Hvis r Hr) as [H1 H2]; pose proof (Hvc r (pcr_init_role rp) ltac:(lia)); lia. }
    split. { intros c Hc; rewrite Hcp, Hca, Hps, Hpe, Hprp, Hpf by exact Hc; exact (Hch c Hc). }
    split; [exact Hcvf|split; [intros ph cvc Hcv; eapply Nat.le_trans; [exact (Henvf ph cvc Hcv)|apply Hvc; unfold env_role; lia]|split; [exact Hcve|]]].
    split. { rewrite Hea. f_equal. apply count_cons_arr_ext. intros c Hc; symmetry; apply Hca; exact Hc. }
    split; [exact Hep|split; [exact Hei|split; [exact Hec|split; [exact Hesl|]]]].
    split.
    - destruct (pcr_conv_mode rp) eqn:Ecm.
      + destruct Hmode as (Efp & F1 & F2 & F3 & F4 & F5 & mbr & Emr & R1 & R2 & R3 & Rvis & Rle1 & Rle2 & Rcv & Renv & Rvc & Rpt & Req & Rlt).
        rewrite Hpf. split; [exact Efp|split; [exact F1|split; [exact F2|split; [exact F3|split; [exact F4|split; [exact F5|]]]]]].
        exists mbr; rewrite Hmr by reflexivity.
        split; [exact Emr|split; [exact R1|split; [exact R2|split; [exact R3|]]]].
        split. { intros r Hr; pose proof (Rvis r Hr); pose proof (Hvc r (pcr_init_role rp) ltac:(lia)); lia. }
        split; [rewrite Hprp; exact Rle1|split; [rewrite Hpe; exact Rle2|]].
        split; [exact Rcv|split; [intros ph cvc Hcv; eapply Nat.le_trans; [exact (Renv ph cvc Hcv)|apply Hvc; unfold env_role; lia]|]].
        split. { intros ph cvc Hlt Hcv q; rewrite Hprp in Hlt; eapply Nat.le_trans; [exact (Rvc ph cvc Hlt Hcv q)|apply Hvc; unfold prod_role, n_roles; lia]. }
        split.
        { destruct ppc2 eqn:Ep2; try exact I; intros Es.
          destruct ppc1 eqn:Ep1; try (exfalso; apply (Hpt1 I Es)).
          destruct (Nat.eq_dec (g0 mod pcr_R rp) s) as [Es0|Hne0]; [rewrite Hpe; exact (Rpt Es0)|exfalso; exact (Hpt1 Hne0 Es)]. }
        split.
        * intros Heq; rewrite Hpe in Heq; destruct (Req Heq) as (B1 & B2 & B3 & B4 & B5 & Bcl & Bcv).
          split; [exact B1|split; [exact B2|split; [exact B3|split; [exact B4|split; [exact B5|]]]]].
          split.
          -- intros Hfe; intros x Hx; rewrite Hsl by exact Hx; destruct (Bcl Hfe x Hx) as (Ao & Az & As).
             split; [eapply owner_eq_wgmma_ext; [intros c Hc; apply Hwg; assumption|exact Ao]|split; assumption].
          -- intros Hfl; eapply conv_slot_inv_frame; [exact (Bcv Hfl)|exact Hsl|intros q; apply Hvc; unfold prod_role, n_roles; lia|exact Hpcv].
        * intros Hlt; rewrite Hpe in Hlt; destruct (Rlt Hlt) as (Ho & Hnr).
          split; [eapply stage_tma_open_frame; eassumption|intros x Hx Hni; rewrite Hsl by exact Hx; exact (Hnr x Hx Hni)].
      + destruct Hmode as (Hptlt & Hfeq & Hflt).
        split.
        { destruct ppc2 eqn:Ep2; try exact I. intros Es.
          destruct ppc1 eqn:Ep1; try (exfalso; apply (Hpt1 I Es)).
          destruct (Nat.eq_dec (g0 mod pcr_R rp) s) as [Es0|Hne0]; [rewrite Hpe; exact (Hptlt Es0)|exfalso; exact (Hpt1 Hne0 Es)]. }
        split.
        * intros Heq; rewrite Hpe in Heq. destruct (Hfeq Heq) as (A1 & A2 & A3 & A4 & Asl).
          split; [exact A1|split; [exact A2|split; [exact A3|split; [exact A4|]]]].
          intros x Hx; rewrite Hsl by exact Hx; destruct (Asl x Hx) as (Ao & Az & As).
          split; [eapply owner_eq_wgmma_ext; [intros c Hc; apply Hwg; assumption|exact Ao]|split; assumption].
        * intros Hlt; rewrite Hpe in Hlt; eapply stage_tma_open_frame; [exact Hpwf|exact (Hflt Hlt)|exact Hsl|exact Hpt1|exact Hpt2|exact Hs].
    - split.
      { intros c ph cvc Hc Hlt Hcv q. rewrite Hcp in Hlt by exact Hc.
        eapply Nat.le_trans; [exact (Hvc1 c ph cvc Hc Hlt Hcv q)|apply Hvc; unfold n_roles; lia]. }
      split; [exact Hvc2|].
      split. { intros c ph cvc Hc He Hca2 Hcv q. rewrite Hca in Hca2 by exact Hc. exact (Hvc3 c ph cvc Hc He Hca2 Hcv q). }
      split. { intros ph cvce Hlt Hcv q. rewrite Hps in Hlt. eapply Nat.le_trans; [exact (Hvc4 ph cvce Hlt Hcv q)|apply Hvc; unfold prod_role, n_roles; lia]. }
      intros Hfr x rr re Hx Hin. rewrite Hpf, Hprp in Hfr. rewrite Hsl in Hin by exact Hx.
      destruct (Hrd Hfr x rr re Hx Hin) as (Hrr & Hre & Hid).
      split; [exact Hrr|split; [eapply Nat.le_trans; [exact Hre|apply Hvc; unfold n_roles; lia]|]].
      rewrite Hcp, Hca by exact Hrr; exact Hid.
  Qed.

  (** ** Init-phase lemmas *)

  Lemma init_mbar_ok_vc_mono : forall st1 st2 m arr f,
    init_mbar_ok st1 m arr f ->
    es_mbars st2 m = es_mbars st1 m ->
    rs_vc (es_roles st1 (pcr_init_role rp)) (pcr_init_role rp) <=
    rs_vc (es_roles st2 (pcr_init_role rp)) (pcr_init_role rp) ->
    init_mbar_ok st2 m arr f.
  Proof.
    intros st1 st2 m arr f (mb & E & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11) Hm Hvc.
    exists mb; rewrite Hm; repeat split; try assumption; lia.
  Qed.

  Lemma init_stage_ok_vc_mono : forall st1 st2 s f,
    init_stage_ok st1 s f ->
    es_mbars st2 (m_full s) = es_mbars st1 (m_full s) ->
    es_mbars st2 (m_empty rp s) = es_mbars st1 (m_empty rp s) ->
    (pcr_conv_mode rp = true -> es_mbars st2 (m_raw rp s) = es_mbars st1 (m_raw rp s)) ->
    rs_vc (es_roles st1 (pcr_init_role rp)) (pcr_init_role rp) <=
    rs_vc (es_roles st2 (pcr_init_role rp)) (pcr_init_role rp) ->
    init_stage_ok st2 s f.
  Proof.
    intros st1 st2 s f (Hf & He & Hr) Ef Ee Er Hvc.
    split; [eapply init_mbar_ok_vc_mono; eassumption|split; [eapply init_mbar_ok_vc_mono; eassumption|]].
    intros Ecm; eapply init_mbar_ok_vc_mono; [apply Hr; exact Ecm|apply Er; exact Ecm|exact Hvc].
  Qed.

  Lemma init_inv_start : init_inv (pc_st0 rp) (pc_progs rp P).
  Proof.
    destruct Hpok as (_ & Hip & _).
    pose proof (pcr_Hinit_role rp Hwf) as Hir.
    unfold init_inv, pc_st0, init_epoch_state. cbn.
    split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]].
    split; [intros b; reflexivity|split; [intros s; reflexivity|]].
    split; [intros r; repeat split|].
    split. { intros r Hr; unfold pc_progs; rewrite (proj2 (Nat.ltb_ge r (n_roles rp)) Hr); reflexivity. }
    split.
    - intros r Hr Hne. exists (pcp_init_pre P r). split; [apply Hip; exact Hr|].
      unfold pc_progs; rewrite (proj2 (Nat.ltb_lt r (n_roles rp)) Hr), (proj2 (Nat.eqb_neq r (pcr_init_role rp)) Hne); reflexivity.
    - exists (IPre (pcp_init_pre P (pcr_init_role rp))). split.
      + unfold pc_progs, init_role_prog.
        rewrite (proj2 (Nat.ltb_lt (pcr_init_role rp) (n_roles rp)) ltac:(unfold n_roles; lia)), Nat.eqb_refl. reflexivity.
      + split; [apply Hip; unfold n_roles; lia|intros m; reflexivity].
  Qed.

  Lemma init_stage_no_tma : forall st k f m mb,
    k <= pcr_R rp ->
    (forall s, s < k -> init_stage_ok st s f) ->
    (mbar_not_in_prefix k m -> es_mbars st m = None) ->
    es_mbars st m = Some mb -> mb_completed_tmas mb < mb_issued_tmas mb -> False.
  Proof.
    intros st k f m mb Hk Hdone Hnone Em Hlt.
    destruct (Nat.lt_ge_cases m k) as [Hm|Hm].
    - destruct (Hdone m Hm) as [(mb0 & E0 & _ & _ & _ & _ & _ & _ & _ & Hi & Hc & _) _].
      unfold m_full in E0; rewrite E0 in Em; injection Em as <-; lia.
    - destruct (Nat.lt_ge_cases m (pcr_R rp + k)) as [Hm2|Hm2].
      + destruct (Nat.lt_ge_cases m (pcr_R rp)) as [Hm3|Hm3].
        * rewrite Hnone in Em by (intros s Hs; unfold m_full, m_empty, m_raw; repeat split; lia); discriminate.
        * destruct (Hdone (m - pcr_R rp) ltac:(lia)) as (_ & (mb0 & E0 & _ & _ & _ & _ & _ & _ & _ & Hi & Hc & _) & _).
          unfold m_empty in E0; replace (pcr_R rp + (m - pcr_R rp)) with m in E0 by lia; rewrite E0 in Em; injection Em as <-; lia.
      + destruct (pcr_conv_mode rp) eqn:Ecm.
        * destruct (Nat.lt_ge_cases m (2 * pcr_R rp + k)) as [Hm3|Hm3].
          -- destruct (Nat.lt_ge_cases m (2 * pcr_R rp)) as [Hm4|Hm4].
             ++ rewrite Hnone in Em by (intros s Hs; unfold m_full, m_empty, m_raw; repeat split; lia); discriminate.
             ++ destruct (Hdone (m - 2 * pcr_R rp) ltac:(lia)) as (_ & _ & Hraw).
                destruct (Hraw Ecm) as (mb0 & E0 & _ & _ & _ & _ & _ & _ & _ & Hi & Hc & _).
                unfold m_raw in E0; replace (2 * pcr_R rp + (m - 2 * pcr_R rp)) with m in E0 by lia; rewrite E0 in Em; injection Em as <-; lia.
          -- rewrite Hnone in Em by (intros s Hs; unfold m_full, m_empty, m_raw; repeat split; lia); discriminate.
        * rewrite Hnone in Em by (intros s Hs; unfold m_full, m_empty, m_raw; repeat split; [lia|lia|intros E; rewrite Ecm in E; discriminate]); discriminate.
  Qed.

  Lemma init_inv_no_tma : forall st p m mb,
    init_inv st p -> es_mbars st m = Some mb -> mb_completed_tmas mb < mb_issued_tmas mb -> False.
  Proof.
    intros st p m mb Hinv Em Hlt.
    destruct Hinv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ipc & _ & Hipc).
    destruct ipc as [rem|k|k|k| |].
    - destruct Hipc as [_ Hn]; rewrite Hn in Em; discriminate.
    - destruct Hipc as (Hklt & Hk & Hn); eapply init_stage_no_tma; [|exact Hk|apply Hn|exact Em|exact Hlt]; lia.
    - destruct Hipc as (Hklt & Hfk & Hk & Hn).
      destruct (Nat.eq_dec m (m_full k)) as [->|Hne].
      + destruct Hfk as (mb0 & E0 & _ & _ & _ & _ & _ & _ & _ & Hi & Hc & _); rewrite E0 in Em; injection Em as <-; lia.
      + eapply init_stage_no_tma with (k := k) (f := false); [lia|exact Hk|intros Hm; apply Hn; [exact Hne|exact Hm]|exact Em|exact Hlt].
    - destruct Hipc as (Hklt & Hcm & Hfk & Hek & Hk & Hn).
      destruct (Nat.eq_dec m (m_full k)) as [->|Hne1].
      + destruct Hfk as (mb0 & E0 & _ & _ & _ & _ & _ & _ & _ & Hi & Hc & _); rewrite E0 in Em; injection Em as <-; lia.
      + destruct (Nat.eq_dec m (m_empty rp k)) as [->|Hne2].
        * destruct Hek as (mb0 & E0 & _ & _ & _ & _ & _ & _ & _ & Hi & Hc & _); rewrite E0 in Em; injection Em as <-; lia.
        * eapply init_stage_no_tma with (k := k) (f := false); [lia|exact Hk|intros Hm; apply Hn; [exact Hne1|exact Hne2|exact Hm]|exact Em|exact Hlt].
    - destruct Hipc as (Hk & Hn); eapply init_stage_no_tma; [|exact Hk|apply Hn|exact Em|exact Hlt]; lia.
    - destruct Hipc as (Hk & Hn); eapply init_stage_no_tma; [|exact Hk|apply Hn|exact Em|exact Hlt]; lia.
  Qed.

  Lemma init_inv_head_bar : forall st p r b ps n rest,
    init_inv st p -> p r = ActBarSync b ps n :: rest ->
    r < n_roles rp /\ b = 0 /\ ps = all_roles rp /\ n = total_threads rp /\
    rest = role_main_acts rp P r /\
    (r = pcr_init_role rp ->
      (forall s, s < pcr_R rp -> init_stage_ok st s true) /\
      (forall m, mbar_not_in_prefix (pcr_R rp) m -> es_mbars st m = None)).
  Proof.
    intros st p r b ps n rest Hinv Heq.
    destruct Hinv as (_ & _ & _ & _ & _ & _ & _ & Hhi & Hoth & ipc & Hirp & Hipc).
    destruct (Nat.lt_ge_cases r (n_roles rp)) as [Hr|Hr]; [|rewrite Hhi in Heq by exact Hr; discriminate].
    destruct (Nat.eq_dec r (pcr_init_role rp)) as [->|Hne].
    - rewrite Hirp in Heq.
      destruct ipc as [rem|k|k|k| |]; cbn [init_role_prog] in Heq.
      + destruct rem as [|a rem]; cbn in Heq.
        * rewrite <- mbar_init_from_0, mbar_init_from_unfold in Heq by (pose proof (pcr_HR rp Hwf); lia); discriminate.
        * destruct Hipc as [Hsc _]; cbn in Hsc; apply andb_prop in Hsc as [Ha _];
          injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
      + destruct Hipc as [Hk _]; rewrite mbar_init_from_unfold in Heq by exact Hk; discriminate.
      + discriminate.
      + discriminate.
      + discriminate.
      + injection Heq as <- <- <- <-. split; [exact Hr|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|intros _; exact Hipc]]]]].
    - destruct (Hoth r Hr Hne) as (rem & Hsc & Hpr). rewrite Hpr in Heq.
      destruct rem as [|a rem]; cbn in Heq.
      + injection Heq as <- <- <- <-. split; [exact Hr|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|intros; congruence]]]]].
      + cbn in Hsc; apply andb_prop in Hsc as [Ha _]; injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
  Qed.

  Lemma init_inv_head_cluster : forall st p r ps n rest,
    init_inv st p -> p r = ActClusterSync ps n :: rest -> False.
  Proof.
    intros st p r ps n rest Hinv Heq.
    destruct Hinv as (_ & _ & _ & _ & _ & _ & _ & Hhi & Hoth & ipc & Hirp & Hipc).
    destruct (Nat.lt_ge_cases r (n_roles rp)) as [Hr|Hr]; [|rewrite Hhi in Heq by exact Hr; discriminate].
    destruct (Nat.eq_dec r (pcr_init_role rp)) as [->|Hne].
    - rewrite Hirp in Heq. destruct ipc as [rem|k|k|k| |]; cbn [init_role_prog] in Heq; try discriminate.
      + destruct rem as [|a rem]; cbn in Heq.
        * rewrite <- mbar_init_from_0, mbar_init_from_unfold in Heq by (pose proof (pcr_HR rp Hwf); lia); discriminate.
        * destruct Hipc as [Hsc _]; cbn in Hsc; apply andb_prop in Hsc as [Ha _];
          injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
      + destruct Hipc as [Hk _]; rewrite mbar_init_from_unfold in Heq by exact Hk; discriminate.
    - destruct (Hoth r Hr Hne) as (rem & Hsc & Hpr). rewrite Hpr in Heq.
      destruct rem as [|a rem]; cbn in Heq; [discriminate|].
      cbn in Hsc; apply andb_prop in Hsc as [Ha _]; injection Heq as Ea _; subst a; apply act_role_sc in Ha; discriminate.
  Qed.

  Lemma sc_step_ok : forall st r a,
    es_n_roles st = n_roles rp ->
    es_role_threads st = pc_threads rp ->
    r < n_roles rp ->
    is_sc_r r a = true ->
    (forall rg, a = ActScalarRegRead r rg \/ a = ActScalarRegWrite r rg -> reg_in_flight (es_roles st r) rg = false) ->
    act_wf st a = true /\
    exists st', epoch_step st a = Some st' /\
      es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
      es_role_threads st' = es_role_threads st /\ es_slots st' = es_slots st /\
      es_mbars st' = es_mbars st /\ es_bars st' = es_bars st /\ es_syncs st' = es_syncs st /\ es_unfenced st' = es_unfenced st /\
      (forall q, rs_vc (es_roles st' q) = rs_vc (es_roles st q) /\
                 rs_wgmma_queue (es_roles st' q) = rs_wgmma_queue (es_roles st q) /\
                 rs_wgmma_pending_smem (es_roles st' q) = rs_wgmma_pending_smem (es_roles st q) /\
                 rs_wgmma_pending_regs (es_roles st' q) = rs_wgmma_pending_regs (es_roles st q) /\
                 rs_bulk_queue (es_roles st' q) = rs_bulk_queue (es_roles st q) /\
                 rs_bulk_pending (es_roles st' q) = rs_bulk_pending (es_roles st q)) /\
      (forall q, q <> r -> es_roles st' q = es_roles st q) /\
      (forall rg, In rg (rs_wgmma_touched_regs (es_roles st' r)) ->
        In rg (rs_wgmma_touched_regs (es_roles st r)) \/ a = ActScalarRegWrite r rg).
  Proof.
    intros st r a Hnr Hth Hr Hsc Hnif.
    assert (Hwf_a : act_wf st a = true) by (apply (act_wf_sc rp Hwf st r a Hnr Hth Hr Hsc)).
    split; [exact Hwf_a|].
    rewrite epoch_step_unfold_wf by exact Hwf_a.
    destruct a; try discriminate; cbn in Hsc; apply Nat.eqb_eq in Hsc; subst r0; cbn [epoch_step_core].
    - rewrite (Hnif reg (or_introl eq_refl)). exists st. repeat split; auto.
    - rewrite (Hnif reg (or_intror eq_refl)). eexists. split; [reflexivity|].
      split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]]]]].
      split.
      + intros q; cbn; destruct (Nat.eqb_spec q r) as [->|]; repeat split.
      + split.
        * intros q Hq; cbn; rewrite (proj2 (Nat.eqb_neq q r) Hq); reflexivity.
        * intros rg0 Hin; cbn in Hin; rewrite Nat.eqb_refl in Hin; cbn in Hin; apply nat_list_add_in in Hin as [->|Hin]; [right; reflexivity|left; exact Hin].
  Qed.

  Lemma init_inv_step_and_safe : forall st p a p',
    init_inv st p -> bridge_ready st p a p' ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> safe_inv st' p').
  Proof.
    intros st p a p' Hinv Hrd.
    pose proof (pcr_Hcons rp Hwf) as Hcons.
    pose proof (pcr_HR rp Hwf) as HR.
    pose proof (pcr_Hinit_role rp Hwf) as Hir.
    pose proof (pcr_Hprod_pos rp Hwf) as Hpp.
    assert (Hmf_nz : (m_full_arrivals rp =? 0) = false)
      by (unfold m_full_arrivals; destruct (pcr_conv_mode rp); apply Nat.eqb_neq; lia).
    inversion Hrd as [r a0 rest Hpr Har|b ps n Hpsne Hall|ps n Hpsne Hall|m mb Em Hlt]; subst.
    - (* ReadyRole *)
      destruct Hinv as (Hnr & Hns & Hth & Huf & Hbr & Hsl & Hq & Hhi & Hoth & ipc & Hirp & Hipc).
      destruct (Nat.lt_ge_cases r (n_roles rp)) as [Hr|Hr]; [|rewrite Hhi in Hpr by exact Hr; discriminate].
      destruct (Nat.eq_dec r (pcr_init_role rp)) as [->|Hne].
      + (* Init role *)
        rewrite Hirp in Hpr.
        destruct ipc as [rem|k|k|k| |]; cbn [init_role_prog] in Hpr.
        * (* IPre *)
          destruct rem as [|a1 rem]; cbn [app] in Hpr.
          -- (* First mbar init *)
             rewrite <- mbar_init_from_0, mbar_init_from_unfold in Hpr by lia.
             injection Hpr as <- <-.
             destruct Hipc as [_ Hmn].
             assert (Hawf : act_wf st (ActMbarInit (pcr_init_role rp) (m_full 0) (m_full_arrivals rp)) = true).
             { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok; rewrite Hnr, Hth, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; unfold n_roles; lia. }
             split.
             { unfold epoch_step_outcome; rewrite Hawf; cbn; rewrite Hmf_nz, Hmn; discriminate. }
             intros st' Hst'. rewrite epoch_step_unfold_wf in Hst' by exact Hawf; cbn in Hst'; rewrite Hmf_nz, Hmn in Hst'; injection Hst' as <-.
             left; unfold init_inv; cbn.
             split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Huf|]]]].
             split; [exact Hbr|split; [exact Hsl|]].
             split. { intros q; destruct (Nat.eqb_spec q (pcr_init_role rp)) as [->|]; cbn; apply Hq. }
             split. { intros q Hqge; unfold set_prog; destruct (Nat.eqb_spec q (pcr_init_role rp)); [unfold n_roles in *; lia|apply Hhi; exact Hqge]. }
             split. { intros q Hqlt Hqne; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hqne); apply Hoth; assumption. }
             exists (IMbarEmpty 0). split.
             { unfold set_prog, init_role_prog; rewrite Nat.eqb_refl; reflexivity. }
             split; [lia|split].
             { eexists; cbn; rewrite !Nat.eqb_refl; repeat split; try reflexivity; cbn; unfold vc_inc; rewrite !Nat.eqb_refl; lia. }
             split; [intros s Hs; lia|intros m Hm _; cbn; rewrite (proj2 (Nat.eqb_neq _ _) Hm); apply Hmn].
          -- (* Scalar prefix *)
             injection Hpr as -> <-. destruct Hipc as [Hsc Hmn]; cbn in Hsc; apply andb_prop in Hsc as [Ha Hrem].
             destruct (sc_step_ok st (pcr_init_role rp) a Hnr Hth Hr Ha) as (Hawf & st1 & Hst1 & E1 & E2 & E3 & E4 & E5 & E6 & _ & E7 & E8 & E9 & _).
             { intros rg _; destruct (Hq (pcr_init_role rp)) as (Q1 & _ & Q3 & _); apply reg_in_flight_nil; assumption. }
             split.
             { unfold epoch_step_outcome; rewrite Hawf; rewrite epoch_step_unfold_wf in Hst1 by exact Hawf; cbn; destruct a; try discriminate; rewrite Hst1; discriminate. }
             intros st' Hst'; rewrite Hst1 in Hst'; injection Hst' as <-.
             left; unfold init_inv.
             split; [congruence|split; [congruence|split; [congruence|split; [congruence|]]]].
             split; [intros b; rewrite E6; apply Hbr|split; [intros s; rewrite E4; apply Hsl|]].
             split. { intros q; destruct (E8 q) as (_ & Q1 & Q2 & Q3 & Q4 & Q5); rewrite Q1, Q2, Q3, Q4, Q5; apply Hq. }
             split. { intros q Hqge; unfold set_prog; destruct (Nat.eqb_spec q (pcr_init_role rp)); [unfold n_roles in *; lia|apply Hhi; exact Hqge]. }
             split. { intros q Hqlt Hqne; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hqne); apply Hoth; assumption. }
             exists (IPre rem). split.
             { unfold set_prog, init_role_prog; rewrite Nat.eqb_refl; reflexivity. }
             split; [exact Hrem|intros m; rewrite E5; apply Hmn].
        * (* IMbarFull k *)
          destruct Hipc as (Hklt & Hdone & Hnone).
          rewrite mbar_init_from_unfold in Hpr by exact Hklt.
          injection Hpr as <- <-.
          assert (Hawf : act_wf st (ActMbarInit (pcr_init_role rp) (m_full k) (m_full_arrivals rp)) = true).
          { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok; rewrite Hnr, Hth, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; unfold n_roles; lia. }
          assert (Hmnone : es_mbars st (m_full k) = None) by (apply Hnone; intros s Hs; unfold m_full, m_empty, m_raw; repeat split; lia).
          split.
          { unfold epoch_step_outcome; rewrite Hawf; cbn; rewrite Hmf_nz, Hmnone; discriminate. }
          intros st' Hst'; rewrite epoch_step_unfold_wf in Hst' by exact Hawf; cbn in Hst'; rewrite Hmf_nz, Hmnone in Hst'; injection Hst' as <-.
          left; unfold init_inv; cbn.
          split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Huf|]]]].
          split; [exact Hbr|split; [exact Hsl|]].
          split. { intros q; destruct (Nat.eqb_spec q (pcr_init_role rp)) as [->|]; cbn; apply Hq. }
          split. { intros q Hqge; unfold set_prog; destruct (Nat.eqb_spec q (pcr_init_role rp)); [unfold n_roles in *; lia|apply Hhi; exact Hqge]. }
          split. { intros q Hqlt Hqne; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hqne); apply Hoth; assumption. }
          exists (IMbarEmpty k). split.
          { unfold set_prog, init_role_prog; rewrite Nat.eqb_refl; reflexivity. }
          split; [exact Hklt|split].
          { eexists; cbn; rewrite !Nat.eqb_refl; repeat split; try reflexivity; cbn; unfold vc_inc; rewrite !Nat.eqb_refl; lia. }
          split.
          { intros s Hs; eapply init_stage_ok_vc_mono; [apply Hdone; exact Hs| | | |cbn; rewrite Nat.eqb_refl; apply vc_inc_ge]; cbn;
              try (intros _; destruct (Nat.eqb_spec (m_raw rp s) (m_full k)); [unfold m_raw, m_full in *; lia|reflexivity]);
              try (destruct (Nat.eqb_spec (m_full s) (m_full k)); [unfold m_full in *; lia|reflexivity]);
              try (destruct (Nat.eqb_spec (m_empty rp s) (m_full k)); [unfold m_empty, m_full in *; lia|reflexivity]). }
          intros m Hm Hms; cbn; rewrite (proj2 (Nat.eqb_neq _ _) Hm); apply Hnone; exact Hms.
        * (* IMbarEmpty k *)
          destruct Hipc as (Hklt & Hfk & Hdone & Hnone).
          injection Hpr as Ea Erest; subst a rest.
          assert (Hawf : act_wf st (ActMbarInit (pcr_init_role rp) (m_empty rp k) (128 * pcr_n_cons rp)) = true).
          { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok; rewrite Hnr, Hth, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; unfold n_roles; lia. }
          assert (Harrnz : (128 * pcr_n_cons rp =? 0) = false) by (apply Nat.eqb_neq; lia).
          assert (Hmnone : es_mbars st (m_empty rp k) = None) by (apply Hnone; [unfold m_full, m_empty; lia|intros s Hs; unfold m_full, m_empty, m_raw; repeat split; lia]).
          split.
          { unfold epoch_step_outcome; rewrite Hawf; cbn; rewrite Harrnz, Hmnone; discriminate. }
          intros st' Hst'; rewrite epoch_step_unfold_wf in Hst' by exact Hawf; cbn in Hst'; rewrite Harrnz, Hmnone in Hst'; injection Hst' as <-.
          left; unfold init_inv; cbn.
          split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Huf|]]]].
          split; [exact Hbr|split; [exact Hsl|]].
          split. { intros q; destruct (Nat.eqb_spec q (pcr_init_role rp)) as [->|]; cbn; apply Hq. }
          split. { intros q Hqge; unfold set_prog; destruct (Nat.eqb_spec q (pcr_init_role rp)); [unfold n_roles in *; lia|apply Hhi; exact Hqge]. }
          split. { intros q Hqlt Hqne; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hqne); apply Hoth; assumption. }
          destruct (pcr_conv_mode rp) eqn:Ecm.
          -- exists (IMbarRaw k). split.
             { unfold set_prog, init_role_prog; rewrite Nat.eqb_refl; cbn [app]; reflexivity. }
             split; [exact Hklt|split; [reflexivity|split; [|split; [|split]]]].
             ++ eapply init_mbar_ok_vc_mono; [exact Hfk|cbn; destruct (Nat.eqb_spec (m_full k) (m_empty rp k)); [unfold m_full, m_empty in *; lia|reflexivity]|cbn; rewrite Nat.eqb_refl; apply vc_inc_ge].
             ++ eexists; cbn; rewrite !Nat.eqb_refl; repeat split; try reflexivity; cbn; unfold vc_inc; rewrite !Nat.eqb_refl; lia.
             ++ intros s Hs; eapply init_stage_ok_vc_mono; [apply Hdone; exact Hs| | | |cbn; rewrite Nat.eqb_refl; apply vc_inc_ge]; cbn;
                  try (intros _; destruct (Nat.eqb_spec (m_raw rp s) (m_empty rp k)); [unfold m_raw, m_empty in *; lia|reflexivity]);
                  try (destruct (Nat.eqb_spec (m_full s) (m_empty rp k)); [unfold m_full, m_empty in *; lia|reflexivity]);
                  try (destruct (Nat.eqb_spec (m_empty rp s) (m_empty rp k)); [unfold m_empty in *; lia|reflexivity]).
             ++ intros m Hm1 Hm2 Hms; cbn; rewrite (proj2 (Nat.eqb_neq _ _) Hm2); apply Hnone; assumption.
          -- destruct (Nat.lt_ge_cases (S k) (pcr_R rp)) as [Hsk|Hsk].
             ++ exists (IMbarFull (S k)). split.
                { unfold set_prog, init_role_prog; rewrite Nat.eqb_refl; cbn [app]; reflexivity. }
                split; [exact Hsk|split].
                ** intros s Hs; destruct (Nat.eq_dec s k) as [->|Hne_sk].
                   --- split; [eapply init_mbar_ok_vc_mono; [exact Hfk|cbn; destruct (Nat.eqb_spec (m_full k) (m_empty rp k)); [unfold m_full, m_empty in *; lia|reflexivity]|cbn; rewrite Nat.eqb_refl; apply vc_inc_ge]|split; [eexists; cbn; rewrite !Nat.eqb_refl; repeat split; try reflexivity; cbn; unfold vc_inc; rewrite !Nat.eqb_refl; lia|intros E; congruence]].
                   --- eapply init_stage_ok_vc_mono; [apply Hdone; lia| | | |cbn; rewrite Nat.eqb_refl; apply vc_inc_ge]; cbn;
                         try (intros E; congruence);
                         try (destruct (Nat.eqb_spec (m_full s) (m_empty rp k)); [unfold m_full, m_empty in *; lia|reflexivity]);
                         try (destruct (Nat.eqb_spec (m_empty rp s) (m_empty rp k)); [unfold m_empty in *; lia|reflexivity]).
                ** intros m Hm; cbn.
                   assert (Hmek : m <> m_empty rp k) by (destruct (Hm k ltac:(lia)) as (_ & H2 & _); exact H2).
                   rewrite (proj2 (Nat.eqb_neq _ _) Hmek); apply Hnone; [destruct (Hm k ltac:(lia)) as (H1 & _); exact H1|intros s Hs; apply Hm; lia].
             ++ exists IFence. split.
                { unfold set_prog, init_role_prog; rewrite Nat.eqb_refl; cbn [app]; replace (S k) with (pcr_R rp) by lia; rewrite mbar_init_from_done; reflexivity. }
                split.
                ** intros s Hs; destruct (Nat.eq_dec s k) as [->|Hne_sk].
                   --- split; [eapply init_mbar_ok_vc_mono; [exact Hfk|cbn; destruct (Nat.eqb_spec (m_full k) (m_empty rp k)); [unfold m_full, m_empty in *; lia|reflexivity]|cbn; rewrite Nat.eqb_refl; apply vc_inc_ge]|split; [eexists; cbn; rewrite !Nat.eqb_refl; repeat split; try reflexivity; cbn; unfold vc_inc; rewrite !Nat.eqb_refl; lia|intros E; congruence]].
                   --- eapply init_stage_ok_vc_mono; [apply Hdone; lia| | | |cbn; rewrite Nat.eqb_refl; apply vc_inc_ge]; cbn;
                         try (intros E; congruence);
                         try (destruct (Nat.eqb_spec (m_full s) (m_empty rp k)); [unfold m_full, m_empty in *; lia|reflexivity]);
                         try (destruct (Nat.eqb_spec (m_empty rp s) (m_empty rp k)); [unfold m_empty in *; lia|reflexivity]).
                ** intros m Hm; cbn.
                   assert (Hmek : m <> m_empty rp k) by (destruct (Hm k ltac:(lia)) as (_ & H2 & _); exact H2).
                   rewrite (proj2 (Nat.eqb_neq _ _) Hmek); apply Hnone; [destruct (Hm k ltac:(lia)) as (H1 & _); exact H1|intros s Hs; apply Hm; lia].
        * (* IMbarRaw k *)
          destruct Hipc as (Hklt & Ecm & Hfk & Hek & Hdone & Hnone).
          injection Hpr as Ea Erest; subst a rest.
          assert (Hawf : act_wf st (ActMbarInit (pcr_init_role rp) (m_raw rp k) 1) = true).
          { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok; rewrite Hnr, Hth, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; unfold n_roles; lia. }
          assert (Hmnone : es_mbars st (m_raw rp k) = None) by (apply Hnone; [unfold m_full, m_raw; lia|unfold m_empty, m_raw; lia|intros s Hs; unfold m_full, m_empty, m_raw; repeat split; lia]).
          split.
          { unfold epoch_step_outcome; rewrite Hawf; cbn; rewrite Hmnone; discriminate. }
          intros st' Hst'; rewrite epoch_step_unfold_wf in Hst' by exact Hawf; cbn in Hst'; rewrite Hmnone in Hst'; injection Hst' as <-.
          left; unfold init_inv; cbn.
          split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Huf|]]]].
          split; [exact Hbr|split; [exact Hsl|]].
          split. { intros q; destruct (Nat.eqb_spec q (pcr_init_role rp)) as [->|]; cbn; apply Hq. }
          split. { intros q Hqge; unfold set_prog; destruct (Nat.eqb_spec q (pcr_init_role rp)); [unfold n_roles in *; lia|apply Hhi; exact Hqge]. }
          split. { intros q Hqlt Hqne; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hqne); apply Hoth; assumption. }
          assert (Hst_up : forall s, s < S k ->
            init_stage_ok (upd_mbar (upd_role st (pcr_init_role rp) (set_role_vc (es_roles st (pcr_init_role rp)) (vc_inc (pcr_init_role rp) (rs_vc (es_roles st (pcr_init_role rp))))))
                                    (m_raw rp k) (mk_mbar_record 1 (pcr_init_role rp) (vc_inc (pcr_init_role rp) (rs_vc (es_roles st (pcr_init_role rp)))) false 0 0 0 0 0 vc_empty [] (fun _ => None))) s false).
          { intros s Hs; destruct (Nat.eq_dec s k) as [->|Hne_sk].
            - split; [eapply init_mbar_ok_vc_mono; [exact Hfk|cbn; destruct (Nat.eqb_spec (m_full k) (m_raw rp k)); [unfold m_full, m_raw in *; lia|reflexivity]|cbn; rewrite Nat.eqb_refl; apply vc_inc_ge]|split; [eapply init_mbar_ok_vc_mono; [exact Hek|cbn; destruct (Nat.eqb_spec (m_empty rp k) (m_raw rp k)); [unfold m_empty, m_raw in *; lia|reflexivity]|cbn; rewrite Nat.eqb_refl; apply vc_inc_ge]|intros _; eexists; cbn; rewrite !Nat.eqb_refl; repeat split; try reflexivity; cbn; unfold vc_inc; rewrite !Nat.eqb_refl; lia]].
            - eapply init_stage_ok_vc_mono; [apply Hdone; lia| | | |cbn; rewrite Nat.eqb_refl; apply vc_inc_ge]; cbn;
                try (intros _; destruct (Nat.eqb_spec (m_raw rp s) (m_raw rp k)); [unfold m_raw in *; lia|reflexivity]);
                try (destruct (Nat.eqb_spec (m_full s) (m_raw rp k)); [unfold m_full, m_raw in *; lia|reflexivity]);
                try (destruct (Nat.eqb_spec (m_empty rp s) (m_raw rp k)); [unfold m_empty, m_raw in *; lia|reflexivity]). }
          assert (Hmn_up : forall m, mbar_not_in_prefix (S k) m ->
            es_mbars (upd_mbar (upd_role st (pcr_init_role rp) (set_role_vc (es_roles st (pcr_init_role rp)) (vc_inc (pcr_init_role rp) (rs_vc (es_roles st (pcr_init_role rp))))))
                               (m_raw rp k) (mk_mbar_record 1 (pcr_init_role rp) (vc_inc (pcr_init_role rp) (rs_vc (es_roles st (pcr_init_role rp)))) false 0 0 0 0 0 vc_empty [] (fun _ => None))) m = None).
          { intros m Hm; cbn.
            destruct (Hm k ltac:(lia)) as (H1 & H2 & H3).
            rewrite (proj2 (Nat.eqb_neq _ _) (H3 Ecm)). apply Hnone; [exact H1|exact H2|intros s Hs; apply Hm; lia]. }
          destruct (Nat.lt_ge_cases (S k) (pcr_R rp)) as [Hsk|Hsk].
          -- exists (IMbarFull (S k)); split; [unfold set_prog, init_role_prog; rewrite Nat.eqb_refl; reflexivity|split; [exact Hsk|split; [exact Hst_up|exact Hmn_up]]].
          -- exists IFence; split; [unfold set_prog, init_role_prog; rewrite Nat.eqb_refl; replace (S k) with (pcr_R rp) by lia; rewrite mbar_init_from_done; reflexivity|split; [intros s Hs; apply Hst_up; lia|intros m Hm; apply Hmn_up; intros s Hs; apply Hm; lia]].
        * (* IFence *)
          destruct Hipc as (Hdone & Hnone). injection Hpr as Ea Erest; subst a rest.
          assert (Hawf : act_wf st (ActFenceMbarInit (pcr_init_role rp)) = true).
          { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok; rewrite Hnr, Hth, layout_ok_pc by exact Hwf; apply Nat.ltb_lt; unfold n_roles; lia. }
          split; [unfold epoch_step_outcome; rewrite Hawf; cbn; discriminate|].
          intros st' Hst'; rewrite epoch_step_unfold_wf in Hst' by exact Hawf; cbn in Hst'; injection Hst' as <-.
          left; unfold init_inv; cbn.
          split; [exact Hnr|split; [exact Hns|split; [exact Hth|split; [exact Huf|]]]].
          split; [exact Hbr|split; [exact Hsl|split; [exact Hq|]]].
          split. { intros q Hqge; unfold set_prog; destruct (Nat.eqb_spec q (pcr_init_role rp)); [unfold n_roles in *; lia|apply Hhi; exact Hqge]. }
          split. { intros q Hqlt Hqne; unfold set_prog; rewrite (proj2 (Nat.eqb_neq _ _) Hqne); apply Hoth; assumption. }
          exists IBar. split.
          { unfold set_prog, init_role_prog; rewrite Nat.eqb_refl; reflexivity. }
          split.
          -- intros s Hs; destruct (Hdone s Hs) as [(mbf & Ef & A1 & A2 & _ & _ & A5 & A6 & A7 & A8 & A9 & A10 & A11)
                                                    ((mbe & Ee & B1 & B2 & _ & _ & B5 & B6 & B7 & B8 & B9 & B10 & B11) & Hraw)].
             split; [unfold init_mbar_ok; cbn [es_mbars]; rewrite Ef, A2, Nat.eqb_refl; eexists; split; [reflexivity|cbn; repeat split; try assumption; lia]|split; [unfold init_mbar_ok; cbn [es_mbars]; rewrite Ee, B2, Nat.eqb_refl; eexists; split; [reflexivity|cbn; repeat split; try assumption; lia]|]].
             intros Ecm; destruct (Hraw Ecm) as (mbr & Er & C1 & C2 & _ & _ & C5 & C6 & C7 & C8 & C9 & C10 & C11).
             unfold init_mbar_ok; cbn [es_mbars]; rewrite Er, C2, Nat.eqb_refl; eexists; split; [reflexivity|cbn; repeat split; try assumption; lia].
          -- intros m Hm; rewrite Hnone by exact Hm; reflexivity.
        * (* IBar: act_role = None contradicts Har *)
          injection Hpr as <- _; discriminate.
      + (* Non-init role *)
        destruct (Hoth r Hr Hne) as (rem & Hsc & Hpr0). rewrite Hpr0 in Hpr.
        destruct rem as [|a1 rem]; cbn in Hpr; [injection Hpr as <- _; discriminate|].
        injection Hpr as -> <-; cbn in Hsc; apply andb_prop in Hsc as [Ha Hrem].
        destruct (sc_step_ok st r a Hnr Hth Hr Ha) as (Hawf & st1 & Hst1 & E1 & E2 & E3 & E4 & E5 & E6 & _ & E7 & E8 & E9 & _).
        { intros rg _; destruct (Hq r) as (Q1 & _ & Q3 & _); apply reg_in_flight_nil; assumption. }
        split.
        { unfold epoch_step_outcome; rewrite Hawf; rewrite epoch_step_unfold_wf in Hst1 by exact Hawf; cbn; destruct a; try discriminate; rewrite Hst1; discriminate. }
        intros st' Hst'; rewrite Hst1 in Hst'; injection Hst' as <-.
        left; unfold init_inv.
        split; [congruence|split; [congruence|split; [congruence|split; [congruence|]]]].
        split; [intros b; rewrite E6; apply Hbr|split; [intros s; rewrite E4; apply Hsl|]].
        split. { intros q; destruct (E8 q) as (_ & Q1 & Q2 & Q3 & Q4 & Q5); rewrite Q1, Q2, Q3, Q4, Q5; apply Hq. }
        split. { intros q Hqge; unfold set_prog; destruct (Nat.eqb_spec q r); [lia|apply Hhi; exact Hqge]. }
        split.
        { intros q Hqlt Hqne; unfold set_prog; destruct (Nat.eqb_spec q r) as [->|Hqnr].
          - exists rem; split; [exact Hrem|reflexivity].
          - apply Hoth; assumption. }
        exists ipc. split.
        { unfold set_prog; destruct (Nat.eqb_spec (pcr_init_role rp) r); [congruence|exact Hirp]. }
        assert (Hvc_ir : rs_vc (es_roles st1 (pcr_init_role rp)) (pcr_init_role rp) = rs_vc (es_roles st (pcr_init_role rp)) (pcr_init_role rp))
          by (destruct (E8 (pcr_init_role rp)) as [Ev _]; rewrite Ev; reflexivity).
        destruct ipc as [rem0|k|k|k| |].
        * destruct Hipc as [H1 H2]; split; [exact H1|intros m; rewrite E5; apply H2].
        * destruct Hipc as (H1 & H2 & H3); split; [exact H1|split; [intros s Hs; eapply init_stage_ok_vc_mono; [apply H2; exact Hs|rewrite E5; reflexivity|rewrite E5; reflexivity|intros _; rewrite E5; reflexivity|lia]|intros m Hm; rewrite E5; apply H3; exact Hm]].
        * destruct Hipc as (H1 & H2 & H3 & H4); split; [exact H1|split; [eapply init_mbar_ok_vc_mono; [exact H2|rewrite E5; reflexivity|lia]|split; [intros s Hs; eapply init_stage_ok_vc_mono; [apply H3; exact Hs|rewrite E5; reflexivity|rewrite E5; reflexivity|intros _; rewrite E5; reflexivity|lia]|intros m Hm1 Hm2; rewrite E5; apply H4; assumption]]].
        * destruct Hipc as (H1 & Hcm & H2 & H3 & H4 & H5); split; [exact H1|split; [exact Hcm|split; [eapply init_mbar_ok_vc_mono; [exact H2|rewrite E5; reflexivity|lia]|split; [eapply init_mbar_ok_vc_mono; [exact H3|rewrite E5; reflexivity|lia]|split; [intros s Hs; eapply init_stage_ok_vc_mono; [apply H4; exact Hs|rewrite E5; reflexivity|rewrite E5; reflexivity|intros _; rewrite E5; reflexivity|lia]|intros m Hm1 Hm2 Hm3; rewrite E5; apply H5; assumption]]]]].
        * destruct Hipc as (H1 & H2); split; [intros s Hs; eapply init_stage_ok_vc_mono; [apply H1; exact Hs|rewrite E5; reflexivity|rewrite E5; reflexivity|intros _; rewrite E5; reflexivity|lia]|intros m Hm; rewrite E5; apply H2; exact Hm].
        * destruct Hipc as (H1 & H2); split; [intros s Hs; eapply init_stage_ok_vc_mono; [apply H1; exact Hs|rewrite E5; reflexivity|rewrite E5; reflexivity|intros _; rewrite E5; reflexivity|lia]|intros m Hm; rewrite E5; apply H2; exact Hm].
    - (* ReadyBar: transitions InitPhase -> MainPhase! *)
      destruct ps as [|r0 ps0]; [congruence|].
      destruct (Hall r0 (or_introl eq_refl)) as (rest0 & Hpr0).
      destruct (init_inv_head_bar st p r0 b (r0 :: ps0) n rest0 Hinv Hpr0) as (_ & -> & E_ps & -> & _ & _).
      assert (Hir_in : In (pcr_init_role rp) (all_roles rp)) by (unfold all_roles; apply in_seq; unfold n_roles; lia).
      rewrite <- E_ps in Hir_in. destruct (Hall (pcr_init_role rp) Hir_in) as (rest_ir & Hpr_ir).
      destruct (init_inv_head_bar st p (pcr_init_role rp) 0 (r0 :: ps0) (total_threads rp) rest_ir Hinv Hpr_ir)
        as (_ & _ & _ & _ & _ & Hmb_all).
      destruct (Hmb_all eq_refl) as (Hmb_ok & Hmb_none).
      pose proof Hinv as Hinv0.
      destruct Hinv as (Hnr & Hns & Hth & Huf & Hbr & Hsl & Hq & Hhi & _).
      assert (Hawf : act_wf st (ActBarSync 0 (r0 :: ps0) (total_threads rp)) = true)
        by (rewrite E_ps; apply (act_wf_bar0 rp Hwf st Hnr Hth)).
      split.
      { unfold epoch_step_outcome; rewrite Hawf; cbn. rewrite (bar_ok_fresh st 0 (r0 :: ps0) (total_threads rp) (Hbr 0)); discriminate. }
      intros st' Hst'. rewrite epoch_step_unfold_wf in Hst' by exact Hawf.
      cbn [epoch_step_core] in Hst'. rewrite (bar_ok_fresh st 0 _ _ (Hbr 0)), (bar_bind_fresh st 0 _ _ (Hbr 0)) in Hst'.
      injection Hst' as <-. rewrite E_ps in *.
      right; unfold main_inv.
      set (st_b := upd_bar st 0 (all_roles rp, total_threads rp)).
      assert (Hbq : forall r,
        rs_wgmma_queue (es_roles (bar_sync_apply st_b (all_roles rp)) r) = rs_wgmma_queue (es_roles st r) /\
        rs_wgmma_pending_smem (es_roles (bar_sync_apply st_b (all_roles rp)) r) = rs_wgmma_pending_smem (es_roles st r) /\
        rs_wgmma_pending_regs (es_roles (bar_sync_apply st_b (all_roles rp)) r) = rs_wgmma_pending_regs (es_roles st r) /\
        rs_bulk_queue (es_roles (bar_sync_apply st_b (all_roles rp)) r) = rs_bulk_queue (es_roles st r) /\
        rs_bulk_pending (es_roles (bar_sync_apply st_b (all_roles rp)) r) = rs_bulk_pending (es_roles st r) /\
        es_slots (bar_sync_apply st_b (all_roles rp)) = es_slots st /\
        es_mbars (bar_sync_apply st_b (all_roles rp)) = es_mbars st /\
        es_bars (bar_sync_apply st_b (all_roles rp)) = es_bars st_b /\
        es_unfenced (bar_sync_apply st_b (all_roles rp)) = es_unfenced st /\
        es_n_roles (bar_sync_apply st_b (all_roles rp)) = es_n_roles st /\
        es_n_slots (bar_sync_apply st_b (all_roles rp)) = es_n_slots st /\
        es_role_threads (bar_sync_apply st_b (all_roles rp)) = es_role_threads st).
      { intros r; destruct (bar_sync_keeps_queues st_b (all_roles rp) r) as (K1 & K2 & K3 & K4 & K5 & _ & K7 & K8 & K9 & K10 & K11);
          destruct (bar_sync_keeps_bulk_syncs st_b (all_roles rp) r) as (B1 & B2 & _);
          unfold st_b in *; cbn in *; repeat split; assumption. }
      destruct (Hbq 0) as (_ & _ & _ & _ & _ & Esl & Emb & Ebr & Euf & Enr & Ens & Eth).
      split; [congruence|split; [congruence|split; [congruence|]]].
      split; [rewrite Ebr; unfold st_b; cbn; reflexivity|].
      split. { unfold prod_bar_ok; intros _; left; rewrite Ebr; unfold st_b, prod_bar; cbn; apply Hbr. }
      split.
      { intros r Hr; unfold pass_barrier.
        destruct (nat_in_list r (all_roles rp)) eqn:Ein; [apply nat_in_list_true_iff in Ein; unfold all_roles in Ein; apply in_seq in Ein; lia|apply Hhi; exact Hr]. }
      split; [destruct (Hbq (prod_role rp)) as (Q1 & Q2 & Q3 & Q4 & Q5 & _); rewrite Q1, Q2, Q3, Q4, Q5; apply Hq|].
      split; [intros m Hm; rewrite Emb; apply Hmb_none; exact Hm|].
      exists (prod_chunk_start 0), (fun c => cons_chunk_start c 0).
      assert (Hpass_r : forall r, r < n_roles rp -> pass_barrier p (all_roles rp) r = role_main_acts rp P r).
      { intros r Hr. unfold pass_barrier.
        assert (Hin : In r (all_roles rp)) by (unfold all_roles; apply in_seq; lia).
        rewrite (proj2 (nat_in_list_true_iff r (all_roles rp)) Hin).
        destruct (Hall r Hin) as (restr & Hpr_r).
        destruct (init_inv_head_bar st p r 0 (all_roles rp) (total_threads rp) restr Hinv0 Hpr_r) as (_ & _ & _ & _ & -> & _).
        rewrite Hpr_r; reflexivity. }
      split; [intros s x _ _ Hpx; rewrite Esl, Hsl in Hpx; discriminate|].
      split; [intros r x Hin; rewrite Euf, Huf in Hin; destruct Hin|].
      split. { rewrite Hpass_r by (unfold prod_role, n_roles; lia). rewrite role_main_prod, prod_chunk_start_prog by lia; reflexivity. }
      split; [apply prod_chunk_start_wf; lia|].
      split.
      { intros c Hc. split; [rewrite Hpass_r, role_main_cons, cons_chunk_start_prog by (unfold n_roles; lia); reflexivity|].
        split; [apply cons_chunk_start_wf; lia|].
        destruct (Hbq c) as (Q1 & Q2 & Q3 & Q4 & Q5 & _); destruct (Hq c) as (Q1' & Q2' & Q3' & Q4' & Q5').
        split.
        - unfold cons_chunk_start, cons_tail_start; destruct (Nat.ltb_spec 0 (pcp_total P));
            [|destruct (pcr_trailing_bar rp)]; cbn [cons_queue_ok has_prev_of]; rewrite Q1, Q2, Q3, Q1', Q2', Q3'; repeat split.
        - split; [intros x Hin; rewrite Euf, Huf in Hin; destruct Hin|].
          split; [|split].
          + unfold cons_vote_ok; destruct (pcr_vote_slot rp c) as [vs|]; [|exact I].
            unfold cons_chunk_start, cons_tail_start; destruct (Nat.ltb_spec 0 (pcp_total P)); [|destruct (pcr_trailing_bar rp)];
              unfold cons_vote_idle; rewrite Esl, Hsl; cbn; repeat split.
          + unfold cons_bulk_ok, cons_chunk_start, cons_tail_start; destruct (Nat.ltb_spec 0 (pcp_total P)); [|destruct (pcr_trailing_bar rp)];
              (rewrite Q4, Q5, Q4', Q5'; split; [reflexivity|split; [reflexivity|intros x _; unfold bulk_slot_idle; rewrite Esl, Hsl; cbn; split; [reflexivity|split; [discriminate|split; [exact I|intros ? ? []]]]]]).
          + intros _; left; rewrite Ebr; unfold st_b, cons_bar; cbn; apply Hbr. }
      split.
      { intros c Hc. destruct (prod_chunk_start_counters 0 0 ltac:(lia)) as (_ & _ & _ & _ & ->).
        destruct (cons_chunk_start_counters c 0 0 ltac:(lia)) as (_ & _ & ->). reflexivity. }
      intros s Hs.
      destruct (Hmb_ok s Hs) as [(mbf & Ef & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11)
                                 ((mbe & Ee & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11) & Hraw)].
      exists mbf, mbe. rewrite Emb, Ef, Ee.
      split; [reflexivity|split; [reflexivity|]].
      split; [exact F1|split; [exact F2|split; [exact F3|]]].
      split; [exact E1|split; [exact E2|split; [exact E3|]]].
      assert (Hbar_vc : forall r, r < n_roles rp ->
        rs_vc (es_roles st (pcr_init_role rp)) (pcr_init_role rp) <=
        rs_vc (es_roles (bar_sync_apply st_b (all_roles rp)) r) (pcr_init_role rp)).
      { intros r Hr.
        pose proof (bar_sync_vc_ge st_b (all_roles rp) r (pcr_init_role rp)
                      (proj2 (in_seq (n_roles rp) 0 r) ltac:(unfold n_roles in *; lia))
                      (proj2 (in_seq (n_roles rp) 0 (pcr_init_role rp)) ltac:(unfold n_roles in *; lia))) as Hge.
        exact Hge. }
      split; [intros r Hr; pose proof (Hbar_vc r Hr); split; lia|].
      destruct (prod_chunk_start_counters 0 s ltac:(lia)) as (Hps0 & Hpe0 & Hprp0 & Hpf0 & _).
      rewrite rev_of_0 in Hps0, Hpe0, Hprp0, Hpf0 by exact HR.
      assert (Hcp0 : forall c, c_pass_of (cons_chunk_start c 0) s = 0)
        by (intros c; destruct (cons_chunk_start_counters c 0 s ltac:(lia)) as [-> _]; apply rev_of_0; exact HR).
      assert (Hca0 : forall c, c_arr_of (cons_chunk_start c 0) s = 0)
        by (intros c; destruct (cons_chunk_start_counters c 0 s ltac:(lia)) as (_ & -> & _);
            cbn [has_prev_of]; rewrite andb_false_r; apply rev_of_0; exact HR).
      split. { intros c Hc; rewrite F5, E5, Hps0, Hpe0, Hprp0, Hpf0, Hcp0, Hca0; lia. }
      split; [intros ph Hlt; lia|split; [intros ph cvc Hcv; rewrite F11 in Hcv; discriminate|split; [intros ph Hlt; lia|]]].
      split. { rewrite E6, count_cons_arr_zero; [lia|intros c Hc; rewrite Hca0; lia]. }
      split; [exact E7|split; [exact E8|split; [exact E9|split; [exact E10|]]]].
      assert (Hcl0 : stage_closed_slots (bar_sync_apply st_b (all_roles rp)) mbf s).
      { intros x Hx; rewrite Esl, Hsl; cbn [sl_owner sl_writer sl_proxy empty_slot_record owner_eq_wgmma]; split.
        - intros c Hc; destruct (Hbq c) as (Q1 & Q2 & _); destruct (Hq c) as (Q1' & Q2' & _);
            unfold wgq_of; rewrite Q1, Q2, Q1', Q2'; reflexivity.
        - split; [intros _; auto|intros ph0 Hph; lia]. }
      split.
      { destruct (pcr_conv_mode rp) eqn:Ecm.
        - split; [lia|split; [exact F6|split; [exact F7|split; [exact F8|split; [exact F9|split; [exact F10|]]]]]].
          destruct (Hraw eq_refl) as (mbr & Er & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11).
          exists mbr; rewrite Er.
          split; [reflexivity|split; [exact R1|split; [exact R2|split; [exact R3|]]]].
          split; [intros r Hr; pose proof (Hbar_vc r Hr); lia|].
          split; [lia|split; [lia|]].
          split; [intros ph Hlt; lia|split; [intros ph cvc Hcv; rewrite R11 in Hcv; discriminate|]].
          split; [intros ph cvc Hlt; rewrite Hprp0 in Hlt; lia|].
          split; [unfold prod_chunk_start, prod_tail_start; destruct (0 <? pcp_total P); [exact I|destruct (pcr_trailing_bar rp); exact I]|].
          split; [intros _; split; [exact R6|split; [exact R7|split; [exact R8|split; [exact R9|split; [exact R10|split; [intros _; exact Hcl0|intros Hlt; lia]]]]]]|intros Hlt; lia].
        - split; [unfold prod_chunk_start, prod_tail_start; destruct (0 <? pcp_total P); [exact I|destruct (pcr_trailing_bar rp); exact I]|].
          split; [intros _; split; [exact F6|split; [exact F7|split; [exact F8|split; [exact F9|exact Hcl0]]]]|intros Hlt; lia]. }
      split; [intros c ph cvc Hc Hlt; rewrite Hcp0 in Hlt; lia|].
      split; [intros ph cvc Hlt; lia|].
      split; [intros c ph cvc Hc _ Hca; rewrite Hca0 in Hca; lia|].
      split; [intros ph cvce Hlt; rewrite Hps0 in Hlt; lia|].
      intros _ x rr re Hx Hin; rewrite Esl, Hsl in Hin; destruct Hin.
    - (* ReadyCluster: impossible *)
      destruct ps as [|r0 ps0]; [congruence|].
      destruct (Hall r0 (or_introl eq_refl)) as (rest0 & Hpr0).
      exfalso; exact (init_inv_head_cluster st p r0 (r0 :: ps0) n rest0 Hinv Hpr0).
    - (* ReadyTma: impossible in init phase *)
      exfalso; exact (init_inv_no_tma st p' m mb Hinv Em Hlt).
  Qed.

End SafeProof.

