(** * Parameterized Two-Ring Consumer-Rounding WGMMA Specification (KCert #1706 Wave 3)

    Covers all 7 modes of [emit/WgmmaWideGemmPrinter.v] (NN/TN [wide], [wide-pair], [wide-n128],
    [wide-n128-store], [wide-split], 2-CTA cluster [wide-n128-multicast], 2-CTA cluster
    [wide-n128-multicast-store]) and [core/WgmmaWidePointwiseFusion.v]:
    - Both 1-CTA ([tr_clustered = false]) and 2-CTA doubled-id cluster ([tr_clustered = true]);
    - Raw TMA ring of depth [tr_SR >= 2] (local [rawA, rawB0] in 1-CTA; local [rawA] +
      multicast [rawB_k] in 2-CTA) with consumer local + warp-lead remote empty-mbarrier arrives;
    - Consumer-rounded operand ring of depth [tr_OP] (2 for single/multicast with [bar1] after
      [wait_group 1]; 3 for split with no [bar1] after [wait_group 1] and optional [wait_group 0]
      promotion every 8 chunks + last chunk);
    - Double-buffered tile guard votes ([voteA/B (t mod 2)], 4 warps, gen = S t, elected = false);
    - Optional consumer-private bulk-store epilogue ([TrEpiBulk] on [bulk_c] with [cons_bar c]
      and trailing [ActBulkWait r 0]);
    - Producer tail drain loop over [SR] empty mbarriers and closing cluster barrier.

    Provides [tr_params], [tr_wf], [tr_program], [tr_program_ok], [tr_role_lists], [tr_progs],
    [tr_st0], [tr_layout], and the complete proof [tr_program_wf] of [PtxClusterWf.cluster_wf].

    Definitions and proofs only; no hardware hypothesis, no axiom. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxClusterSched PtxClusterPhases PtxClusterWf.
From Kcert.Analyses.staged Require Import MbarPhaseSound PhasedRingDef ClusterLower ClusterDirectDef.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Arguments Nat.div _ _ : simpl never.
Local Arguments Nat.modulo _ _ : simpl never.

(** ** 1. Parameters and Canonical Layout *)

Record tr_params : Type := mk_tr_params {
  tr_clustered : bool;
  tr_SR        : nat;
  tr_OP        : nat;
  tr_split     : bool;
  tr_store     : bool;
  tr_AR        : list reg_id
}.

Record tr_wf (tp : tr_params) : Prop := {
  tr_HSR : 2 <= tr_SR tp;
  tr_HOP : tr_OP tp = if tr_split tp then 3 else 2
}.

Definition tr_n_ctas (tp : tr_params) : nat := if tr_clustered tp then 2 else 1.
Definition tr_n_roles_cta : nat := 3.
Definition tr_n_bars_cta : nat := 4.
Definition tr_n_mbars_cta (tp : tr_params) : nat := 2 * tr_SR tp.
Definition tr_cta_threads : nat := 384.

(** Pairwise disjoint local slot IDs within one CTA ([< tr_S tp]). *)
Definition tr_rawA_loc (tp : tr_params) (r : nat) : slot_id := r.
Definition tr_rawB0_loc (tp : tr_params) (r : nat) : slot_id := tr_SR tp + r.
Definition tr_rawB1_loc (tp : tr_params) (r : nat) : slot_id := 2 * tr_SR tp + r.
Definition tr_rawB_of_loc (tp : tr_params) (k r : nat) : slot_id :=
  if k =? 0 then tr_rawB0_loc tp r else tr_rawB1_loc tp r.

Definition tr_op_base (tp : tr_params) : nat := 3 * tr_SR tp.
Definition tr_opA0_loc (tp : tr_params) (s : nat) : slot_id := tr_op_base tp + s.
Definition tr_opA1_loc (tp : tr_params) (s : nat) : slot_id := tr_op_base tp + tr_OP tp + s.
Definition tr_opB0_loc (tp : tr_params) (s : nat) : slot_id := tr_op_base tp + 2 * tr_OP tp + s.
Definition tr_opB1_loc (tp : tr_params) (s : nat) : slot_id := tr_op_base tp + 3 * tr_OP tp + s.
Definition tr_opA_loc (tp : tr_params) (c s : nat) : slot_id :=
  if c =? 0 then tr_opA0_loc tp s else tr_opA1_loc tp s.
Definition tr_opB_loc (tp : tr_params) (c s : nat) : slot_id :=
  if c =? 0 then tr_opB0_loc tp s else tr_opB1_loc tp s.

Definition tr_vote_base (tp : tr_params) : nat := 3 * tr_SR tp + 4 * tr_OP tp.
Definition tr_voteA0_loc (tp : tr_params) (p : nat) : slot_id := tr_vote_base tp + p.
Definition tr_voteB0_loc (tp : tr_params) (p : nat) : slot_id := tr_vote_base tp + 2 + p.
Definition tr_voteA1_loc (tp : tr_params) (p : nat) : slot_id := tr_vote_base tp + 4 + p.
Definition tr_voteB1_loc (tp : tr_params) (p : nat) : slot_id := tr_vote_base tp + 6 + p.
Definition tr_voteA_loc (tp : tr_params) (c p : nat) : slot_id :=
  if c =? 0 then tr_voteA0_loc tp p else tr_voteA1_loc tp p.
Definition tr_voteB_loc (tp : tr_params) (c p : nat) : slot_id :=
  if c =? 0 then tr_voteB0_loc tp p else tr_voteB1_loc tp p.

Definition tr_bulk_base (tp : tr_params) : nat := 3 * tr_SR tp + 4 * tr_OP tp + 8.
Definition tr_bulk_loc (tp : tr_params) (c : nat) : slot_id := tr_bulk_base tp + c.

Definition tr_S (tp : tr_params) : nat := 3 * tr_SR tp + 4 * tr_OP tp + 10.

Definition tr_raw_stage_slots (tp : tr_params) (r : nat) : list slot_id :=
  if tr_clustered tp
  then [tr_rawA_loc tp r; tr_rawB0_loc tp r; tr_rawB1_loc tp r]
  else [tr_rawA_loc tp r; tr_rawB0_loc tp r].

Definition tr_op_wgmma_slots (tp : tr_params) (c s : nat) : list slot_id :=
  [tr_opA_loc tp c s; tr_opB0_loc tp s; tr_opB1_loc tp s].

(** Global IDs in CTA [k] (doubled-id encoding when [tr_clustered = true], [k = 0] when 1-CTA). *)
Definition tr_role (k lr : nat) : role_id := k * tr_n_roles_cta + lr.
Definition tr_prod (k : nat) : role_id := tr_role k 2.
Definition tr_slot (tp : tr_params) (k ls : nat) : slot_id := k * tr_S tp + ls.
Definition tr_bulk_slot (tp : tr_params) (k c : nat) : slot_id := tr_slot tp k (tr_bulk_loc tp c).
Definition tr_mfull (tp : tr_params) (k r : nat) : mbar_id := k * tr_n_mbars_cta tp + r.
Definition tr_mempty (tp : tr_params) (k r : nat) : mbar_id := k * tr_n_mbars_cta tp + tr_SR tp + r.
Definition tr_bar (k b : nat) : bar_id := k * tr_n_bars_cta + b.
Definition tr_bar0_id (k : nat) : bar_id := tr_bar k 0.
Definition tr_bar1_id (k : nat) : bar_id := tr_bar k 1.
Definition tr_cons_bar (k c : nat) : bar_id := tr_bar k (2 + c).

Definition tr_cta_roles (k : nat) : list role_id := [tr_role k 0; tr_role k 1; tr_role k 2].
Definition tr_cons_roles (k : nat) : list role_id := [tr_role k 0; tr_role k 1].
Definition tr_bar0 (k : nat) : epoch_action := ActBarSync (tr_bar0_id k) (tr_cta_roles k) tr_cta_threads.
Definition tr_bar1 (k : nat) : epoch_action := ActBarSync (tr_bar1_id k) (tr_cons_roles k) 256.

Definition tr_layout (tp : tr_params) : clayout :=
  mk_clayout tr_n_roles_cta (tr_S tp) (tr_n_mbars_cta tp) tr_n_bars_cta (2 * tr_cta_threads).

Definition tr_threads (_ : role_id) : nat := 128.

Definition tr_st0 (tp : tr_params) : epoch_state :=
  init_epoch_state (tr_n_ctas tp * tr_n_roles_cta) (tr_n_ctas tp * tr_S tp) tr_threads.

Definition tr_empty_arrivals (tp : tr_params) : nat :=
  if tr_clustered tp then 264 else 256.

Definition tr_full_tx (tp : tr_params) : nat :=
  if tr_clustered tp then 3 else 2.

(** ** 2. Abstract Two-Ring Program *)

Inductive tr_epi_item : Type :=
| TrEpiSc (acts : list epoch_action)
| TrEpiBulk (pre_sc wr_sc post_sc : list epoch_action).

Definition tr_epi_item_acts (tp : tr_params) (k c : nat) (it : tr_epi_item) : list epoch_action :=
  let rid := tr_role k c in
  let bslot := tr_bulk_slot tp k c in
  let cbar := tr_cons_bar k c in
  match it with
  | TrEpiSc acts => acts
  | TrEpiBulk pre_sc wr_sc post_sc =>
      pre_sc ++
      [ActBulkWait rid 0;
       ActBarSync cbar [rid] 128] ++
      wr_sc ++
      [ActGenericWrite rid bslot;
       ActFenceProxyAsync rid false;
       ActBarSync cbar [rid] 128;
       ActBulkStoreIssue rid [bslot];
       ActBulkCommit rid] ++
      post_sc
  end.

Definition tr_epi_item_ok (tp : tr_params) (k c : nat) (it : tr_epi_item) : Prop :=
  let rid := tr_role k c in
  match it with
  | TrEpiSc acts => forallb (is_sc_r rid) acts = true
  | TrEpiBulk pre_sc wr_sc post_sc =>
      tr_store tp = true /\
      forallb (is_sc_r rid) pre_sc = true /\
      forallb (is_sc_r rid) wr_sc = true /\
      forallb (is_sc_r rid) post_sc = true
  end.

Definition tr_is_round_rd (tp : tr_params) (k c r : nat) (a : epoch_action) : bool :=
  let rid := tr_role k c in
  is_scx_r (tr_AR tp) rid a ||
  match a with
  | ActGenericRead q x => (q =? rid) && nat_in_list x (map (tr_slot tp k) (tr_raw_stage_slots tp r))
  | _ => false
  end.

Definition tr_is_iss (tp : tr_params) (k c s : nat) (a : epoch_action) : bool :=
  let rid := tr_role k c in
  is_scx_r (tr_AR tp) rid a ||
  match a with
  | ActWgmmaIssue q ss regs =>
      (q =? rid) && negb (match ss with [] => true | _ => false end) && nodupb ss &&
      forallb (fun x => nat_in_list x (map (tr_slot tp k) (tr_op_wgmma_slots tp c s))) ss &&
      forallb (fun rg => nat_in_list rg (tr_AR tp)) regs
  | _ => false
  end.

Definition tr_do_promo (tp : tr_params) (C ck : nat) : bool :=
  tr_split tp && (((S ck) mod 8 =? 0) || (ck =? C - 1)).

Record tr_program : Type := mk_tr_program {
  trp_T : nat;
  trp_C : nat;
  trp_init_sc : nat -> role_id -> list epoch_action;
  trp_prod_pre : nat -> list epoch_action;
  trp_prod_chunk_pre : nat -> nat -> list epoch_action;
  trp_prod_chunk_mid : nat -> nat -> list epoch_action;
  trp_prod_chunk_post : nat -> nat -> list epoch_action;
  trp_prod_tail_pre : nat -> nat -> list epoch_action;
  trp_prod_tail_post : nat -> nat -> list epoch_action;
  trp_prod_post : nat -> list epoch_action;
  trp_cons_pre : nat -> role_id -> list epoch_action;
  trp_cons_tile_pre : nat -> role_id -> nat -> list epoch_action;
  trp_cons_chunk_pre : nat -> role_id -> nat -> nat -> list epoch_action;
  trp_cons_chunk_after_w1 : nat -> role_id -> nat -> nat -> list epoch_action;
  trp_cons_rd_pre : nat -> role_id -> nat -> nat -> list epoch_action;
  trp_cons_rd_mid : nat -> role_id -> nat -> nat -> list epoch_action;
  trp_cons_rd_post : nat -> role_id -> nat -> nat -> list epoch_action;
  trp_cons_chunk_pre_wg : nat -> role_id -> nat -> nat -> list epoch_action;
  trp_cons_chunk_iss : nat -> role_id -> nat -> nat -> list epoch_action;
  trp_cons_chunk_post_wg : nat -> role_id -> nat -> nat -> list epoch_action;
  trp_cons_chunk_promo : nat -> role_id -> nat -> nat -> list epoch_action;
  trp_cons_vote_pre : nat -> role_id -> nat -> list epoch_action;
  trp_cons_vote_post : nat -> role_id -> nat -> list epoch_action;
  trp_cons_tile_epi : nat -> role_id -> nat -> list tr_epi_item;
  trp_cons_post : nat -> role_id -> list epoch_action
}.

Definition tr_mbar_init_acts (tp : tr_params) (k : nat) : list epoch_action :=
  let pr := tr_prod k in
  flat_map (fun r =>
    [ActMbarInit pr (tr_mfull tp k r) 1;
     ActMbarInit pr (tr_mempty tp k r) (tr_empty_arrivals tp)]) (seq 0 (tr_SR tp)) ++
  [ActFenceMbarInit pr].

Definition tr_prod_tma_acts (tp : tr_params) (k r : nat) : list epoch_action :=
  let pr := tr_prod k in
  if tr_clustered tp then
    [ActMbarTmaIssue pr (tr_mfull tp k r) [tr_slot tp k (tr_rawA_loc tp r)];
     ActMbarTmaIssue pr (tr_mfull tp k r) [tr_slot tp k (tr_rawB_of_loc tp k r)];
     ActMbarTmaIssue pr (tr_mfull tp (1 - k) r) [tr_slot tp (1 - k) (tr_rawB_of_loc tp k r)]]
  else
    [ActMbarTmaIssue pr (tr_mfull tp k r) [tr_slot tp k (tr_rawA_loc tp r)];
     ActMbarTmaIssue pr (tr_mfull tp k r) [tr_slot tp k (tr_rawB0_loc tp r)]].

Definition tr_prod_chunk_acts (tp : tr_params) (P : tr_program) (k g : nat) : list epoch_action :=
  let pr := tr_prod k in
  let r := g mod tr_SR tp in
  let q := g / tr_SR tp in
  trp_prod_chunk_pre P k g ++
  [ActMbarTryWait pr (tr_mempty tp k r) (negb (Nat.odd q)) true] ++
  trp_prod_chunk_mid P k g ++
  [ActMbarExpectTx pr (tr_mfull tp k r) (tr_full_tx tp) true] ++
  tr_prod_tma_acts tp k r ++
  trp_prod_chunk_post P k g.

Definition tr_prod_tail_step (tp : tr_params) (P : tr_program) (k d : nat) : list epoch_action :=
  let pr := tr_prod k in
  let qg := trp_T P * trp_C P + d in
  let r := qg mod tr_SR tp in
  let q := qg / tr_SR tp in
  trp_prod_tail_pre P k d ++
  [ActMbarTryWait pr (tr_mempty tp k r) (negb (Nat.odd q)) true] ++
  trp_prod_tail_post P k d.

Definition tr_prod_body (tp : tr_params) (P : tr_program) (k : nat) : list epoch_action :=
  trp_prod_pre P k ++
  flat_map (fun g => tr_prod_chunk_acts tp P k g) (seq 0 (trp_T P * trp_C P)) ++
  flat_map (fun d => tr_prod_tail_step tp P k d) (seq 0 (tr_SR tp)) ++
  trp_prod_post P k.

Definition tr_cons_chunk_acts (tp : tr_params) (P : tr_program) (k c t ck : nat) : list epoch_action :=
  let rid := tr_role k c in
  let g := t * trp_C P + ck in
  let r := g mod tr_SR tp in
  let s := g mod tr_OP tp in
  let q := g / tr_SR tp in
  trp_cons_chunk_pre P k c t ck ++
  [ActWgmmaWait rid 1] ++
  (if negb (tr_split tp) then [tr_bar1 k] else []) ++
  trp_cons_chunk_after_w1 P k c t ck ++
  [ActMbarTryWait rid (tr_mfull tp k r) (Nat.odd q) false] ++
  trp_cons_rd_pre P k c t ck ++
  [ActGenericWrite rid (tr_slot tp k (tr_opA_loc tp c s))] ++
  trp_cons_rd_mid P k c t ck ++
  [ActGenericWrite rid (tr_slot tp k (tr_opB_loc tp c s))] ++
  trp_cons_rd_post P k c t ck ++
  [ActFenceProxyAsync rid false;
   ActMbarArrive rid (tr_mempty tp k r) 1 false] ++
  (if tr_clustered tp then [ActMbarArriveWarps rid (tr_mempty tp (1 - k) r)] else []) ++
  [tr_bar1 k] ++
  trp_cons_chunk_pre_wg P k c t ck ++
  [ActWgmmaFence rid] ++
  trp_cons_chunk_iss P k c t ck ++
  [ActWgmmaCommit rid] ++
  trp_cons_chunk_post_wg P k c t ck ++
  (if tr_do_promo tp (trp_C P) ck
   then [ActWgmmaWait rid 0] ++ trp_cons_chunk_promo P k c t ck
   else []).

Definition tr_cons_vote_acts (tp : tr_params) (P : tr_program) (k c t : nat) : list epoch_action :=
  let rid := tr_role k c in
  let p := t mod 2 in
  let gen := S t in
  trp_cons_vote_pre P k c t ++
  [ActVoteStore rid (tr_slot tp k (tr_voteA_loc tp c p)) 4 gen false;
   ActVoteStore rid (tr_slot tp k (tr_voteB_loc tp c p)) 4 gen false;
   tr_bar1 k;
   ActVoteRead rid (tr_slot tp k (tr_voteA_loc tp c p)) 4 gen;
   ActVoteRead rid (tr_slot tp k (tr_voteB0_loc tp p)) 4 gen;
   ActVoteRead rid (tr_slot tp k (tr_voteB1_loc tp p)) 4 gen] ++
  trp_cons_vote_post P k c t.

Definition tr_cons_tile_acts (tp : tr_params) (P : tr_program) (k c t : nat) : list epoch_action :=
  let rid := tr_role k c in
  trp_cons_tile_pre P k c t ++
  flat_map (fun ck => tr_cons_chunk_acts tp P k c t ck) (seq 0 (trp_C P)) ++
  (if negb (tr_split tp) then [ActWgmmaWait rid 0] else []) ++
  tr_cons_vote_acts tp P k c t ++
  flat_map (tr_epi_item_acts tp k c) (trp_cons_tile_epi P k c t).

Definition tr_cons_body (tp : tr_params) (P : tr_program) (k c : nat) : list epoch_action :=
  trp_cons_pre P k c ++
  flat_map (fun t => tr_cons_tile_acts tp P k c t) (seq 0 (trp_T P)) ++
  (if tr_store tp then [ActBulkWait (tr_role k c) 0] else []) ++
  trp_cons_post P k c.

Definition tr_role_init (tp : tr_params) (P : tr_program) (k lr : nat) : list epoch_action :=
  trp_init_sc P k lr ++
  (if lr =? 2 then tr_mbar_init_acts tp k else []) ++
  [tr_bar0 k].

Definition tr_role_body (tp : tr_params) (P : tr_program) (k lr : nat) : list epoch_action :=
  if lr <? 2 then tr_cons_body tp P k lr else tr_prod_body tp P k.

Definition tr_role_list (tp : tr_params) (P : tr_program) (k lr : nat) : list epoch_action :=
  tr_role_init tp P k lr ++
  (if tr_clustered tp then [csync (tr_layout tp)] else []) ++
  tr_role_body tp P k lr ++
  (if tr_clustered tp then [csync (tr_layout tp)] else []).

Definition tr_role_lists (tp : tr_params) (P : tr_program) : list (list epoch_action) :=
  map (fun r => tr_role_list tp P (r / tr_n_roles_cta) (r mod tr_n_roles_cta))
      (seq 0 (tr_n_ctas tp * tr_n_roles_cta)).

Definition tr_progs (tp : tr_params) (P : tr_program) : role_progs :=
  progs_of_lists (tr_role_lists tp P).

Record tr_program_ok (tp : tr_params) (P : tr_program) : Prop := {
  trp_HC : 1 <= trp_C P;
  trp_Hinit_sc : forall k lr, k < tr_n_ctas tp -> lr < tr_n_roles_cta ->
    forallb (is_sc_r (tr_role k lr)) (trp_init_sc P k lr) = true;
  trp_Hprod_pre : forall k, k < tr_n_ctas tp ->
    forallb (is_sc_r (tr_prod k)) (trp_prod_pre P k) = true;
  trp_Hprod_chunk_pre : forall k g, k < tr_n_ctas tp -> g < trp_T P * trp_C P ->
    forallb (is_sc_r (tr_prod k)) (trp_prod_chunk_pre P k g) = true;
  trp_Hprod_chunk_mid : forall k g, k < tr_n_ctas tp -> g < trp_T P * trp_C P ->
    forallb (is_sc_r (tr_prod k)) (trp_prod_chunk_mid P k g) = true;
  trp_Hprod_chunk_post : forall k g, k < tr_n_ctas tp -> g < trp_T P * trp_C P ->
    forallb (is_sc_r (tr_prod k)) (trp_prod_chunk_post P k g) = true;
  trp_Hprod_tail_pre : forall k d, k < tr_n_ctas tp -> d < tr_SR tp ->
    forallb (is_sc_r (tr_prod k)) (trp_prod_tail_pre P k d) = true;
  trp_Hprod_tail_post : forall k d, k < tr_n_ctas tp -> d < tr_SR tp ->
    forallb (is_sc_r (tr_prod k)) (trp_prod_tail_post P k d) = true;
  trp_Hprod_post : forall k, k < tr_n_ctas tp ->
    forallb (is_sc_r (tr_prod k)) (trp_prod_post P k) = true;
  trp_Hcons_pre : forall k c, k < tr_n_ctas tp -> c < 2 ->
    forallb (is_sc_r (tr_role k c)) (trp_cons_pre P k c) = true;
  trp_Hcons_tile_pre : forall k c t, k < tr_n_ctas tp -> c < 2 -> t < trp_T P ->
    forallb (is_sc_r (tr_role k c)) (trp_cons_tile_pre P k c t) = true;
  trp_Hcons_chunk_pre : forall k c t ck, k < tr_n_ctas tp -> c < 2 -> t < trp_T P -> ck < trp_C P ->
    forallb (is_scx_r (tr_AR tp) (tr_role k c)) (trp_cons_chunk_pre P k c t ck) = true;
  trp_Hcons_chunk_after_w1 : forall k c t ck, k < tr_n_ctas tp -> c < 2 -> t < trp_T P -> ck < trp_C P ->
    forallb (is_scx_r (tr_AR tp) (tr_role k c)) (trp_cons_chunk_after_w1 P k c t ck) = true;
  trp_Hcons_rd_pre : forall k c t ck, k < tr_n_ctas tp -> c < 2 -> t < trp_T P -> ck < trp_C P ->
    forallb (tr_is_round_rd tp k c ((t * trp_C P + ck) mod tr_SR tp)) (trp_cons_rd_pre P k c t ck) = true;
  trp_Hcons_rd_mid : forall k c t ck, k < tr_n_ctas tp -> c < 2 -> t < trp_T P -> ck < trp_C P ->
    forallb (tr_is_round_rd tp k c ((t * trp_C P + ck) mod tr_SR tp)) (trp_cons_rd_mid P k c t ck) = true;
  trp_Hcons_rd_post : forall k c t ck, k < tr_n_ctas tp -> c < 2 -> t < trp_T P -> ck < trp_C P ->
    forallb (tr_is_round_rd tp k c ((t * trp_C P + ck) mod tr_SR tp)) (trp_cons_rd_post P k c t ck) = true;
  trp_Hcons_chunk_pre_wg : forall k c t ck, k < tr_n_ctas tp -> c < 2 -> t < trp_T P -> ck < trp_C P ->
    forallb (is_scx_r (tr_AR tp) (tr_role k c)) (trp_cons_chunk_pre_wg P k c t ck) = true;
  trp_Hcons_chunk_iss : forall k c t ck, k < tr_n_ctas tp -> c < 2 -> t < trp_T P -> ck < trp_C P ->
    forallb (tr_is_iss tp k c ((t * trp_C P + ck) mod tr_OP tp)) (trp_cons_chunk_iss P k c t ck) = true;
  trp_Hcons_chunk_post_wg : forall k c t ck, k < tr_n_ctas tp -> c < 2 -> t < trp_T P -> ck < trp_C P ->
    forallb (is_scx_r (tr_AR tp) (tr_role k c)) (trp_cons_chunk_post_wg P k c t ck) = true;
  trp_Hcons_chunk_promo : forall k c t ck, k < tr_n_ctas tp -> c < 2 -> t < trp_T P -> ck < trp_C P ->
    forallb (is_sc_r (tr_role k c)) (trp_cons_chunk_promo P k c t ck) = true;
  trp_Hcons_vote_pre : forall k c t, k < tr_n_ctas tp -> c < 2 -> t < trp_T P ->
    forallb (is_sc_r (tr_role k c)) (trp_cons_vote_pre P k c t) = true;
  trp_Hcons_vote_post : forall k c t, k < tr_n_ctas tp -> c < 2 -> t < trp_T P ->
    forallb (is_sc_r (tr_role k c)) (trp_cons_vote_post P k c t) = true;
  trp_Hcons_epi : forall k c t, k < tr_n_ctas tp -> c < 2 -> t < trp_T P ->
    Forall (tr_epi_item_ok tp k c) (trp_cons_tile_epi P k c t);
  trp_Hcons_post : forall k c, k < tr_n_ctas tp -> c < 2 ->
    forallb (is_sc_r (tr_role k c)) (trp_cons_post P k c) = true
}.

(** ** 3. Basic Layout & Slot-Bound Helpers *)

Lemma tr_OP_bounds : forall tp, tr_wf tp -> 2 <= tr_OP tp /\ tr_OP tp <= 3.
Proof.
  intros tp Hwf. pose proof (tr_HOP tp Hwf). destruct (tr_split tp); lia.
Qed.

Lemma tr_sizes_pos : forall tp, tr_wf tp ->
  0 < tr_n_roles_cta /\ 0 < tr_S tp /\ 0 < tr_n_mbars_cta tp /\ 0 < tr_n_bars_cta.
Proof.
  intros tp Hwf. pose proof (tr_HSR tp Hwf). pose proof (tr_OP_bounds tp Hwf).
  unfold tr_n_roles_cta, tr_S, tr_n_mbars_cta, tr_n_bars_cta; lia.
Qed.

Lemma tr_raw_stage_slot_lt : forall tp r x,
  tr_wf tp -> r < tr_SR tp -> In x (tr_raw_stage_slots tp r) -> x < 3 * tr_SR tp /\ x < tr_S tp.
Proof.
  intros tp r x Hwf Hr Hin.
  pose proof (tr_HSR tp Hwf). pose proof (tr_OP_bounds tp Hwf).
  unfold tr_raw_stage_slots, tr_rawA_loc, tr_rawB0_loc, tr_rawB1_loc, tr_S in *.
  destruct (tr_clustered tp); cbn in Hin;
    [destruct Hin as [<- | [<- | [<- | []]]] | destruct Hin as [<- | [<- | []]]]; lia.
Qed.

Lemma tr_op_wgmma_slot_lt : forall tp c s x,
  tr_wf tp -> c < 2 -> s < tr_OP tp -> In x (tr_op_wgmma_slots tp c s) ->
  3 * tr_SR tp <= x /\ x < tr_S tp.
Proof.
  intros tp c s x Hwf Hc Hs Hin.
  pose proof (tr_HSR tp Hwf). pose proof (tr_OP_bounds tp Hwf).
  unfold tr_op_wgmma_slots, tr_opA_loc, tr_opA0_loc, tr_opA1_loc, tr_opB0_loc, tr_opB1_loc,
    tr_op_base, tr_S in *.
  cbn in Hin. destruct (c =? 0); destruct Hin as [<- | [<- | [<- | []]]]; lia.
Qed.

Lemma tr_nth_role_lists : forall tp P r,
  r < tr_n_ctas tp * tr_n_roles_cta ->
  nth r (tr_role_lists tp P) [] = tr_role_list tp P (r / tr_n_roles_cta) (r mod tr_n_roles_cta).
Proof.
  intros tp P r Hr. unfold tr_role_lists.
  rewrite nth_indep with (d' := tr_role_list tp P (0 / tr_n_roles_cta) (0 mod tr_n_roles_cta))
    by (rewrite length_map, length_seq; exact Hr).
  rewrite map_nth with (f := fun r0 => tr_role_list tp P (r0 / tr_n_roles_cta) (r0 mod tr_n_roles_cta)),
          seq_nth by exact Hr.
  reflexivity.
Qed.

Lemma tr_progs_in_bounds : forall tp P k lr,
  k < tr_n_ctas tp -> lr < tr_n_roles_cta ->
  tr_progs tp P (tr_role k lr) = tr_role_list tp P k lr.
Proof.
  intros tp P k lr Hk Hlr. unfold tr_progs, progs_of_lists.
  assert (Hr : tr_role k lr < tr_n_ctas tp * tr_n_roles_cta)
    by (unfold tr_role, tr_n_roles_cta in *; lia).
  rewrite tr_nth_role_lists by exact Hr.
  unfold tr_role.
  rewrite div_shift, mod_shift by (unfold tr_n_roles_cta in *; lia).
  reflexivity.
Qed.

Lemma tr_progs_oob : forall tp P r,
  tr_n_ctas tp * tr_n_roles_cta <= r ->
  tr_progs tp P r = [].
Proof.
  intros tp P r Hr. unfold tr_progs, progs_of_lists.
  rewrite nth_overflow; [reflexivity|].
  unfold tr_role_lists. rewrite length_map, length_seq. exact Hr.
Qed.

(** ** 4. Proof of [PtxClusterWf.cluster_wf] for 2-CTA Cluster Mode *)

Section TrWfProof.
  Variable tp : tr_params.
  Variable P : tr_program.
  Hypothesis Hcl : tr_clustered tp = true.
  Hypothesis Hwf : tr_wf tp.
  Hypothesis Hpok : tr_program_ok tp P.

  Let L := tr_layout tp.
  Let SR := tr_SR tp.
  Let OP := tr_OP tp.
  Let S_ := tr_S tp.
  Let M_ := tr_n_mbars_cta tp.
  Let B_ := tr_n_bars_cta.

  Lemma tr_cl_n_ctas : tr_n_ctas tp = 2.
  Proof. unfold tr_n_ctas; rewrite Hcl; reflexivity. Qed.

  Lemma tr_sc_props : forall r k a, is_sc_r r a = true ->
    PtxClusterWf.local_act L k a /\ is_cs a = false /\ is_init a = false /\
    ~ cross L k a /\ ~ peer_leg L k a /\ ~ remote_arrive L k a /\ gw_slots a = [].
  Proof.
    intros r k a H. destruct a; cbn [is_sc_r] in H; try discriminate.
    all: unfold cross, peer_leg, remote_arrive; repeat split; cbn; try constructor; try reflexivity; try tauto.
  Qed.

  Lemma tr_scx_is_sc : forall AR r a, is_scx_r AR r a = true -> is_sc_r r a = true.
  Proof.
    intros AR r a H. destruct a; cbn [is_scx_r is_sc_r] in *; try discriminate;
      apply andb_prop in H as [H _]; exact H.
  Qed.

  Ltac close_local_single :=
    repeat split; cbn; try apply Forall_nil; try reflexivity; try tauto; try (intros ? []).

  Lemma tr_round_rd_props : forall k c r a,
    k < 2 -> c < 2 -> r < SR ->
    tr_is_round_rd tp k c r a = true ->
    PtxClusterWf.local_act L k a /\ is_cs a = false /\ is_init a = false /\
    ~ peer_leg L k a /\ ~ remote_arrive L k a /\ gw_slots a = [].
  Proof.
    intros k c r a Hk Hc Hr Ha. unfold tr_is_round_rd in Ha.
    apply orb_true_iff in Ha as [Hsc | Hrd].
    - destruct (tr_sc_props _ k a (tr_scx_is_sc _ _ _ Hsc)) as (L1 & L2 & L3 & _ & L4 & L5 & L6).
      split; [exact L1 | repeat split; assumption].
    - destruct a; try discriminate Hrd.
      apply andb_prop in Hrd as [_ Hin].
      apply nat_in_list_true_iff in Hin.
      apply in_map_iff in Hin as (lx & <- & Hlx).
      destruct (tr_raw_stage_slot_lt tp r lx Hwf Hr Hlx) as [_ Hlt].
      destruct (tr_sizes_pos tp Hwf) as (Hn & HS & HM & HB).
      unfold tr_slot, L; repeat split; cbn; try apply Forall_nil; try reflexivity; try tauto.
      apply Forall_cons; [apply div_shift; assumption | apply Forall_nil].
  Qed.

  Lemma tr_iss_props : forall k c s a,
    k < 2 -> c < 2 -> s < OP ->
    tr_is_iss tp k c s a = true ->
    PtxClusterWf.local_act L k a /\ is_cs a = false /\ is_init a = false /\
    ~ peer_leg L k a /\ ~ remote_arrive L k a /\ gw_slots a = [].
  Proof.
    intros k c s a Hk Hc Hs Ha. unfold tr_is_iss in Ha.
    apply orb_true_iff in Ha as [Hsc | Hwg].
    - destruct (tr_sc_props _ k a (tr_scx_is_sc _ _ _ Hsc)) as (L1 & L2 & L3 & _ & L4 & L5 & L6).
      split; [exact L1 | repeat split; assumption].
    - destruct a; try discriminate Hwg.
      repeat rewrite andb_true_iff in Hwg. destruct Hwg as (((_ & _) & Hss) & _).
      rewrite forallb_forall in Hss.
      destruct (tr_sizes_pos tp Hwf) as (Hn & HS & HM & HB).
      unfold L; repeat split; cbn; try apply Forall_nil; try reflexivity; try tauto.
      apply Forall_forall; intros x Hx.
      specialize (Hss x Hx). apply nat_in_list_true_iff in Hss.
      apply in_map_iff in Hss as (lx & <- & Hlx).
      destruct (tr_op_wgmma_slot_lt tp c s lx Hwf Hc Hs Hlx) as [_ Hlt].
      unfold tr_slot; apply div_shift; assumption.
  Qed.

  Lemma tr_epi_item_props : forall k c it a,
    k < 2 -> c < 2 ->
    tr_epi_item_ok tp k c it ->
    In a (tr_epi_item_acts tp k c it) ->
    PtxClusterWf.local_act L k a /\ is_cs a = false /\ is_init a = false /\
    ~ peer_leg L k a /\ ~ remote_arrive L k a /\
    (forall s, In s (gw_slots a) -> exists ls, s = tr_slot tp k ls /\ 3 * SR <= ls /\ ls < S_).
  Proof.
    intros k c it a Hk Hc Hok Hin.
    destruct (tr_sizes_pos tp Hwf) as (Hn & HS & HM & HB).
    pose proof (tr_HSR tp Hwf) as HSR. pose proof (tr_OP_bounds tp Hwf) as HOP.
    destruct it; cbn [tr_epi_item_acts tr_epi_item_ok] in *.
    - rewrite forallb_forall in Hok.
      destruct (tr_sc_props _ k a (Hok a Hin)) as (L1 & L2 & L3 & _ & L4 & L5 & L6).
      split; [exact L1 | repeat split; try assumption; intros s Hs; rewrite L6 in Hs; destruct Hs].
    - destruct Hok as (_ & Hpre & Hwr & Hpost).
      rewrite !in_app_iff in Hin.
      destruct Hin as [Hin | [[<- | [<- | []]] | [Hin | [[<- | [<- | [<- | [<- | [<- | []]]]]] | Hin]]]].
      + rewrite forallb_forall in Hpre.
        destruct (tr_sc_props _ k a (Hpre a Hin)) as (L1 & L2 & L3 & _ & L4 & L5 & L6).
        split; [exact L1 | repeat split; try assumption; intros s Hs; rewrite L6 in Hs; destruct Hs].
      + unfold L; close_local_single.
      + unfold L, tr_cons_bar, tr_bar, tr_role; repeat split; cbn; try apply Forall_nil;
          try (apply Forall_cons; [apply div_shift; unfold tr_n_roles_cta, tr_n_bars_cta; lia | apply Forall_nil]);
          try reflexivity; try tauto; try (intros ? []).
      + rewrite forallb_forall in Hwr.
        destruct (tr_sc_props _ k a (Hwr a Hin)) as (L1 & L2 & L3 & _ & L4 & L5 & L6).
        split; [exact L1 | repeat split; try assumption; intros s Hs; rewrite L6 in Hs; destruct Hs].
      + unfold L, tr_bulk_slot, tr_slot, tr_bulk_loc, tr_bulk_base, tr_S in *.
        repeat split; cbn; try apply Forall_nil;
          try (apply Forall_cons; [apply div_shift; unfold tr_S; lia | apply Forall_nil]);
          try reflexivity; try tauto.
        intros s [<- | []]. exists (3 * tr_SR tp + 4 * tr_OP tp + 8 + c).
        unfold tr_slot, tr_S, S_, SR; repeat split; lia.
      + unfold L; close_local_single.
      + unfold L, tr_cons_bar, tr_bar, tr_role; repeat split; cbn; try apply Forall_nil;
          try (apply Forall_cons; [apply div_shift; unfold tr_n_roles_cta, tr_n_bars_cta; lia | apply Forall_nil]);
          try reflexivity; try tauto; try (intros ? []).
      + unfold L, tr_bulk_slot, tr_slot, tr_bulk_loc, tr_bulk_base, tr_S in *.
        repeat split; cbn; try apply Forall_nil;
          try (apply Forall_cons; [apply div_shift; unfold tr_S; lia | apply Forall_nil]);
          try reflexivity; try tauto; intros ? [].
      + unfold L; close_local_single.
      + rewrite forallb_forall in Hpost.
        destruct (tr_sc_props _ k a (Hpost a Hin)) as (L1 & L2 & L3 & _ & L4 & L5 & L6).
        split; [exact L1 | repeat split; try assumption; intros s Hs; rewrite L6 in Hs; destruct Hs].
  Qed.

  Lemma tr_role_init_props : forall k lr a,
    k < 2 -> lr < tr_n_roles_cta ->
    In a (tr_role_init tp P k lr) ->
    PtxClusterWf.local_act L k a /\ is_cs a = false /\ ~ cross L k a /\
    ~ peer_leg L k a /\ ~ remote_arrive L k a /\ gw_slots a = [].
  Proof.
    intros k lr a Hk Hlr Hin.
    destruct (tr_sizes_pos tp Hwf) as (Hn & HS & HM & HB).
    pose proof (tr_HSR tp Hwf) as HSR.
    unfold tr_role_init in Hin. rewrite !in_app_iff in Hin.
    destruct Hin as [Hin | [Hin | [<- | []]]].
    - pose proof (trp_Hinit_sc tp P Hpok k lr ltac:(rewrite tr_cl_n_ctas; lia) Hlr) as Hsc.
      rewrite forallb_forall in Hsc.
      destruct (tr_sc_props _ k a (Hsc a Hin)) as (L1 & L2 & _ & L3 & L4 & L5 & L6).
      split; [exact L1 | repeat split; assumption].
    - destruct (lr =? 2); [|destruct Hin].
      unfold tr_mbar_init_acts in Hin. apply in_app_iff in Hin as [Hin | [<- | []]].
      + apply in_flat_map in Hin as (r & Hr & Ha). apply in_seq in Hr.
        destruct Ha as [<- | [<- | []]].
        * unfold L, tr_mfull, cross, peer_leg, remote_arrive; repeat split; cbn;
            try apply Forall_nil;
            try (apply Forall_cons; [apply div_shift; unfold tr_n_mbars_cta; lia | apply Forall_nil]);
            try reflexivity; try tauto.
        * unfold L, tr_mempty, cross, peer_leg, remote_arrive.
          replace (k * tr_n_mbars_cta tp + tr_SR tp + r) with (k * tr_n_mbars_cta tp + (tr_SR tp + r)) by lia.
          repeat split; cbn; try apply Forall_nil;
            try (apply Forall_cons; [apply div_shift; unfold tr_n_mbars_cta; lia | apply Forall_nil]);
            try reflexivity; try tauto.
      + unfold L, cross, peer_leg, remote_arrive; close_local_single.
    - unfold L, tr_bar0, tr_bar0_id, tr_bar, tr_cta_roles, tr_role, cross, peer_leg, remote_arrive;
        repeat split; cbn; try apply Forall_nil; try reflexivity; try tauto.
      + repeat (apply Forall_cons; [apply div_shift; unfold tr_n_roles_cta; lia |]); apply Forall_nil.
      + apply Forall_cons; [apply div_shift; unfold tr_n_bars_cta; lia | apply Forall_nil].
  Qed.

  Lemma tr_prod_body_props : forall k a,
    k < 2 -> In a (tr_prod_body tp P k) ->
    (PtxClusterWf.local_act L k a \/ cross L k a) /\
    is_cs a = false /\ is_init a = false /\ ~ remote_arrive L k a /\ gw_slots a = [].
  Proof.
    intros k a Hk Hin.
    destruct (tr_sizes_pos tp Hwf) as (Hn & HS & HM & HB).
    pose proof (tr_HSR tp Hwf) as HSR. pose proof (tr_OP_bounds tp Hwf) as HOP.
    unfold tr_prod_body in Hin. rewrite !in_app_iff in Hin.
    destruct Hin as [Hin | [Hin | [Hin | Hin]]].
    - pose proof (trp_Hprod_pre tp P Hpok k ltac:(rewrite tr_cl_n_ctas; lia)) as Hsc.
      rewrite forallb_forall in Hsc.
      destruct (tr_sc_props _ k a (Hsc a Hin)) as (L1 & L2 & L3 & _ & _ & L5 & L6).
      split; [left; exact L1 | repeat split; assumption].
    - apply in_flat_map in Hin as (g & Hg & Hin). apply in_seq in Hg.
      unfold tr_prod_chunk_acts in Hin. rewrite !in_app_iff in Hin.
      set (r := g mod tr_SR tp) in *.
      assert (Hr : r < tr_SR tp) by (apply Nat.mod_upper_bound; lia).
      destruct Hin as [Hin | [[<- | []] | [Hin | [[<- | []] | [Hin | Hin]]]]].
      + pose proof (trp_Hprod_chunk_pre tp P Hpok k g ltac:(rewrite tr_cl_n_ctas; lia) ltac:(lia)) as Hsc.
        rewrite forallb_forall in Hsc.
        destruct (tr_sc_props _ k a (Hsc a Hin)) as (L1 & L2 & L3 & _ & _ & L5 & L6).
        split; [left; exact L1 | repeat split; assumption].
      + unfold L, tr_mempty.
        replace (k * tr_n_mbars_cta tp + tr_SR tp + r) with (k * tr_n_mbars_cta tp + (tr_SR tp + r)) by lia.
        split; [left; repeat split; cbn; try apply Forall_nil;
                apply Forall_cons; [apply div_shift; unfold tr_n_mbars_cta; lia | apply Forall_nil]
               | repeat split; cbn; try reflexivity; tauto].
      + pose proof (trp_Hprod_chunk_mid tp P Hpok k g ltac:(rewrite tr_cl_n_ctas; lia) ltac:(lia)) as Hsc.
        rewrite forallb_forall in Hsc.
        destruct (tr_sc_props _ k a (Hsc a Hin)) as (L1 & L2 & L3 & _ & _ & L5 & L6).
        split; [left; exact L1 | repeat split; assumption].
      + unfold L, tr_mfull.
        split; [left; repeat split; cbn; try apply Forall_nil;
                apply Forall_cons; [apply div_shift; unfold tr_n_mbars_cta; lia | apply Forall_nil]
               | repeat split; cbn; try reflexivity; tauto].
      + unfold tr_prod_tma_acts in Hin. rewrite Hcl in Hin.
        cbn [In] in Hin. destruct Hin as [<- | [<- | [<- | []]]].
        * unfold L, tr_mfull, tr_slot, tr_rawA_loc.
          split; [left; repeat split; cbn; try apply Forall_nil;
                  try (apply Forall_cons; [apply div_shift; unfold tr_S, tr_n_mbars_cta; lia | apply Forall_nil])
                 | repeat split; cbn; try reflexivity; tauto].
        * unfold L, tr_mfull, tr_slot, tr_rawB_of_loc, tr_rawB0_loc, tr_rawB1_loc.
          split; [left; repeat split; cbn; try apply Forall_nil;
                  try (apply Forall_cons; [destruct (k =? 0); apply div_shift; unfold tr_S, tr_n_mbars_cta; lia | apply Forall_nil])
                 | repeat split; cbn; try reflexivity; tauto].
        * unfold L, tr_mfull, tr_slot, tr_rawB_of_loc, tr_rawB0_loc, tr_rawB1_loc.
          split; [right; left; cbn [peer_leg cl_M cl_S tr_layout]; repeat split;
                  [discriminate
                  | apply div_shift; unfold tr_n_mbars_cta; lia
                  | apply Forall_cons; [destruct (k =? 0); apply div_shift; unfold tr_S; lia | apply Forall_nil]]
                 | repeat split; cbn; try reflexivity; tauto].
      + pose proof (trp_Hprod_chunk_post tp P Hpok k g ltac:(rewrite tr_cl_n_ctas; lia) ltac:(lia)) as Hsc.
        rewrite forallb_forall in Hsc.
        destruct (tr_sc_props _ k a (Hsc a Hin)) as (L1 & L2 & L3 & _ & _ & L5 & L6).
        split; [left; exact L1 | repeat split; assumption].
    - apply in_flat_map in Hin as (d & Hd & Hin). apply in_seq in Hd.
      unfold tr_prod_tail_step in Hin. rewrite !in_app_iff in Hin.
      set (r := (trp_T P * trp_C P + d) mod tr_SR tp) in *.
      assert (Hr : r < tr_SR tp) by (apply Nat.mod_upper_bound; lia).
      destruct Hin as [Hin | [[<- | []] | Hin]].
      + pose proof (trp_Hprod_tail_pre tp P Hpok k d ltac:(rewrite tr_cl_n_ctas; lia) ltac:(lia)) as Hsc.
        rewrite forallb_forall in Hsc.
        destruct (tr_sc_props _ k a (Hsc a Hin)) as (L1 & L2 & L3 & _ & _ & L5 & L6).
        split; [left; exact L1 | repeat split; assumption].
      + unfold L, tr_mempty.
        replace (k * tr_n_mbars_cta tp + tr_SR tp + r) with (k * tr_n_mbars_cta tp + (tr_SR tp + r)) by lia.
        split; [left; repeat split; cbn; try apply Forall_nil;
                apply Forall_cons; [apply div_shift; unfold tr_n_mbars_cta; lia | apply Forall_nil]
               | repeat split; cbn; try reflexivity; tauto].
      + pose proof (trp_Hprod_tail_post tp P Hpok k d ltac:(rewrite tr_cl_n_ctas; lia) ltac:(lia)) as Hsc.
        rewrite forallb_forall in Hsc.
        destruct (tr_sc_props _ k a (Hsc a Hin)) as (L1 & L2 & L3 & _ & _ & L5 & L6).
        split; [left; exact L1 | repeat split; assumption].
    - pose proof (trp_Hprod_post tp P Hpok k ltac:(rewrite tr_cl_n_ctas; lia)) as Hsc.
      rewrite forallb_forall in Hsc.
      destruct (tr_sc_props _ k a (Hsc a Hin)) as (L1 & L2 & L3 & _ & _ & L5 & L6).
      split; [left; exact L1 | repeat split; assumption].
  Qed.

  Lemma tr_bar1_local : forall k, k < 2 ->
    PtxClusterWf.local_act L k (tr_bar1 k) /\ is_cs (tr_bar1 k) = false /\
    is_init (tr_bar1 k) = false /\ ~ peer_leg L k (tr_bar1 k) /\
    ~ remote_arrive L k (tr_bar1 k) /\ gw_slots (tr_bar1 k) = [].
  Proof.
    intros k Hk.
    unfold L, tr_bar1, tr_bar1_id, tr_bar, tr_cons_roles, tr_role;
      repeat split; cbn; try apply Forall_nil; try reflexivity; try tauto.
    - repeat (apply Forall_cons; [apply div_shift; unfold tr_n_roles_cta; lia |]); apply Forall_nil.
    - apply Forall_cons; [apply div_shift; unfold tr_n_bars_cta; lia | apply Forall_nil].
  Qed.

  Lemma tr_cons_body_props : forall k c a,
    k < 2 -> c < 2 -> In a (tr_cons_body tp P k c) ->
    (PtxClusterWf.local_act L k a \/ cross L k a) /\
    is_cs a = false /\ is_init a = false /\ ~ peer_leg L k a /\
    (forall s, In s (gw_slots a) -> exists ls, s = tr_slot tp k ls /\ 3 * SR <= ls /\ ls < S_).
  Proof.
    intros k c a Hk Hc Hin.
    destruct (tr_sizes_pos tp Hwf) as (Hn & HS & HM & HB).
    pose proof (tr_HSR tp Hwf) as HSR. pose proof (tr_OP_bounds tp Hwf) as HOP.
    assert (Hk2 : k < tr_n_ctas tp) by (rewrite tr_cl_n_ctas; lia).
    unfold tr_cons_body in Hin. rewrite !in_app_iff in Hin.
    destruct Hin as [Hin | [Hin | [Hin | Hin]]].
    - pose proof (trp_Hcons_pre tp P Hpok k c Hk2 Hc) as Hsc. rewrite forallb_forall in Hsc.
      destruct (tr_sc_props _ k a (Hsc a Hin)) as (L1 & L2 & L3 & _ & L4 & _ & L6).
      split; [left; exact L1 | repeat split; try assumption; intros s Hs; rewrite L6 in Hs; destruct Hs].
    - apply in_flat_map in Hin as (t & Ht & Hin). apply in_seq in Ht.
      unfold tr_cons_tile_acts in Hin. rewrite !in_app_iff in Hin.
      destruct Hin as [Hin | [Hin | [Hin | [Hin | Hin]]]].
      + pose proof (trp_Hcons_tile_pre tp P Hpok k c t Hk2 Hc ltac:(lia)) as Hsc.
        rewrite forallb_forall in Hsc.
        destruct (tr_sc_props _ k a (Hsc a Hin)) as (L1 & L2 & L3 & _ & L4 & _ & L6).
        split; [left; exact L1 | repeat split; try assumption; intros s Hs; rewrite L6 in Hs; destruct Hs].
      + apply in_flat_map in Hin as (ck & Hck & Hin). apply in_seq in Hck.
        unfold tr_cons_chunk_acts in Hin. rewrite Hcl in Hin. rewrite !in_app_iff in Hin.
        set (r := (t * trp_C P + ck) mod tr_SR tp) in *.
        set (s := (t * trp_C P + ck) mod tr_OP tp) in *.
        assert (Hr : r < tr_SR tp) by (apply Nat.mod_upper_bound; lia).
        assert (Hs : s < tr_OP tp) by (apply Nat.mod_upper_bound; lia).
        destruct Hin as [Hin | [[<- | []] | [Hin | [Hin | [[<- | []] | [Hin | [[<- | []] | [Hin | [[<- | []] | [Hin | [[<- | [<- | []]] | [[<- | []] | [[<- | []] | [Hin | [[<- | []] | [Hin | [[<- | []] | [Hin | Hin]]]]]]]]]]]]]]]]]].
        * pose proof (trp_Hcons_chunk_pre tp P Hpok k c t ck Hk2 Hc ltac:(lia) ltac:(lia)) as Hsc.
          rewrite forallb_forall in Hsc.
          destruct (tr_sc_props _ k a (tr_scx_is_sc _ _ _ (Hsc a Hin))) as (L1 & L2 & L3 & _ & L4 & _ & L6).
          split; [left; exact L1 | repeat split; try assumption; intros x Hx; rewrite L6 in Hx; destruct Hx].
        * split; [left; unfold L; repeat split; cbn; apply Forall_nil | repeat split; cbn; try reflexivity; try tauto; intros ? []].
        * destruct (negb (tr_split tp)); [|destruct Hin].
          destruct Hin as [<- | []].
          destruct (tr_bar1_local k Hk) as (L1 & L2 & L3 & L4 & _ & L6).
          split; [left; exact L1 | repeat split; try assumption; intros x Hx; rewrite L6 in Hx; destruct Hx].
        * pose proof (trp_Hcons_chunk_after_w1 tp P Hpok k c t ck Hk2 Hc ltac:(lia) ltac:(lia)) as Hsc.
          rewrite forallb_forall in Hsc.
          destruct (tr_sc_props _ k a (tr_scx_is_sc _ _ _ (Hsc a Hin))) as (L1 & L2 & L3 & _ & L4 & _ & L6).
          split; [left; exact L1 | repeat split; try assumption; intros x Hx; rewrite L6 in Hx; destruct Hx].
        * unfold L, tr_mfull; split; [left; repeat split; cbn; try apply Forall_nil;
                                      apply Forall_cons; [apply div_shift; unfold tr_n_mbars_cta; lia | apply Forall_nil]
                                     | repeat split; cbn; try reflexivity; try tauto; intros ? []].
        * pose proof (trp_Hcons_rd_pre tp P Hpok k c t ck Hk2 Hc ltac:(lia) ltac:(lia)) as Hrd.
          rewrite forallb_forall in Hrd.
          destruct (tr_round_rd_props k c r a Hk Hc Hr (Hrd a Hin)) as (L1 & L2 & L3 & L4 & _ & L6).
          split; [left; exact L1 | repeat split; try assumption; intros x Hx; rewrite L6 in Hx; destruct Hx].
        * unfold L, tr_slot, tr_opA_loc, tr_opA0_loc, tr_opA1_loc, tr_op_base.
          split; [left; repeat split; cbn; try apply Forall_nil;
                  apply Forall_cons; [destruct (c =? 0); apply div_shift; unfold tr_S; lia | apply Forall_nil]
                 | repeat split; cbn; try reflexivity; try tauto].
          intros x [<- | []].
          exists (if c =? 0 then 3 * tr_SR tp + s else 3 * tr_SR tp + tr_OP tp + s).
          destruct (c =? 0); unfold tr_slot, tr_S, S_, SR; repeat split; lia.
        * pose proof (trp_Hcons_rd_mid tp P Hpok k c t ck Hk2 Hc ltac:(lia) ltac:(lia)) as Hrd.
          rewrite forallb_forall in Hrd.
          destruct (tr_round_rd_props k c r a Hk Hc Hr (Hrd a Hin)) as (L1 & L2 & L3 & L4 & _ & L6).
          split; [left; exact L1 | repeat split; try assumption; intros x Hx; rewrite L6 in Hx; destruct Hx].
        * unfold L, tr_slot, tr_opB_loc, tr_opB0_loc, tr_opB1_loc, tr_op_base.
          split; [left; repeat split; cbn; try apply Forall_nil;
                  apply Forall_cons; [destruct (c =? 0); apply div_shift; unfold tr_S; lia | apply Forall_nil]
                 | repeat split; cbn; try reflexivity; try tauto].
          intros x [<- | []].
          exists (if c =? 0 then 3 * tr_SR tp + 2 * tr_OP tp + s else 3 * tr_SR tp + 3 * tr_OP tp + s).
          destruct (c =? 0); unfold tr_slot, tr_S, S_, SR; repeat split; lia.
        * pose proof (trp_Hcons_rd_post tp P Hpok k c t ck Hk2 Hc ltac:(lia) ltac:(lia)) as Hrd.
          rewrite forallb_forall in Hrd.
          destruct (tr_round_rd_props k c r a Hk Hc Hr (Hrd a Hin)) as (L1 & L2 & L3 & L4 & _ & L6).
          split; [left; exact L1 | repeat split; try assumption; intros x Hx; rewrite L6 in Hx; destruct Hx].
        * split; [left; unfold L; repeat split; cbn; apply Forall_nil | repeat split; cbn; try reflexivity; try tauto; intros ? []].
        * unfold L, tr_mempty.
          replace (k * tr_n_mbars_cta tp + tr_SR tp + r) with (k * tr_n_mbars_cta tp + (tr_SR tp + r)) by lia.
          split; [left; repeat split; cbn; try apply Forall_nil;
                  apply Forall_cons; [apply div_shift; unfold tr_n_mbars_cta; lia | apply Forall_nil]
                 | repeat split; cbn; try reflexivity; try tauto; intros ? []].
        * unfold L, tr_mempty.
          replace ((1 - k) * tr_n_mbars_cta tp + tr_SR tp + r) with ((1 - k) * tr_n_mbars_cta tp + (tr_SR tp + r)) by lia.
          split; [right; right; cbn [remote_arrive cl_M tr_layout]; apply div_shift; unfold tr_n_mbars_cta; lia
                 | repeat split; cbn; try reflexivity; try tauto; intros ? []].
        * destruct (tr_bar1_local k Hk) as (L1 & L2 & L3 & L4 & _ & L6).
          split; [left; exact L1 | repeat split; try assumption; intros x Hx; rewrite L6 in Hx; destruct Hx].
        * pose proof (trp_Hcons_chunk_pre_wg tp P Hpok k c t ck Hk2 Hc ltac:(lia) ltac:(lia)) as Hsc.
          rewrite forallb_forall in Hsc.
          destruct (tr_sc_props _ k a (tr_scx_is_sc _ _ _ (Hsc a Hin))) as (L1 & L2 & L3 & _ & L4 & _ & L6).
          split; [left; exact L1 | repeat split; try assumption; intros x Hx; rewrite L6 in Hx; destruct Hx].
        * split; [left; unfold L; repeat split; cbn; apply Forall_nil | repeat split; cbn; try reflexivity; try tauto; intros ? []].
        * pose proof (trp_Hcons_chunk_iss tp P Hpok k c t ck Hk2 Hc ltac:(lia) ltac:(lia)) as Hiss.
          rewrite forallb_forall in Hiss.
          destruct (tr_iss_props k c s a Hk Hc Hs (Hiss a Hin)) as (L1 & L2 & L3 & L4 & _ & L6).
          split; [left; exact L1 | repeat split; try assumption; intros x Hx; rewrite L6 in Hx; destruct Hx].
        * split; [left; unfold L; repeat split; cbn; apply Forall_nil | repeat split; cbn; try reflexivity; try tauto; intros ? []].
        * pose proof (trp_Hcons_chunk_post_wg tp P Hpok k c t ck Hk2 Hc ltac:(lia) ltac:(lia)) as Hsc.
          rewrite forallb_forall in Hsc.
          destruct (tr_sc_props _ k a (tr_scx_is_sc _ _ _ (Hsc a Hin))) as (L1 & L2 & L3 & _ & L4 & _ & L6).
          split; [left; exact L1 | repeat split; try assumption; intros x Hx; rewrite L6 in Hx; destruct Hx].
        * destruct (tr_do_promo tp (trp_C P) ck); [|destruct Hin].
          cbn [app In] in Hin. destruct Hin as [<- | Hin].
          -- split; [left; unfold L; repeat split; cbn; apply Forall_nil | repeat split; cbn; try reflexivity; try tauto; intros ? []].
          -- pose proof (trp_Hcons_chunk_promo tp P Hpok k c t ck Hk2 Hc ltac:(lia) ltac:(lia)) as Hsc.
             rewrite forallb_forall in Hsc.
             destruct (tr_sc_props _ k a (Hsc a Hin)) as (L1 & L2 & L3 & _ & L4 & _ & L6).
             split; [left; exact L1 | repeat split; try assumption; intros x Hx; rewrite L6 in Hx; destruct Hx].
      + destruct (negb (tr_split tp)); [|destruct Hin].
        destruct Hin as [<- | []].
        split; [left; unfold L; repeat split; cbn; apply Forall_nil | repeat split; cbn; try reflexivity; try tauto; intros ? []].
      + unfold tr_cons_vote_acts in Hin. rewrite !in_app_iff in Hin.
        set (p := t mod 2) in *.
        assert (Hp : p < 2) by (apply Nat.mod_upper_bound; lia).
        destruct Hin as [Hin | [[<- | [<- | [<- | [<- | [<- | [<- | []]]]]]] | Hin]].
        * pose proof (trp_Hcons_vote_pre tp P Hpok k c t Hk2 Hc ltac:(lia)) as Hsc.
          rewrite forallb_forall in Hsc.
          destruct (tr_sc_props _ k a (Hsc a Hin)) as (L1 & L2 & L3 & _ & L4 & _ & L6).
          split; [left; exact L1 | repeat split; try assumption; intros x Hx; rewrite L6 in Hx; destruct Hx].
        * unfold L, tr_slot, tr_voteA_loc, tr_voteA0_loc, tr_voteA1_loc, tr_vote_base.
          split; [left; repeat split; cbn; try apply Forall_nil;
                  apply Forall_cons; [destruct (c =? 0); apply div_shift; unfold tr_S; lia | apply Forall_nil]
                 | repeat split; cbn; try reflexivity; try tauto].
          intros x [<- | []].
          exists (if c =? 0 then 3 * tr_SR tp + 4 * tr_OP tp + p else 3 * tr_SR tp + 4 * tr_OP tp + 4 + p).
          destruct (c =? 0); unfold tr_slot, tr_S, S_, SR; repeat split; lia.
        * unfold L, tr_slot, tr_voteB_loc, tr_voteB0_loc, tr_voteB1_loc, tr_vote_base.
          split; [left; repeat split; cbn; try apply Forall_nil;
                  apply Forall_cons; [destruct (c =? 0); apply div_shift; unfold tr_S; lia | apply Forall_nil]
                 | repeat split; cbn; try reflexivity; try tauto].
          intros x [<- | []].
          exists (if c =? 0 then 3 * tr_SR tp + 4 * tr_OP tp + 2 + p else 3 * tr_SR tp + 4 * tr_OP tp + 6 + p).
          destruct (c =? 0); unfold tr_slot, tr_S, S_, SR; repeat split; lia.
        * destruct (tr_bar1_local k Hk) as (L1 & L2 & L3 & L4 & _ & L6).
          split; [left; exact L1 | repeat split; try assumption; intros x Hx; rewrite L6 in Hx; destruct Hx].
        * unfold L, tr_slot, tr_voteA_loc, tr_voteA0_loc, tr_voteA1_loc, tr_vote_base.
          split; [left; repeat split; cbn; try apply Forall_nil;
                  apply Forall_cons; [destruct (c =? 0); apply div_shift; unfold tr_S; lia | apply Forall_nil]
                 | repeat split; cbn; try reflexivity; try tauto; intros ? []].
        * unfold L, tr_slot, tr_voteB0_loc, tr_vote_base.
          split; [left; repeat split; cbn; try apply Forall_nil;
                  apply Forall_cons; [apply div_shift; unfold tr_S; lia | apply Forall_nil]
                 | repeat split; cbn; try reflexivity; try tauto; intros ? []].
        * unfold L, tr_slot, tr_voteB1_loc, tr_vote_base.
          split; [left; repeat split; cbn; try apply Forall_nil;
                  apply Forall_cons; [apply div_shift; unfold tr_S; lia | apply Forall_nil]
                 | repeat split; cbn; try reflexivity; try tauto; intros ? []].
        * pose proof (trp_Hcons_vote_post tp P Hpok k c t Hk2 Hc ltac:(lia)) as Hsc.
          rewrite forallb_forall in Hsc.
          destruct (tr_sc_props _ k a (Hsc a Hin)) as (L1 & L2 & L3 & _ & L4 & _ & L6).
          split; [left; exact L1 | repeat split; try assumption; intros x Hx; rewrite L6 in Hx; destruct Hx].
      + apply in_flat_map in Hin as (it & Hit & Ha).
        pose proof (trp_Hcons_epi tp P Hpok k c t Hk2 Hc ltac:(lia)) as Fepi.
        rewrite Forall_forall in Fepi.
        destruct (tr_epi_item_props k c it a Hk Hc (Fepi it Hit) Ha) as (L1 & L2 & L3 & L4 & _ & L6).
        split; [left; exact L1 | repeat split; assumption].
    - destruct (tr_store tp); [|destruct Hin].
      destruct Hin as [<- | []].
      split; [left; unfold L; repeat split; cbn; apply Forall_nil | repeat split; cbn; try reflexivity; try tauto; intros ? []].
    - pose proof (trp_Hcons_post tp P Hpok k c Hk2 Hc) as Hsc. rewrite forallb_forall in Hsc.
      destruct (tr_sc_props _ k a (Hsc a Hin)) as (L1 & L2 & L3 & _ & L4 & _ & L6).
      split; [left; exact L1 | repeat split; try assumption; intros s Hs; rewrite L6 in Hs; destruct Hs].
  Qed.

  Theorem tr_program_wf : cluster_wf L (tr_role_lists tp P).
  Proof.
    destruct (tr_sizes_pos tp Hwf) as (Hn & HS & HM & HB).
    pose proof (tr_HSR tp Hwf) as HSR. pose proof (tr_OP_bounds tp Hwf) as HOP.
    repeat split; try assumption.
    - unfold tr_role_lists. rewrite length_map, length_seq, tr_cl_n_ctas. reflexivity.
    - (* cluster_local *)
      intros r Hr a Hin.
      rewrite tr_nth_role_lists in Hin by (rewrite tr_cl_n_ctas; exact Hr).
      set (k := r / tr_n_roles_cta) in *. set (lr := r mod tr_n_roles_cta) in *.
      assert (Hk : k < 2) by (unfold k; apply Nat.Div0.div_lt_upper_bound; cbn [cl_n L tr_layout] in Hr; lia).
      assert (Hlr : lr < tr_n_roles_cta) by (unfold lr; apply Nat.mod_upper_bound; lia).
      unfold k_of; cbn [cl_n L tr_layout]; fold k.
      unfold tr_role_list in Hin. rewrite Hcl in Hin.
      rewrite !in_app_iff in Hin.
      destruct Hin as [Hin | [[<- | []] | [Hin | [<- | []]]]].
      + left. exact (proj1 (tr_role_init_props k lr a Hk Hlr Hin)).
      + left. repeat split; cbn; constructor.
      + unfold tr_role_body in Hin. destruct (Nat.ltb_spec lr 2).
        * exact (proj1 (tr_cons_body_props k lr a Hk ltac:(lia) Hin)).
        * exact (proj1 (tr_prod_body_props k a Hk Hin)).
      + left. repeat split; cbn; constructor.
    - (* cluster_bracketed *)
      intros r Hr.
      rewrite tr_nth_role_lists by (rewrite tr_cl_n_ctas; exact Hr).
      set (k := r / tr_n_roles_cta) in *. set (lr := r mod tr_n_roles_cta) in *.
      assert (Hk : k < 2) by (unfold k; apply Nat.Div0.div_lt_upper_bound; cbn [cl_n L tr_layout] in Hr; lia).
      assert (Hlr : lr < tr_n_roles_cta) by (unfold lr; apply Nat.mod_upper_bound; lia).
      unfold k_of; cbn [cl_n L tr_layout]; fold k.
      unfold list_bracketed, tr_role_list. rewrite Hcl.
      exists (tr_role_init tp P k lr), (tr_role_body tp P k lr).
      split; [reflexivity | split].
      + intros a Ha. destruct (tr_role_init_props k lr a Hk Hlr Ha) as (_ & Hcs & Hnc & _). auto.
      + intros a Ha. unfold tr_role_body in Ha. destruct (Nat.ltb_spec lr 2).
        * destruct (tr_cons_body_props k lr a Hk ltac:(lia) Ha) as (_ & Hcs & Hni & _). auto.
        * destruct (tr_prod_body_props k a Hk Ha) as (_ & Hcs & Hni & _). auto.
    - (* mc_paired *)
      intros r Hr.
      rewrite tr_nth_role_lists by (rewrite tr_cl_n_ctas; exact Hr).
      set (k := r / tr_n_roles_cta) in *. set (lr := r mod tr_n_roles_cta) in *.
      assert (Hk : k < 2) by (unfold k; apply Nat.Div0.div_lt_upper_bound; cbn [cl_n L tr_layout] in Hr; lia).
      assert (Hlr : lr < tr_n_roles_cta) by (unfold lr; apply Nat.mod_upper_bound; lia).
      assert (Hk2 : k < tr_n_ctas tp) by (rewrite tr_cl_n_ctas; lia).
      unfold k_of; cbn [cl_n L tr_layout]; fold k.
      change (list_mc_paired L k (tr_role_list tp P k lr)).
      unfold tr_role_list. rewrite Hcl.
      repeat match goal with |- list_mc_paired _ _ (_ ++ _) => apply list_mc_paired_app end.
      + apply list_mc_paired_no_peer; intros a Ha.
        destruct (tr_role_init_props k lr a Hk Hlr Ha) as (_ & _ & _ & Hnp & _). exact Hnp.
      + apply list_mc_paired_no_peer; intros a [<- | []]; cbn; tauto.
      + unfold tr_role_body. destruct (Nat.ltb_spec lr 2).
        * apply list_mc_paired_no_peer; intros a Ha.
          destruct (tr_cons_body_props k lr a Hk ltac:(lia) Ha) as (_ & _ & _ & Hnp & _). exact Hnp.
        * unfold tr_prod_body.
          repeat match goal with |- list_mc_paired _ _ (_ ++ _) => apply list_mc_paired_app end.
          -- apply list_mc_paired_no_peer; intros a Ha.
             pose proof (trp_Hprod_pre tp P Hpok k Hk2) as Hsc. rewrite forallb_forall in Hsc.
             destruct (tr_sc_props _ k a (Hsc a Ha)) as (_ & _ & _ & _ & Hnp & _). exact Hnp.
          -- apply list_mc_paired_flat_map; intros g Hg. apply in_seq in Hg.
             unfold tr_prod_chunk_acts.
             set (st := g mod tr_SR tp).
             assert (Hst : st < tr_SR tp) by (apply Nat.mod_upper_bound; lia).
             repeat match goal with |- list_mc_paired _ _ (_ ++ _) => apply list_mc_paired_app end.
             ++ apply list_mc_paired_no_peer; intros a Ha.
                pose proof (trp_Hprod_chunk_pre tp P Hpok k g Hk2 ltac:(lia)) as Hsc. rewrite forallb_forall in Hsc.
                destruct (tr_sc_props _ k a (Hsc a Ha)) as (_ & _ & _ & _ & Hnp & _). exact Hnp.
             ++ apply list_mc_paired_no_peer; intros a [<- | []]; cbn; tauto.
             ++ apply list_mc_paired_no_peer; intros a Ha.
                pose proof (trp_Hprod_chunk_mid tp P Hpok k g Hk2 ltac:(lia)) as Hsc. rewrite forallb_forall in Hsc.
                destruct (tr_sc_props _ k a (Hsc a Ha)) as (_ & _ & _ & _ & Hnp & _). exact Hnp.
             ++ apply list_mc_paired_no_peer; intros a [<- | []]; cbn; tauto.
             ++ unfold tr_prod_tma_acts. rewrite Hcl.
                change [ActMbarTmaIssue (tr_prod k) (tr_mfull tp k st) [tr_slot tp k (tr_rawA_loc tp st)];
                        ActMbarTmaIssue (tr_prod k) (tr_mfull tp k st) [tr_slot tp k (tr_rawB_of_loc tp k st)];
                        ActMbarTmaIssue (tr_prod k) (tr_mfull tp (1 - k) st) [tr_slot tp (1 - k) (tr_rawB_of_loc tp k st)]]
                  with ([ActMbarTmaIssue (tr_prod k) (tr_mfull tp k st) [tr_slot tp k (tr_rawA_loc tp st)]] ++
                        [ActMbarTmaIssue (tr_prod k) (tr_mfull tp k st) [tr_slot tp k (tr_rawB_of_loc tp k st)];
                         ActMbarTmaIssue (tr_prod k) (tr_mfull tp (1 - k) st) [tr_slot tp (1 - k) (tr_rawB_of_loc tp k st)]]).
                apply list_mc_paired_app.
                ** apply list_mc_paired_no_peer; intros a [<- | []].
                   cbn [peer_leg cl_M L tr_layout]. unfold tr_mfull. intros (_ & Hdiv & _).
                   rewrite div_shift in Hdiv by (unfold tr_n_mbars_cta; lia). lia.
                ** apply list_mc_paired_pair; try assumption.
                   --- cbn [cl_M L tr_layout]. unfold tr_n_mbars_cta; lia.
                   --- cbn [cl_S L tr_layout]. unfold tr_rawB_of_loc, tr_rawB0_loc, tr_rawB1_loc, tr_S.
                       destruct (k =? 0); lia.
             ++ apply list_mc_paired_no_peer; intros a Ha.
                pose proof (trp_Hprod_chunk_post tp P Hpok k g Hk2 ltac:(lia)) as Hsc. rewrite forallb_forall in Hsc.
                destruct (tr_sc_props _ k a (Hsc a Ha)) as (_ & _ & _ & _ & Hnp & _). exact Hnp.
          -- apply list_mc_paired_flat_map; intros d Hd. apply in_seq in Hd.
             unfold tr_prod_tail_step.
             repeat match goal with |- list_mc_paired _ _ (_ ++ _) => apply list_mc_paired_app end.
             ++ apply list_mc_paired_no_peer; intros a Ha.
                pose proof (trp_Hprod_tail_pre tp P Hpok k d Hk2 ltac:(lia)) as Hsc. rewrite forallb_forall in Hsc.
                destruct (tr_sc_props _ k a (Hsc a Ha)) as (_ & _ & _ & _ & Hnp & _). exact Hnp.
             ++ apply list_mc_paired_no_peer; intros a [<- | []]; cbn; tauto.
             ++ apply list_mc_paired_no_peer; intros a Ha.
                pose proof (trp_Hprod_tail_post tp P Hpok k d Hk2 ltac:(lia)) as Hsc. rewrite forallb_forall in Hsc.
                destruct (tr_sc_props _ k a (Hsc a Ha)) as (_ & _ & _ & _ & Hnp & _). exact Hnp.
          -- apply list_mc_paired_no_peer; intros a Ha.
             pose proof (trp_Hprod_post tp P Hpok k Hk2) as Hsc. rewrite forallb_forall in Hsc.
             destruct (tr_sc_props _ k a (Hsc a Ha)) as (_ & _ & _ & _ & Hnp & _). exact Hnp.
      + apply list_mc_paired_no_peer; intros a [<- | []]; cbn; tauto.
    - (* ro_release *)
      apply adjacent_ro_implies_ro_release.
      intros r Hr.
      rewrite tr_nth_role_lists by (rewrite tr_cl_n_ctas; exact Hr).
      set (k := r / tr_n_roles_cta) in *. set (lr := r mod tr_n_roles_cta) in *.
      assert (Hk : k < 2) by (unfold k; apply Nat.Div0.div_lt_upper_bound; cbn [cl_n L tr_layout] in Hr; lia).
      assert (Hlr : lr < tr_n_roles_cta) by (unfold lr; apply Nat.mod_upper_bound; lia).
      assert (Hk2 : k < tr_n_ctas tp) by (rewrite tr_cl_n_ctas; lia).
      unfold k_of; cbn [cl_n L tr_layout]; fold k.
      unfold tr_role_list. rewrite Hcl.
      repeat match goal with |- adjacent_ro _ _ (_ ++ _) => apply adjacent_ro_app end.
      + apply adjacent_ro_no_ra; intros a Ha.
        destruct (tr_role_init_props k lr a Hk Hlr Ha) as (_ & _ & _ & _ & Hnr & _). exact Hnr.
      + apply adjacent_ro_no_ra; intros a [<- | []]; cbn; tauto.
      + unfold tr_role_body. destruct (Nat.ltb_spec lr 2).
        * unfold tr_cons_body.
          repeat match goal with |- adjacent_ro _ _ (_ ++ _) => apply adjacent_ro_app end.
          -- apply adjacent_ro_no_ra; intros a Ha.
             pose proof (trp_Hcons_pre tp P Hpok k lr Hk2 ltac:(lia)) as Hsc. rewrite forallb_forall in Hsc.
             destruct (tr_sc_props _ k a (Hsc a Ha)) as (_ & _ & _ & _ & _ & Hnr & _). exact Hnr.
          -- apply adjacent_ro_flat_map; intros t Ht. apply in_seq in Ht.
             unfold tr_cons_tile_acts.
             repeat match goal with |- adjacent_ro _ _ (_ ++ _) => apply adjacent_ro_app end.
             ++ apply adjacent_ro_no_ra; intros a Ha.
                pose proof (trp_Hcons_tile_pre tp P Hpok k lr t Hk2 ltac:(lia) ltac:(lia)) as Hsc. rewrite forallb_forall in Hsc.
                destruct (tr_sc_props _ k a (Hsc a Ha)) as (_ & _ & _ & _ & _ & Hnr & _). exact Hnr.
             ++ apply adjacent_ro_flat_map; intros ck Hck. apply in_seq in Hck.
                unfold tr_cons_chunk_acts. rewrite Hcl.
                set (st := (t * trp_C P + ck) mod tr_SR tp).
                set (os := (t * trp_C P + ck) mod tr_OP tp).
                assert (Hst : st < tr_SR tp) by (apply Nat.mod_upper_bound; lia).
                assert (Hos : os < tr_OP tp) by (apply Nat.mod_upper_bound; lia).
                (* Group [ActMbarArrive; ActMbarArriveWarps] together for [adjacent_ro_pair] *)
                change ([ActFenceProxyAsync (tr_role k lr) false;
                         ActMbarArrive (tr_role k lr) (tr_mempty tp k st) 1 false])
                  with ([ActFenceProxyAsync (tr_role k lr) false] ++
                        [ActMbarArrive (tr_role k lr) (tr_mempty tp k st) 1 false]).
                rewrite <- (app_assoc [ActFenceProxyAsync (tr_role k lr) false]).
                rewrite (app_assoc [ActMbarArrive (tr_role k lr) (tr_mempty tp k st) 1 false]).
                change ([ActMbarArrive (tr_role k lr) (tr_mempty tp k st) 1 false] ++
                        [ActMbarArriveWarps (tr_role k lr) (tr_mempty tp (1 - k) st)])
                  with [ActMbarArrive (tr_role k lr) (tr_mempty tp k st) 1 false;
                        ActMbarArriveWarps (tr_role k lr) (tr_mempty tp (1 - k) st)].
                repeat match goal with |- adjacent_ro _ _ (_ ++ _) => apply adjacent_ro_app end.
                ** apply adjacent_ro_no_ra; intros a Ha.
                   pose proof (trp_Hcons_chunk_pre tp P Hpok k lr t ck Hk2 ltac:(lia) ltac:(lia) ltac:(lia)) as Hsc.
                   rewrite forallb_forall in Hsc.
                   destruct (tr_sc_props _ k a (tr_scx_is_sc _ _ _ (Hsc a Ha))) as (_ & _ & _ & _ & _ & Hnr & _). exact Hnr.
                ** apply adjacent_ro_no_ra; intros a [<- | []]; cbn; tauto.
                ** destruct (negb (tr_split tp)); [apply adjacent_ro_no_ra; intros a [<- | []]; cbn; tauto | apply adjacent_ro_nil].
                ** apply adjacent_ro_no_ra; intros a Ha.
                   pose proof (trp_Hcons_chunk_after_w1 tp P Hpok k lr t ck Hk2 ltac:(lia) ltac:(lia) ltac:(lia)) as Hsc.
                   rewrite forallb_forall in Hsc.
                   destruct (tr_sc_props _ k a (tr_scx_is_sc _ _ _ (Hsc a Ha))) as (_ & _ & _ & _ & _ & Hnr & _). exact Hnr.
                ** apply adjacent_ro_no_ra; intros a [<- | []]; cbn; tauto.
                ** apply adjacent_ro_no_ra; intros a Ha.
                   pose proof (trp_Hcons_rd_pre tp P Hpok k lr t ck Hk2 ltac:(lia) ltac:(lia) ltac:(lia)) as Hrd.
                   rewrite forallb_forall in Hrd.
                   destruct (tr_round_rd_props k lr st a Hk ltac:(lia) Hst (Hrd a Ha)) as (_ & _ & _ & _ & Hnr & _). exact Hnr.
                ** apply adjacent_ro_no_ra; intros a [<- | []]; cbn; tauto.
                ** apply adjacent_ro_no_ra; intros a Ha.
                   pose proof (trp_Hcons_rd_mid tp P Hpok k lr t ck Hk2 ltac:(lia) ltac:(lia) ltac:(lia)) as Hrd.
                   rewrite forallb_forall in Hrd.
                   destruct (tr_round_rd_props k lr st a Hk ltac:(lia) Hst (Hrd a Ha)) as (_ & _ & _ & _ & Hnr & _). exact Hnr.
                ** apply adjacent_ro_no_ra; intros a [<- | []]; cbn; tauto.
                ** apply adjacent_ro_no_ra; intros a Ha.
                   pose proof (trp_Hcons_rd_post tp P Hpok k lr t ck Hk2 ltac:(lia) ltac:(lia) ltac:(lia)) as Hrd.
                   rewrite forallb_forall in Hrd.
                   destruct (tr_round_rd_props k lr st a Hk ltac:(lia) Hst (Hrd a Ha)) as (_ & _ & _ & _ & Hnr & _). exact Hnr.
                ** apply adjacent_ro_no_ra; intros a [<- | []]; cbn; tauto.
                ** apply adjacent_ro_pair; [cbn; tauto | | reflexivity].
                   cbn [local_release cl_M L tr_layout]. unfold tr_mempty.
                   replace (k * tr_n_mbars_cta tp + tr_SR tp + st) with (k * tr_n_mbars_cta tp + (tr_SR tp + st)) by lia.
                   rewrite div_shift by (unfold tr_n_mbars_cta; lia). apply Nat.eqb_refl.
                ** apply adjacent_ro_no_ra; intros a [<- | []]; cbn; tauto.
                ** apply adjacent_ro_no_ra; intros a Ha.
                   pose proof (trp_Hcons_chunk_pre_wg tp P Hpok k lr t ck Hk2 ltac:(lia) ltac:(lia) ltac:(lia)) as Hsc.
                   rewrite forallb_forall in Hsc.
                   destruct (tr_sc_props _ k a (tr_scx_is_sc _ _ _ (Hsc a Ha))) as (_ & _ & _ & _ & _ & Hnr & _). exact Hnr.
                ** apply adjacent_ro_no_ra; intros a [<- | []]; cbn; tauto.
                ** apply adjacent_ro_no_ra; intros a Ha.
                   pose proof (trp_Hcons_chunk_iss tp P Hpok k lr t ck Hk2 ltac:(lia) ltac:(lia) ltac:(lia)) as Hiss.
                   rewrite forallb_forall in Hiss.
                   destruct (tr_iss_props k lr os a Hk ltac:(lia) Hos (Hiss a Ha)) as (_ & _ & _ & _ & Hnr & _). exact Hnr.
                ** apply adjacent_ro_no_ra; intros a [<- | []]; cbn; tauto.
                ** apply adjacent_ro_no_ra; intros a Ha.
                   pose proof (trp_Hcons_chunk_post_wg tp P Hpok k lr t ck Hk2 ltac:(lia) ltac:(lia) ltac:(lia)) as Hsc.
                   rewrite forallb_forall in Hsc.
                   destruct (tr_sc_props _ k a (tr_scx_is_sc _ _ _ (Hsc a Ha))) as (_ & _ & _ & _ & _ & Hnr & _). exact Hnr.
                ** destruct (tr_do_promo tp (trp_C P) ck); [|apply adjacent_ro_nil].
                   apply adjacent_ro_app; [apply adjacent_ro_no_ra; intros a [<- | []]; cbn; tauto|].
                   apply adjacent_ro_no_ra; intros a Ha.
                   pose proof (trp_Hcons_chunk_promo tp P Hpok k lr t ck Hk2 ltac:(lia) ltac:(lia) ltac:(lia)) as Hsc.
                   rewrite forallb_forall in Hsc.
                   destruct (tr_sc_props _ k a (Hsc a Ha)) as (_ & _ & _ & _ & _ & Hnr & _). exact Hnr.
             ++ destruct (negb (tr_split tp)); [apply adjacent_ro_no_ra; intros a [<- | []]; cbn; tauto | apply adjacent_ro_nil].
             ++ unfold tr_cons_vote_acts.
                repeat match goal with |- adjacent_ro _ _ (_ ++ _) => apply adjacent_ro_app end.
                ** apply adjacent_ro_no_ra; intros a Ha.
                   pose proof (trp_Hcons_vote_pre tp P Hpok k lr t Hk2 ltac:(lia) ltac:(lia)) as Hsc.
                   rewrite forallb_forall in Hsc.
                   destruct (tr_sc_props _ k a (Hsc a Ha)) as (_ & _ & _ & _ & _ & Hnr & _). exact Hnr.
                ** apply adjacent_ro_no_ra; intros a [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]; cbn; tauto.
                ** apply adjacent_ro_no_ra; intros a Ha.
                   pose proof (trp_Hcons_vote_post tp P Hpok k lr t Hk2 ltac:(lia) ltac:(lia)) as Hsc.
                   rewrite forallb_forall in Hsc.
                   destruct (tr_sc_props _ k a (Hsc a Ha)) as (_ & _ & _ & _ & _ & Hnr & _). exact Hnr.
             ++ apply adjacent_ro_flat_map; intros it Hit.
                apply adjacent_ro_no_ra; intros a Ha.
                pose proof (trp_Hcons_epi tp P Hpok k lr t Hk2 ltac:(lia) ltac:(lia)) as Fepi.
                rewrite Forall_forall in Fepi.
                destruct (tr_epi_item_props k lr it a Hk ltac:(lia) (Fepi it Hit) Ha) as (_ & _ & _ & _ & Hnr & _). exact Hnr.
          -- destruct (tr_store tp); [apply adjacent_ro_no_ra; intros a [<- | []]; cbn; tauto | apply adjacent_ro_nil].
          -- apply adjacent_ro_no_ra; intros a Ha.
             pose proof (trp_Hcons_post tp P Hpok k lr Hk2 ltac:(lia)) as Hsc. rewrite forallb_forall in Hsc.
             destruct (tr_sc_props _ k a (Hsc a Ha)) as (_ & _ & _ & _ & _ & Hnr & _). exact Hnr.
        * apply adjacent_ro_no_ra; intros a Ha.
          destruct (tr_prod_body_props k a Hk Ha) as (_ & _ & _ & Hnr & _). exact Hnr.
      + apply adjacent_ro_no_ra; intros a [<- | []]; cbn; tauto.
    - (* tma_only_writer *)
      intros r Hr a s Ha Hp Hs q Hq b Hb Hgw.
      rewrite tr_nth_role_lists in Ha by (rewrite tr_cl_n_ctas; exact Hr).
      rewrite tr_nth_role_lists in Hb by (rewrite tr_cl_n_ctas; exact Hq).
      set (kr := r / tr_n_roles_cta) in *. set (lrr := r mod tr_n_roles_cta) in *.
      set (kq := q / tr_n_roles_cta) in *. set (lrq := q mod tr_n_roles_cta) in *.
      assert (Hkr : kr < 2) by (unfold kr; apply Nat.Div0.div_lt_upper_bound; cbn [cl_n L tr_layout] in Hr; lia).
      assert (Hlrr : lrr < tr_n_roles_cta) by (unfold lrr; apply Nat.mod_upper_bound; lia).
      assert (Hkq : kq < 2) by (unfold kq; apply Nat.Div0.div_lt_upper_bound; cbn [cl_n L tr_layout] in Hq; lia).
      assert (Hlrq : lrq < tr_n_roles_cta) by (unfold lrq; apply Nat.mod_upper_bound; lia).
      assert (Hkr2 : kr < tr_n_ctas tp) by (rewrite tr_cl_n_ctas; lia).
      unfold k_of in Hp; cbn [cl_n L tr_layout] in Hp; fold kr in Hp.
      (* Extract that [s] is a raw slot [< 3 * SR] *)
      assert (Hs_raw : exists lx, s = tr_slot tp (1 - kr) lx /\ lx < 3 * SR).
      { unfold tr_role_list in Ha. rewrite Hcl in Ha. rewrite !in_app_iff in Ha.
        destruct Ha as [Ha | [[<- | []] | [Ha | [<- | []]]]]; try (cbn in Hp; contradiction).
        - destruct (tr_role_init_props kr lrr a Hkr Hlrr Ha) as (_ & _ & _ & Hnp & _); contradiction.
        - unfold tr_role_body in Ha. destruct (Nat.ltb_spec lrr 2).
          + destruct (tr_cons_body_props kr lrr a Hkr ltac:(lia) Ha) as (_ & _ & _ & Hnp & _); contradiction.
          + unfold tr_prod_body in Ha. rewrite !in_app_iff in Ha.
            destruct Ha as [Ha | [Ha | [Ha | Ha]]].
            * pose proof (trp_Hprod_pre tp P Hpok kr Hkr2) as Hsc. rewrite forallb_forall in Hsc.
              destruct (tr_sc_props _ kr a (Hsc a Ha)) as (_ & _ & _ & _ & Hnp & _); contradiction.
            * apply in_flat_map in Ha as (g & Hg & Ha). apply in_seq in Hg.
              unfold tr_prod_chunk_acts in Ha. rewrite !in_app_iff in Ha.
              set (st := g mod tr_SR tp) in *.
              assert (Hst : st < tr_SR tp) by (apply Nat.mod_upper_bound; lia).
              destruct Ha as [Ha | [[<- | []] | [Ha | [[<- | []] | [Ha | Ha]]]]]; try (cbn in Hp; contradiction).
              -- pose proof (trp_Hprod_chunk_pre tp P Hpok kr g Hkr2 ltac:(lia)) as Hsc. rewrite forallb_forall in Hsc.
                 destruct (tr_sc_props _ kr a (Hsc a Ha)) as (_ & _ & _ & _ & Hnp & _); contradiction.
              -- pose proof (trp_Hprod_chunk_mid tp P Hpok kr g Hkr2 ltac:(lia)) as Hsc. rewrite forallb_forall in Hsc.
                 destruct (tr_sc_props _ kr a (Hsc a Ha)) as (_ & _ & _ & _ & Hnp & _); contradiction.
              -- unfold tr_prod_tma_acts in Ha. rewrite Hcl in Ha.
                 cbn [In] in Ha. destruct Ha as [<- | [<- | [<- | []]]].
                 ++ cbn [peer_leg cl_M L tr_layout] in Hp. destruct Hp as (_ & Hdiv & _).
                    unfold tr_mfull in Hdiv. rewrite div_shift in Hdiv by (unfold tr_n_mbars_cta; lia). lia.
                 ++ cbn [peer_leg cl_M L tr_layout] in Hp. destruct Hp as (_ & Hdiv & _).
                    unfold tr_mfull in Hdiv. rewrite div_shift in Hdiv by (unfold tr_n_mbars_cta; lia). lia.
                 ++ cbn [act_slots] in Hs. destruct Hs as [<- | []].
                    exists (tr_rawB_of_loc tp kr st). split; [reflexivity|].
                    unfold tr_rawB_of_loc, tr_rawB0_loc, tr_rawB1_loc, SR; destruct (kr =? 0); lia.
              -- pose proof (trp_Hprod_chunk_post tp P Hpok kr g Hkr2 ltac:(lia)) as Hsc. rewrite forallb_forall in Hsc.
                 destruct (tr_sc_props _ kr a (Hsc a Ha)) as (_ & _ & _ & _ & Hnp & _); contradiction.
            * apply in_flat_map in Ha as (d & Hd & Ha). apply in_seq in Hd.
              unfold tr_prod_tail_step in Ha. rewrite !in_app_iff in Ha.
              destruct Ha as [Ha | [[<- | []] | Ha]]; try (cbn in Hp; contradiction).
              -- pose proof (trp_Hprod_tail_pre tp P Hpok kr d Hkr2 ltac:(lia)) as Hsc. rewrite forallb_forall in Hsc.
                 destruct (tr_sc_props _ kr a (Hsc a Ha)) as (_ & _ & _ & _ & Hnp & _); contradiction.
              -- pose proof (trp_Hprod_tail_post tp P Hpok kr d Hkr2 ltac:(lia)) as Hsc. rewrite forallb_forall in Hsc.
                 destruct (tr_sc_props _ kr a (Hsc a Ha)) as (_ & _ & _ & _ & Hnp & _); contradiction.
            * pose proof (trp_Hprod_post tp P Hpok kr Hkr2) as Hsc. rewrite forallb_forall in Hsc.
              destruct (tr_sc_props _ kr a (Hsc a Ha)) as (_ & _ & _ & _ & Hnp & _); contradiction. }
      (* Extract that [s] is an op/vote/bulk slot [>= 3 * SR] *)
      assert (Hs_gw : exists ls, s = tr_slot tp kq ls /\ 3 * SR <= ls /\ ls < S_).
      { unfold tr_role_list in Hb. rewrite Hcl in Hb. rewrite !in_app_iff in Hb.
        destruct Hb as [Hb | [[<- | []] | [Hb | [<- | []]]]]; try (cbn in Hgw; contradiction).
        - destruct (tr_role_init_props kq lrq b Hkq Hlrq Hb) as (_ & _ & _ & _ & _ & H0).
          rewrite H0 in Hgw; destruct Hgw.
        - unfold tr_role_body in Hb. destruct (Nat.ltb_spec lrq 2).
          + destruct (tr_cons_body_props kq lrq b Hkq ltac:(lia) Hb) as (_ & _ & _ & _ & Hgw').
            exact (Hgw' s Hgw).
          + destruct (tr_prod_body_props kq b Hkq Hb) as (_ & _ & _ & _ & H0).
            rewrite H0 in Hgw; destruct Hgw. }
      destruct Hs_raw as (lx & Hs1 & Hlx).
      destruct Hs_gw as (ls & Hs2 & Hls_lo & Hls_hi).
      rewrite Hs1 in Hs2.
      pose proof (f_equal (fun z => z mod S_) Hs2) as Hmeq.
      unfold tr_slot in Hmeq.
      rewrite !mod_shift in Hmeq by (unfold S_, SR, tr_S in *; lia).
      lia.
  Qed.
End TrWfProof.
