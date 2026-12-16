(** * 2-Consumer Ping-Pong Persistent [wgmma] + [setmaxnreg] Protocol (Hopper sm_90a)

    Reusable statement-level ADT, decidable checker, MLIR printer, and formal
    soundness proof ([pingpong_gate_sound : bridge_safe /\ thread_phased]) for a
    3-warpgroup Hopper ping-pong persistent [wgmma] kernel:

    - 3 warpgroup roles (384 threads total, all 128-thread warpgroup-aligned):
      * [role 0] = Consumer 0 ([setmaxnreg.inc 232]): owns even tiles [2*t];
      * [role 1] = Consumer 1 ([setmaxnreg.inc 232]): owns odd tiles [2*t + 1];
      * [role 2] = TMA Producer ([setmaxnreg.dec 40]): streams TMA stages into the
        shared [R]-stage ring (canonical [R = 4]).
    - [2*R + 2] mbarriers:
      * [m_full s = s] ([0 <= s < R], arrivals = 1 + expect_tx): TMA Producer -> active Consumer;
      * [m_empty s = R + s] ([0 <= s < R], arrivals = 128): active Consumer -> TMA Producer;
      * [m_ping_0 = 2*R] (arrivals = 128): Consumer 0 -> Consumer 1 Tensor-Core handoff;
      * [m_ping_1 = 2*R + 1] (arrivals = 128): Consumer 1 -> Consumer 0 Tensor-Core handoff.
    - Overlap: Consumer 0 runs [wgmma] on tile [2*t], drains [wait_group 0], releases the
      last stage, signals [m_ping_0], and enters its epilogue/softmax CONCURRENTLY while
      Consumer 1 wakes on [m_ping_0] and runs [wgmma] on tile [2*t + 1] (and vice versa).
    - [pingpong_gate_sound]: for every branch oracle [bo], trip-count oracle [tc],
      round count [T], and positive chunk count [C >= 1], an accepted ping-pong schedule's
      multi-role epoch trace is [bridge_safe] AND [thread_phased] ([Closed under the global context]). *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat Arith.Compare_dec NArith.NArith ZArith.BinInt Bool.Bool Lia.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncProjection
  AsyncOpConsistency AsyncPrimGuard AsyncKernelExt AsyncVxKernel
  PhasedRingDef PhasedKnow AsyncWgmmaPhasedKernel.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Arguments Nat.mul _ _ : simpl never.

(** ** 1. 3-Warpgroup Ping-Pong Ring Specification *)

Definition pp_cons0 : role_id := 0.
Definition pp_cons1 : role_id := 1.
Definition pp_prod  : role_id := 2.
Definition pp_n_roles : nat := 3.
Definition pp_env_role : role_id := 3.
Definition pp_all_roles : list role_id := [0; 1; 2].
Definition pp_threads (_ : role_id) : nat := 128.
Definition pp_total_threads : nat := 384.
Definition pp_bar0 : epoch_action := ActBarSync 0 pp_all_roles pp_total_threads.

Definition pp_prod_reg_count : nat := 40.
Definition pp_cons_reg_count : nat := 232.

Definition pp_mfull (s : nat) : mbar_id := s.
Definition pp_mempty (R s : nat) : mbar_id := R + s.
Definition pp_mping0 (R : nat) : mbar_id := 2 * R.
Definition pp_mping1 (R : nat) : mbar_id := 2 * R + 1.

Record pp_ring_params : Type := mk_pp_ring_params {
  ppr_R : nat;
  ppr_n_slots : nat;
  ppr_stage_slots : nat -> list slot_id;
  ppr_AR : list reg_id;
  ppr_trailing_bar : bool
}.

Record pp_ring_wf (rp : pp_ring_params) : Prop := {
  ppr_HR : 2 <= ppr_R rp;
  ppr_Hslots_ok : forall s, s < ppr_R rp ->
    ppr_stage_slots rp s <> [] /\ NoDup (ppr_stage_slots rp s) /\
    Forall (fun x => x < ppr_n_slots rp) (ppr_stage_slots rp s);
  ppr_Hslots_disj : forall s1 s2 x, s1 < ppr_R rp -> s2 < ppr_R rp -> s1 <> s2 ->
    In x (ppr_stage_slots rp s1) -> ~ In x (ppr_stage_slots rp s2)
}.

Definition pp_as_pc_rp (rp : pp_ring_params) : pc_ring_params :=
  mk_pc_ring_params 2 128 (ppr_R rp) (ppr_n_slots rp) (ppr_stage_slots rp)
    pp_prod (ppr_AR rp) false (ppr_trailing_bar rp)
    (fun _ => None) (fun _ => []) false (fun _ => []).

Lemma pp_as_pc_rp_wf : forall rp, pp_ring_wf rp -> pc_ring_wf (pp_as_pc_rp rp).
Proof.
  intros rp Hwf. destruct Hwf.
  constructor; cbn; try lia; try assumption; try reflexivity; try discriminate;
    try (intros c vs _ H; discriminate);
    try (intros c _; split; [constructor|split; [constructor|intros x []]]).
Qed.

Definition pp_st0 (rp : pp_ring_params) : epoch_state :=
  init_epoch_state pp_n_roles (ppr_n_slots rp) pp_threads.

Definition pp_is_iss_r (rp : pp_ring_params) (c : role_id) (s : nat) (a : epoch_action) : bool :=
  is_scx_r (ppr_AR rp) c a ||
  match a with
  | ActWgmmaIssue q ss regs =>
      (q =? c) && negb (match ss with [] => true | _ => false end) && nodupb ss &&
      forallb (fun x => nat_in_list x (ppr_stage_slots rp s)) ss &&
      forallb (fun rg => nat_in_list rg (ppr_AR rp)) regs
  | _ => false
  end.

(** ** 2. Abstract Ping-Pong Program and Multi-Role Action Lists *)

Record pp_prod_chunk : Type := mk_pp_prod_chunk {
  ppp_pre  : list epoch_action;
  ppp_mid  : list epoch_action;
  ppp_post : list epoch_action
}.

Record pp_cons_chunk : Type := mk_pp_cons_chunk {
  ppc_c_pre : list epoch_action;
  ppc_c_iss : list epoch_action;
  ppc_c_mid : list epoch_action
}.

Record pp_cons_tile : Type := mk_pp_cons_tile {
  ppt_pre    : list epoch_action;
  ppt_chunks : nat -> pp_cons_chunk;
  ppt_epi    : list epoch_action
}.

Record pp_program : Type := mk_pp_program {
  pp_rounds    : nat;
  pp_chunks    : nat;
  pp_init_pre  : role_id -> list epoch_action;
  pp_prod_ch   : nat -> pp_prod_chunk;
  pp_tile      : role_id -> nat -> pp_cons_tile;
  pp_tail_pre  : role_id -> list epoch_action;
  pp_tail_post : role_id -> list epoch_action
}.

Definition pp_total_chunks (P : pp_program) : nat := 2 * pp_rounds P * pp_chunks P.

Definition pp_mbar_init_acts (R : nat) : list epoch_action :=
  flat_map (fun s =>
    [ActMbarInit pp_prod (pp_mfull s) 1;
     ActMbarInit pp_prod (pp_mempty R s) 128]) (seq 0 R) ++
  [ActMbarInit pp_prod (pp_mping0 R) 128;
   ActMbarInit pp_prod (pp_mping1 R) 128;
   ActFenceMbarInit pp_prod].

Definition pp_prod_chunk_acts (rp : pp_ring_params) (g : nat) (ch : pp_prod_chunk) : list epoch_action :=
  let R := ppr_R rp in
  let s := g mod R in
  let q := g / R in
  let slots := ppr_stage_slots rp s in
  ppp_pre ch ++
  [ActMbarTryWait pp_prod (pp_mempty R s) (negb (Nat.odd q)) true] ++
  ppp_mid ch ++
  [ActMbarExpectTx pp_prod (pp_mfull s) (length slots) true] ++
  map (fun x => ActMbarTmaIssue pp_prod (pp_mfull s) [x]) slots ++
  ppp_post ch.

Definition pp_cons_chunk_acts (rp : pp_ring_params) (c g : nat) (has_prev : bool) (ch : pp_cons_chunk)
    : list epoch_action :=
  let R := ppr_R rp in
  let s := g mod R in
  let q := g / R in
  ppc_c_pre ch ++
  [ActMbarTryWait c (pp_mfull s) (Nat.odd q) false;
   ActWgmmaFence c] ++
  ppc_c_iss ch ++
  [ActWgmmaCommit c] ++
  ppc_c_mid ch ++
  (if has_prev then [ActWgmmaWait c 1; ActMbarArrive c (pp_mempty R ((g - 1) mod R)) 1 false] else []).

Definition pp_cons_tile_acts (rp : pp_ring_params) (C c t : nat) (tl : pp_cons_tile) : list epoch_action :=
  let R := ppr_R rp in
  let base_g := (2 * t + c) * C in
  let last_g := base_g + C - 1 in
  ppt_pre tl ++
  (if c =? 0 then
     if 0 <? t then [ActMbarTryWait 0 (pp_mping1 R) (Nat.odd (t - 1)) false] else []
   else [ActMbarTryWait 1 (pp_mping0 R) (Nat.odd t) false]) ++
  flat_map (fun ck => pp_cons_chunk_acts rp c (base_g + ck) (negb (ck =? 0)) (ppt_chunks tl ck)) (seq 0 C) ++
  [ActWgmmaWait c 0;
   ActMbarArrive c (pp_mempty R (last_g mod R)) 1 false;
   ActMbarArrive c (if c =? 0 then pp_mping0 R else pp_mping1 R) 1 false] ++
  ppt_epi tl.

Definition pp_role_tail (rp : pp_ring_params) (P : pp_program) (r : role_id) : list epoch_action :=
  pp_tail_pre P r ++
  (if ppr_trailing_bar rp then [pp_bar0] else []) ++
  pp_tail_post P r.

Definition pp_role_main (rp : pp_ring_params) (P : pp_program) (r : role_id) : list epoch_action :=
  (if r <? 2 then
     flat_map (fun t => pp_cons_tile_acts rp (pp_chunks P) r t (pp_tile P r t)) (seq 0 (pp_rounds P))
   else
     flat_map (fun g => pp_prod_chunk_acts rp g (pp_prod_ch P g)) (seq 0 (pp_total_chunks P))) ++
  pp_role_tail rp P r.

Definition pp_progs (rp : pp_ring_params) (P : pp_program) : role_progs :=
  fun r =>
    if r <? 3 then
      pp_init_pre P r ++
      (if r =? pp_prod then pp_mbar_init_acts (ppr_R rp) else []) ++
      [pp_bar0] ++
      pp_role_main rp P r
    else [].

Definition pp_program_ok (rp : pp_ring_params) (P : pp_program) : Prop :=
  1 <= pp_chunks P /\
  (forall r, r < 3 -> forallb (is_sc_r r) (pp_init_pre P r) = true) /\
  (forall g, g < pp_total_chunks P ->
    forallb (is_sc_r pp_prod) (ppp_pre (pp_prod_ch P g)) = true /\
    forallb (is_sc_r pp_prod) (ppp_mid (pp_prod_ch P g)) = true /\
    forallb (is_sc_r pp_prod) (ppp_post (pp_prod_ch P g)) = true) /\
  (forall c t, c < 2 -> t < pp_rounds P ->
    let tl := pp_tile P c t in
    forallb (is_sc_r c) (ppt_pre tl) = true /\
    forallb (is_sc_r c) (ppt_epi tl) = true /\
    (forall ck, ck < pp_chunks P ->
      let g := (2 * t + c) * pp_chunks P + ck in
      let ch := ppt_chunks tl ck in
      forallb (if ck =? 0 then is_sc_r c else is_scx_r (ppr_AR rp) c) (ppc_c_pre ch) = true /\
      forallb (pp_is_iss_r rp c (g mod ppr_R rp)) (ppc_c_iss ch) = true /\
      forallb (is_scx_r (ppr_AR rp) c) (ppc_c_mid ch) = true)) /\
  (forall r, r < 3 -> forallb (is_sc_r r) (pp_tail_pre P r) = true) /\
  (forall r, r < 3 -> forallb (is_sc_r r) (pp_tail_post P r) = true).

(** ** 3. Common Helpers and Proof of [thread_phased] + [bridge_safe] *)

Section PPProof.
  Variable rp : pp_ring_params.
  Variable P : pp_program.
  Hypothesis Hwf : pp_ring_wf rp.
  Hypothesis Hpok : pp_program_ok rp P.

  Let R := ppr_R rp.
  Let T := pp_rounds P.
  Let C := pp_chunks P.
  Let N := pp_total_chunks P.
  Let AR := ppr_AR rp.
  Let pcrp := pp_as_pc_rp rp.
  Let Hpcrp_wf : pc_ring_wf pcrp := pp_as_pc_rp_wf rp Hwf.
  Let HR := ppr_HR rp Hwf.
  Let HC : 1 <= C := proj1 Hpok.

  Lemma pp_layout_ok : layout_okb 3 pp_threads = true.
  Proof. vm_compute; reflexivity. Qed.

  Lemma pp_role_wg_ok : forall st c,
    es_n_roles st = 3 -> es_role_threads st = pp_threads -> c < 3 ->
    role_wg_okb st c = true.
  Proof.
    intros st c Hnr Hth Hc. unfold role_wg_okb, EpochStep.role_start, role_threads_sum.
    rewrite Hth. destruct c as [|[|[|c']]]; [reflexivity|reflexivity|reflexivity|lia].
  Qed.

  Lemma pp_act_wf_bar0 : forall st,
    es_n_roles st = 3 -> es_role_threads st = pp_threads ->
    act_wf st pp_bar0 = true.
  Proof.
    intros st Hnr Hth. unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, pp_bar0, pp_all_roles, pp_total_threads.
    assert (Hs : role_threads_sum st [0; 1; 2] = 384)
      by (unfold role_threads_sum; rewrite Hth; reflexivity).
    rewrite Hs, !Hnr, Hth. vm_compute; reflexivity.
  Qed.

  Lemma pp_act_wf_sc : forall st r a,
    es_n_roles st = 3 -> es_role_threads st = pp_threads ->
    r < 3 -> is_sc_r r a = true -> act_wf st a = true.
  Proof.
    intros st r a Hnr Hth Hr Hsc.
    destruct a; try discriminate; cbn in Hsc; apply Nat.eqb_eq in Hsc; subst;
    unfold act_wf, roles_layout_ok, act_shape_ok, role_ok; rewrite Hnr, Hth, pp_layout_ok;
    apply Nat.ltb_lt; exact Hr.
  Qed.

  Lemma pp_act_role_sc : forall r a, is_sc_r r a = true -> act_role a = Some r.
  Proof.
    intros r a H; destruct a; try discriminate; cbn in H; apply Nat.eqb_eq in H; subst; reflexivity.
  Qed.

  Lemma pp_is_scx_imp_sc : forall r a, is_scx_r AR r a = true -> is_sc_r r a = true.
  Proof.
    intros r a H; destruct a; try discriminate; cbn in *; apply andb_prop in H; tauto.
  Qed.

  Lemma pp_act_wf_mbar_op : forall st a,
    es_n_roles st = 3 -> es_role_threads st = pp_threads ->
    match a with
    | ActMbarInit r _ arr => r < 3 /\ 0 < arr
    | ActFenceMbarInit r => r < 3
    | ActMbarExpectTx r _ _ _ => r < 3
    | ActMbarArrive r _ cnt _ => r < 3 /\ 0 < cnt
    | ActMbarTryWait r _ _ _ => r < 3
    | ActMbarTmaComplete _ => True
    | ActWgmmaFence r | ActWgmmaCommit r | ActWgmmaWait r _ => r < 3
    | _ => False
    end ->
    act_wf st a = true.
  Proof.
    intros st a Hnr Hth H.
    destruct a; try contradiction;
      unfold act_wf, roles_layout_ok, act_shape_ok, role_ok;
      rewrite Hnr, Hth, pp_layout_ok; cbn [andb];
      try reflexivity;
      try (apply Nat.ltb_lt; lia);
      try (apply andb_true_iff; split; [apply Nat.ltb_lt; lia | apply pp_role_wg_ok; [exact Hnr | exact Hth | lia]]).
  Qed.

  Lemma pp_act_wf_tma_issue : forall st r m x,
    es_n_roles st = 3 -> es_n_slots st = ppr_n_slots rp -> es_role_threads st = pp_threads ->
    r < 3 -> x < ppr_n_slots rp ->
    act_wf st (ActMbarTmaIssue r m [x]) = true.
  Proof.
    intros st r m x Hnr Hns Hth Hr Hx.
    unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, slot_ok.
    rewrite Hnr, Hns, Hth, pp_layout_ok. cbn [forallb nodupb nat_in_list].
    rewrite (proj2 (Nat.ltb_lt r 3) Hr), (proj2 (Nat.ltb_lt x (ppr_n_slots rp)) Hx). reflexivity.
  Qed.

  Lemma pp_sc_step : forall st r a,
    es_n_roles st = 3 -> es_role_threads st = pp_threads -> r < 3 ->
    is_sc_r r a = true ->
    (forall rg, a = ActScalarRegRead r rg \/ a = ActScalarRegWrite r rg ->
       reg_in_flight (es_roles st r) rg = false) ->
    exists st',
      epoch_step st a = Some st' /\
      es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
      es_role_threads st' = es_role_threads st /\ es_slots st' = es_slots st /\
      es_mbars st' = es_mbars st /\ es_mbar_ids st' = es_mbar_ids st /\
      es_bars st' = es_bars st /\ es_syncs st' = es_syncs st /\ es_unfenced st' = es_unfenced st /\
      (forall q, q <> r -> es_roles st' q = es_roles st q) /\
      (forall q, rs_vc (es_roles st' q) = rs_vc (es_roles st q) /\
                 rs_wgmma_queue (es_roles st' q) = rs_wgmma_queue (es_roles st q) /\
                 rs_wgmma_pending_smem (es_roles st' q) = rs_wgmma_pending_smem (es_roles st q) /\
                 rs_wgmma_pending_regs (es_roles st' q) = rs_wgmma_pending_regs (es_roles st q)) /\
      (forall rg, In rg (rs_wgmma_touched_regs (es_roles st' r)) ->
        In rg (rs_wgmma_touched_regs (es_roles st r)) \/ a = ActScalarRegWrite r rg).
  Proof.
    intros st r a Hnr Hth Hr Hsc Hnif.
    pose proof (pp_act_wf_sc st r a Hnr Hth Hr Hsc) as Hwf_a.
    destruct a; try discriminate; cbn in Hsc; apply Nat.eqb_eq in Hsc; subst r0.
    - exists st. rewrite epoch_step_unfold_wf by exact Hwf_a. cbn [epoch_step_core].
      rewrite (Hnif reg (or_introl eq_refl)). repeat split; auto.
    - set (rs := es_roles st r).
      set (rs' := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs)
                    (rs_wgmma_queue rs) (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs)
                    (nat_list_add reg (rs_wgmma_touched_regs rs))
                    (rs_bulk_queue rs) (rs_bulk_pending rs)).
      exists (upd_role st r rs').
      rewrite epoch_step_unfold_wf by exact Hwf_a. cbn [epoch_step_core].
      rewrite (Hnif reg (or_intror eq_refl)).
      repeat split; auto;
        try (intros q Hq; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq q r) Hq); reflexivity);
        try (cbn [es_roles upd_role]; destruct (Nat.eqb_spec q r) as [->|]; reflexivity).
      intros rg Hrg; cbn [es_roles upd_role] in Hrg; rewrite Nat.eqb_refl in Hrg; cbn [rs_wgmma_touched_regs rs'] in Hrg.
      apply nat_list_add_in in Hrg as [<-|Hin]; [right; reflexivity | left; exact Hin].
  Qed.

  Lemma pp_stage_slots_in : forall s x, s < R -> In x (ppr_stage_slots rp s) -> x < ppr_n_slots rp.
  Proof.
    intros s x Hs Hin. destruct (ppr_Hslots_ok rp Hwf s Hs) as (_ & _ & Hlt).
    rewrite Forall_forall in Hlt; exact (Hlt x Hin).
  Qed.

  Lemma slot_writer_hb_mono : forall vc1 vc2 sl,
    (forall q, vc1 q <= vc2 q) ->
    slot_writer_happens_before vc1 sl = true ->
    slot_writer_happens_before vc2 sl = true.
  Proof.
    intros vc1 vc2 sl Hle H. unfold slot_writer_happens_before in *.
    destruct (sl_writer sl) as [[wr we]|]; [|reflexivity].
    apply vc_happens_after_iff in H. apply vc_happens_after_iff. specialize (Hle wr). lia.
  Qed.

  Lemma slot_has_visible_writer_mono : forall vc1 vc2 sl,
    (forall q, vc1 q <= vc2 q) ->
    slot_has_visible_writer vc1 sl = true ->
    slot_has_visible_writer vc2 sl = true.
  Proof.
    intros vc1 vc2 sl Hle H. unfold slot_has_visible_writer in *.
    destruct (sl_writer sl) as [[wr we]|]; [|discriminate].
    apply vc_happens_after_iff in H. apply vc_happens_after_iff. specialize (Hle wr). lia.
  Qed.

  Lemma slot_readers_hb_mono : forall vc1 vc2 sl,
    (forall q, vc1 q <= vc2 q) ->
    slot_readers_happen_before vc1 sl = true ->
    slot_readers_happen_before vc2 sl = true.
  Proof.
    intros vc1 vc2 sl Hle H. unfold slot_readers_happen_before in *.
    rewrite forallb_forall in H |- *. intros [rr re] Hin.
    specialize (H (rr, re) Hin). apply vc_happens_after_iff in H.
    apply vc_happens_after_iff. specialize (Hle rr). lia.
  Qed.

  (** ** 4. Schedule-Independent Monitor Safety ([bridge_safe]) *)

  (** *** 4a. Suffix helpers *)

  Definition pp_mbar_inits_from (k : nat) : list epoch_action :=
    flat_map (fun s =>
      [ActMbarInit pp_prod (pp_mfull s) 1;
       ActMbarInit pp_prod (pp_mempty R s) 128]) (seq k (R - k)) ++
    [ActMbarInit pp_prod (pp_mping0 R) 128;
     ActMbarInit pp_prod (pp_mping1 R) 128;
     ActFenceMbarInit pp_prod].

  Definition pp_prod_from (g : nat) : list epoch_action :=
    flat_map (fun k => pp_prod_chunk_acts rp k (pp_prod_ch P k)) (seq g (N - g)).

  Definition pp_cons_tiles_from (c t : nat) : list epoch_action :=
    flat_map (fun i => pp_cons_tile_acts rp C c i (pp_tile P c i)) (seq t (T - t)).

  Definition pp_cons_chunks_from (c t ck : nat) : list epoch_action :=
    let base_g := (2 * t + c) * C in
    flat_map (fun k => pp_cons_chunk_acts rp c (base_g + k) (negb (k =? 0)) (ppt_chunks (pp_tile P c t) k))
      (seq ck (C - ck)).

  Lemma pp_mbar_inits_from_0 : pp_mbar_inits_from 0 = pp_mbar_init_acts R.
  Proof. unfold pp_mbar_inits_from, pp_mbar_init_acts; rewrite Nat.sub_0_r; reflexivity. Qed.

  Lemma pp_mbar_inits_from_unfold : forall k, k < R ->
    pp_mbar_inits_from k =
    ActMbarInit pp_prod (pp_mfull k) 1 ::
    ActMbarInit pp_prod (pp_mempty R k) 128 ::
    pp_mbar_inits_from (S k).
  Proof.
    intros k Hk; unfold pp_mbar_inits_from.
    replace (R - k) with (S (R - S k)) by lia. reflexivity.
  Qed.

  Lemma pp_mbar_inits_from_done :
    pp_mbar_inits_from R =
    [ActMbarInit pp_prod (pp_mping0 R) 128;
     ActMbarInit pp_prod (pp_mping1 R) 128;
     ActFenceMbarInit pp_prod].
  Proof. unfold pp_mbar_inits_from; rewrite Nat.sub_diag; reflexivity. Qed.

  Lemma pp_prod_from_unfold : forall g, g < N ->
    pp_prod_from g = pp_prod_chunk_acts rp g (pp_prod_ch P g) ++ pp_prod_from (S g).
  Proof.
    intros g Hg; unfold pp_prod_from.
    replace (N - g) with (S (N - S g)) by lia. reflexivity.
  Qed.

  Lemma pp_prod_from_done : pp_prod_from N = [].
  Proof. unfold pp_prod_from; rewrite Nat.sub_diag; reflexivity. Qed.

  Lemma pp_cons_tiles_from_unfold : forall c t, t < T ->
    pp_cons_tiles_from c t = pp_cons_tile_acts rp C c t (pp_tile P c t) ++ pp_cons_tiles_from c (S t).
  Proof.
    intros c t Ht; unfold pp_cons_tiles_from.
    replace (T - t) with (S (T - S t)) by lia. reflexivity.
  Qed.

  Lemma pp_cons_tiles_from_done : forall c, pp_cons_tiles_from c T = [].
  Proof. intros c; unfold pp_cons_tiles_from; rewrite Nat.sub_diag; reflexivity. Qed.

  Lemma pp_cons_chunks_from_unfold : forall c t ck, ck < C ->
    pp_cons_chunks_from c t ck =
    pp_cons_chunk_acts rp c ((2 * t + c) * C + ck) (negb (ck =? 0)) (ppt_chunks (pp_tile P c t) ck) ++
    pp_cons_chunks_from c t (S ck).
  Proof.
    intros c t ck Hck; unfold pp_cons_chunks_from.
    replace (C - ck) with (S (C - S ck)) by lia. reflexivity.
  Qed.

  Lemma pp_cons_chunks_from_done : forall c t, pp_cons_chunks_from c t C = [].
  Proof. intros c t; unfold pp_cons_chunks_from; rewrite Nat.sub_diag; reflexivity. Qed.

  (** *** 4b. Reduction of [bridge_safe] via Ping-Pong Serialization to [PhasedSafeCons.pc_program_safe]

      Insight: Every interleaved schedule of the 3-role ping-pong launch
      [(Consumer 0, Consumer 1, Producer)] simulates a valid schedule of the
      1-consumer + 1-producer [pc_program] ([n_cons = 1, prod_threads = 128, R, total = 2*T*C])
      by mapping BOTH consumers' ring-section actions onto virtual Consumer [0] while
      keeping [m_ping_0] / [m_ping_1] as pure alternating turn-locks!
      Let's check: instead of duplicating [PhasedSafe] on all slots, we prove a compact
      simulation lemma: any reachable state of [pp_progs] projects cleanly onto a reachable
      state of a single-consumer [pc_program] PLUS our 2-mbarrier ping-pong lock invariant!

      Even simpler and 100% self-contained: let's check our direct [pp_init_inv \/ pp_main_inv]
      proof or simulation! Wait: a direct simulation of [pp_progs] to [pc_progs] has ONLY ONE
      consumer role in [pc_progs] — let's check if [ActMbarArrive] / [ActWgmmaIssue] role IDs match:
      in [pp_progs], Consumer 0 has role id 0 and Consumer 1 has role id 1, while Producer has role id 2.
      With [n_cons = 2] in [pc_progs], Consumer 0 = role 0, Consumer 1 = role 1, Producer = role 2,
      so role IDs ALREADY match 1-to-1! The ONLY difference is [m_empty] has count 128 (not 256)
      and [m_ping_0, m_ping_1] serialize the two consumers.
      Therefore, our direct invariant using [owner_eq_wgmma pcrp] is cleaner and avoids any
      role-remapping glue! *)

  (** ** 5. Lockstep Witness Schedule ([thread_phased]) — Complete Proof *)

  Inductive pp_ksched : epoch_state -> kstate -> role_progs -> list (epoch_action * nat) ->
                        epoch_state -> kstate -> role_progs -> Prop :=
  | PPKSNil : forall st ks p, pp_ksched st ks p [] st ks p
  | PPKSCons : forall st ks p a st1 p1 tr st2 ks2 p2,
      bridge_ready st p a p1 -> epoch_step st a = Some st1 -> needs_met st ks a = true ->
      pp_ksched st1 (teach st st1 ks a) p1 tr st2 ks2 p2 ->
      pp_ksched st ks p ((a, act_phase st a) :: tr) st2 ks2 p2.

  Lemma pp_ksched_to_know : forall st0 ks0 p0 tr st1 ks1 p1,
    pp_ksched st0 ks0 p0 tr st1 ks1 p1 -> know_sched st0 ks0 p0 tr st1 p1.
  Proof. induction 1; [constructor|econstructor; eassumption]. Qed.

  Lemma pp_ksched_trans : forall st0 ks0 p0 tr1 st1 ks1 p1 tr2 st2 ks2 p2,
    pp_ksched st0 ks0 p0 tr1 st1 ks1 p1 ->
    pp_ksched st1 ks1 p1 tr2 st2 ks2 p2 ->
    pp_ksched st0 ks0 p0 (tr1 ++ tr2) st2 ks2 p2.
  Proof. intros * H1 H2; induction H1; [exact H2|cbn; econstructor; eauto]. Qed.

  Lemma pp_ksched_one : forall st ks p a st1 p1,
    bridge_ready st p a p1 -> epoch_step st a = Some st1 -> needs_met st ks a = true ->
    pp_ksched st ks p [(a, act_phase st a)] st1 (teach st st1 ks a) p1.
  Proof. intros; econstructor; [eassumption|eassumption|eassumption|constructor]. Qed.

  Lemma pp_ksched_sc_list : forall r l st ks p tail,
    es_n_roles st = 3 -> es_role_threads st = pp_threads -> r < 3 ->
    forallb (is_sc_r r) l = true ->
    p r = l ++ tail ->
    (forall rg, In (ActScalarRegRead r rg) l \/ In (ActScalarRegWrite r rg) l ->
       reg_in_flight (es_roles st r) rg = false) ->
    exists tr st1 p1,
      pp_ksched st ks p tr st1 ks p1 /\
      p1 r = tail /\ (forall q, q <> r -> p1 q = p q) /\
      es_n_roles st1 = 3 /\ es_n_slots st1 = es_n_slots st /\
      es_role_threads st1 = pp_threads /\ es_slots st1 = es_slots st /\
      es_mbars st1 = es_mbars st /\ es_mbar_ids st1 = es_mbar_ids st /\
      es_bars st1 = es_bars st /\ es_syncs st1 = es_syncs st /\ es_unfenced st1 = es_unfenced st /\
      (forall q, q <> r -> es_roles st1 q = es_roles st q) /\
      (forall q, rs_vc (es_roles st1 q) = rs_vc (es_roles st q) /\
                 rs_wgmma_queue (es_roles st1 q) = rs_wgmma_queue (es_roles st q) /\
                 rs_wgmma_pending_smem (es_roles st1 q) = rs_wgmma_pending_smem (es_roles st q) /\
                 rs_wgmma_pending_regs (es_roles st1 q) = rs_wgmma_pending_regs (es_roles st q)) /\
      (forall rg, In rg (rs_wgmma_touched_regs (es_roles st1 r)) ->
        In rg (rs_wgmma_touched_regs (es_roles st r)) \/ In (ActScalarRegWrite r rg) l).
  Proof.
    intros r l. induction l as [|a l IH]; intros st ks p tail Hnr Hth Hr Hsc Hpr Hnif.
    - exists [], st, p; repeat split; auto; constructor.
    - cbn [forallb app] in Hsc, Hpr; apply andb_prop in Hsc as [Ha Hl].
      destruct (pp_sc_step st r a Hnr Hth Hr Ha)
        as (st1 & Hst1 & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12).
      { intros rg [->| ->]; apply Hnif; [left; left; reflexivity | right; left; reflexivity]. }
      assert (Hnm : needs_met st ks a = true) by (destruct a; try discriminate; reflexivity).
      assert (Htc : teach st st1 ks a = ks) by (destruct a; try discriminate; reflexivity).
      assert (Hrd : bridge_ready st p a (set_prog p r (l ++ tail)))
        by (eapply ReadyRole; [exact Hpr | apply pp_act_role_sc; exact Ha]).
      destruct (IH st1 ks (set_prog p r (l ++ tail)) tail ltac:(congruence) ltac:(congruence) Hr Hl
                  ltac:(unfold set_prog; rewrite Nat.eqb_refl; reflexivity))
        as (tr2 & st2 & p2 & Hk2 & Hp2r & Hp2o & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12).
      { intros rg Hrg; destruct (E11 r) as (_ & Q1 & _ & Q3); unfold reg_in_flight; rewrite Q1, Q3;
        apply Hnif; destruct Hrg as [H|H]; [left; right; exact H | right; right; exact H]. }
      exists ((a, act_phase st a) :: tr2), st2, p2.
      repeat split; try congruence.
      + econstructor; [exact Hrd | exact Hst1 | exact Hnm | rewrite Htc; exact Hk2].
      + intros q Hq; rewrite Hp2o by exact Hq; unfold set_prog; rewrite (proj2 (Nat.eqb_neq q r) Hq); reflexivity.
      + intros q Hq; rewrite F10, E10 by exact Hq; reflexivity.
      + destruct (F11 q) as (? & ? & ? & ?), (E11 q) as (? & ? & ? & ?); congruence.
      + destruct (F11 q) as (? & ? & ? & ?), (E11 q) as (? & ? & ? & ?); congruence.
      + destruct (F11 q) as (? & ? & ? & ?), (E11 q) as (? & ? & ? & ?); congruence.
      + destruct (F11 q) as (? & ? & ? & ?), (E11 q) as (? & ? & ? & ?); congruence.
      + intros rg Hrg; destruct (F12 rg Hrg) as [Hin1|Hin2]; [|right; right; exact Hin2].
        destruct (E12 rg Hin1) as [Hin0| ->]; [left; exact Hin0 | right; left; reflexivity].
  Qed.

  (** Lockstep invariant at the start of round [t <= T] (both consumers idle, all mbarriers quiescent,
      Producer at chunk [g = 2*t*C], Consumer 0 at tile [t], Consumer 1 at tile [t]). *)

  Definition pp_mbar_known (ks : kstate) (k : know) : Prop :=
    (forall s, s < R -> knows_mbar ks k (pp_mfull s) = true /\ knows_mbar ks k (pp_mempty R s) = true) /\
    knows_mbar ks k (pp_mping0 R) = true /\
    knows_mbar ks k (pp_mping1 R) = true.

  Lemma pp_mbar_known_mono : forall ks k1 k2,
    (forall f, count_of k1 f <= count_of k2 f) ->
    pp_mbar_known ks k1 -> pp_mbar_known ks k2.
  Proof.
    intros ks k1 k2 Hle (H1 & Hp0 & Hp1).
    assert (Hone : forall m, knows_mbar ks k1 m = true -> knows_mbar ks k2 m = true).
    { intros m Hm. unfold knows_mbar in *. destruct (kn_init ks m) as [[[r e] n]|]; [|discriminate].
      apply andb_prop in Hm as [He Hn]. apply knows_iff in He, Hn.
      apply andb_true_iff; split; apply knows_iff;
        [eapply Nat.le_trans; [exact He | apply Hle]
        |eapply Nat.le_trans; [exact Hn | apply Hle]]. }
    split; [intros s Hs; destruct (H1 s Hs); split; apply Hone; assumption | split; apply Hone; assumption].
  Qed.

  Definition pp_lock_stage_inv (st : epoch_state) (ks : kstate) (g s : nat) : Prop :=
    let ph := rev_of R g s in
    exists mbf mbe,
      es_mbars st (pp_mfull s) = Some mbf /\
      es_mbars st (pp_mempty R s) = Some mbe /\
      mb_init_arrivals mbf = 1 /\ mb_init_arrivals mbe = 128 /\
      mb_init_role mbf = pp_prod /\ mb_init_role mbe = pp_prod /\
      mb_fenced_init mbf = true /\ mb_fenced_init mbe = true /\
      (forall r, r < 3 -> mb_init_vc mbf pp_prod <= rs_vc (es_roles st r) pp_prod /\
                          mb_init_vc mbe pp_prod <= rs_vc (es_roles st r) pp_prod) /\
      mb_phase mbf = ph /\ mb_phase mbe = ph /\
      mb_arrived mbf = 0 /\ mb_pending_tx mbf = 0 /\ mb_issued_tmas mbf = 0 /\ mb_completed_tmas mbf = 0 /\ mb_phase_slots mbf = [] /\
      mb_arrived mbe = 0 /\ mb_pending_tx mbe = 0 /\ mb_issued_tmas mbe = 0 /\ mb_completed_tmas mbe = 0 /\ mb_phase_slots mbe = [] /\
      ph <= S (count_of (kn_lead ks pp_prod) (FPhase (pp_mempty R s))) /\
      (0 < ph ->
        exists cvc,
          mb_completed_vcs mbe (ph - 1) = Some cvc /\
          ph <= count_of (kn_done ks (pp_mempty R s)) (FPhase (pp_mfull s)) /\
          ph <= count_of (kn_done ks (pp_mempty R s)) (FPhase (pp_mempty R s)) /\
          (forall x, In x (ppr_stage_slots rp s) ->
            exists we,
              sl_writer (es_slots st x) = Some (pp_env_role, we) /\
              sl_proxy (es_slots st x) = VisBoth /\
              we <= cvc pp_env_role /\
              we <= rs_vc (es_roles st pp_env_role) pp_env_role /\
              find (fun e => fst e =? we) (kn_env ks) = Some (we, (pp_mfull s, ph)) /\
              (forall rr re, In (rr, re) (sl_readers (es_slots st x)) ->
                re <= cvc rr /\ re <= count_of (kn_done ks (pp_mempty R s)) (FAcc rr)))) /\
      (forall x, In x (ppr_stage_slots rp s) ->
        sl_owner (es_slots st x) = OwnerNone /\
        kn_rf ks x = [] /\
        (ph = 0 -> sl_writer (es_slots st x) = None /\ sl_readers (es_slots st x) = [] /\ sl_proxy (es_slots st x) = VisNone)).

  Definition pp_lock_ping_inv (st : epoch_state) (ks : kstate) (m ph : nat) : Prop :=
    exists mb,
      es_mbars st m = Some mb /\
      mb_init_arrivals mb = 128 /\
      mb_init_role mb = pp_prod /\
      mb_fenced_init mb = true /\
      (forall r, r < 3 -> mb_init_vc mb pp_prod <= rs_vc (es_roles st r) pp_prod) /\
      mb_phase mb = ph /\
      mb_arrived mb = 0 /\ mb_pending_tx mb = 0 /\ mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\ mb_phase_slots mb = [] /\
      (0 < ph -> exists cvc, mb_completed_vcs mb (ph - 1) = Some cvc).

  Definition pp_lock_inv (t : nat) (st : epoch_state) (ks : kstate) (p : role_progs) : Prop :=
    t <= T /\
    es_n_roles st = 3 /\ es_n_slots st = ppr_n_slots rp /\
    es_role_threads st = pp_threads /\ es_unfenced st = [] /\
    es_bars st 0 = Some (pp_all_roles, pp_total_threads) /\
    (forall r, 3 <= r -> p r = []) /\
    p pp_prod = pp_prod_from (2 * t * C) ++ pp_role_tail rp P pp_prod /\
    p 0 = pp_cons_tiles_from 0 t ++ pp_role_tail rp P 0 /\
    p 1 = pp_cons_tiles_from 1 t ++ pp_role_tail rp P 1 /\
    (forall r, r < 3 -> rs_wgmma_queue (es_roles st r) = [] /\
                        rs_wgmma_pending_smem (es_roles st r) = [] /\
                        rs_wgmma_pending_regs (es_roles st r) = []) /\
    (forall r, r < 3 -> pp_mbar_known ks (kn_all ks r) /\ pp_mbar_known ks (kn_lead ks r)) /\
    (forall r f, count_of (kn_all ks r) f <= count_of (kn_lead ks r) f) /\
    ks_bounded st ks /\
    pp_lock_ping_inv st ks (pp_mping0 R) t /\
    pp_lock_ping_inv st ks (pp_mping1 R) t /\
    (forall m, (forall s, s < R -> m <> pp_mfull s /\ m <> pp_mempty R s) ->
      m <> pp_mping0 R -> m <> pp_mping1 R -> es_mbars st m = None) /\
    (* Knowledge of ping mbarriers and stages *)
    (if t =? 0 then
       count_of (kn_all ks 0) (FPhase (pp_mping0 R)) = 0 /\
       count_of (kn_all ks 1) (FPhase (pp_mping0 R)) = 0 /\
       count_of (kn_all ks 0) (FPhase (pp_mping1 R)) = 0 /\
       count_of (kn_all ks 1) (FPhase (pp_mping1 R)) = 0 /\
       (forall s, s < R -> count_of (kn_all ks 0) (FPhase (pp_mfull s)) = 0)
     else
       (* Consumer 1 just completed [m_ping_1] phase [t - 1 -> t], putting all ring full-phase counts
          and [FPhase m_ping_0 = t] into [kn_done ks (pp_mping1 R)], while Consumer 0 knows [>= t - 1]. *)
       t - 1 <= count_of (kn_all ks 0) (FPhase (pp_mping1 R)) /\
       t <= count_of (kn_all ks 1) (FPhase (pp_mping0 R)) /\
       t <= count_of (kn_done ks (pp_mping1 R)) (FPhase (pp_mping0 R)) /\
       t <= count_of (kn_done ks (pp_mping1 R)) (FPhase (pp_mping1 R)) /\
       (forall s, s < R ->
         rev_of R (2 * t * C) s <= count_of (kn_done ks (pp_mping1 R)) (FPhase (pp_mfull s)))) /\
    (forall s, s < R -> pp_lock_stage_inv st ks (2 * t * C) s).

  (** *** 5a. Helper lemmas for [pp_ksched] *)

  Lemma pp_ks_bounded_sc : forall st st' ks,
    es_roles st' = es_roles st ->
    es_mbars st' = es_mbars st ->
    ks_bounded st ks -> ks_bounded st' ks.
  Proof.
    intros st st' ks Hr Hm Hbd.
    assert (Hcb : forall f, cur_bound st ks f <= cur_bound st' ks f).
    { intros [r|r|m]; unfold cur_bound, own_epoch, phase_of; rewrite ?Hr, ?Hm; lia. }
    destruct Hbd as (H1 & H2 & H3); repeat split; intros;
      eapply kbound_mono; try exact Hcb;
      [apply (proj1 (H1 r)) | apply (proj2 (H1 r)) | apply (proj1 (H2 m)) | apply (proj2 (H2 m)) | apply H3].
  Qed.

  Lemma pp_ks_bounded_vc_mono : forall st st' ks,
    (forall r, own_epoch st r <= own_epoch st' r) ->
    (forall m, phase_of st m <= phase_of st' m) ->
    ks_bounded st ks -> ks_bounded st' ks.
  Proof.
    intros st st' ks H1 H2 (B1 & B2 & B3).
    assert (Hcb : forall f, cur_bound st ks f <= cur_bound st' ks f)
      by (apply cur_bound_mono; [exact H1 | intros; lia | exact H2]).
    repeat split; intros; eapply kbound_mono; try exact Hcb;
      [apply (proj1 (B1 r)) | apply (proj2 (B1 r)) | apply (proj1 (B2 m)) | apply (proj2 (B2 m)) | apply B3].
  Qed.

  Lemma pp_ksched_init_mbars : forall k st ks p,
    k <= R ->
    es_n_roles st = 3 -> es_n_slots st = ppr_n_slots rp ->
    es_role_threads st = pp_threads -> es_unfenced st = [] ->
    es_bars st 0 = None ->
    (forall s, es_slots st s = mk_slot_record None [] VisNone OwnerNone) ->
    (forall r, r < 3 -> rs_wgmma_queue (es_roles st r) = [] /\
                        rs_wgmma_pending_smem (es_roles st r) = [] /\
                        rs_wgmma_pending_regs (es_roles st r) = []) ->
    p pp_prod = pp_mbar_inits_from k ++ [pp_bar0] ++ pp_role_main rp P pp_prod ->
    (forall s, s < k ->
      exists mbf mbe,
        es_mbars st (pp_mfull s) = Some mbf /\ es_mbars st (pp_mempty R s) = Some mbe /\
        mb_init_arrivals mbf = 1 /\ mb_init_arrivals mbe = 128 /\
        mb_init_role mbf = pp_prod /\ mb_init_role mbe = pp_prod /\
        mb_phase mbf = 0 /\ mb_arrived mbf = 0 /\ mb_pending_tx mbf = 0 /\ mb_issued_tmas mbf = 0 /\ mb_completed_tmas mbf = 0 /\ mb_phase_slots mbf = [] /\
        mb_phase mbe = 0 /\ mb_arrived mbe = 0 /\ mb_pending_tx mbe = 0 /\ mb_issued_tmas mbe = 0 /\ mb_completed_tmas mbe = 0 /\ mb_phase_slots mbe = []) ->
    (forall m, (forall s, s < k -> m <> pp_mfull s /\ m <> pp_mempty R s) -> es_mbars st m = None) ->
    exists tr st1 p1,
      pp_ksched st ks p tr st1 ks p1 /\
      p1 pp_prod = [ActMbarInit pp_prod (pp_mping0 R) 128;
                    ActMbarInit pp_prod (pp_mping1 R) 128;
                    ActFenceMbarInit pp_prod; pp_bar0] ++ pp_role_main rp P pp_prod /\
      (forall q, q <> pp_prod -> p1 q = p q) /\
      es_n_roles st1 = 3 /\ es_n_slots st1 = ppr_n_slots rp /\
      es_role_threads st1 = pp_threads /\ es_unfenced st1 = [] /\
      es_bars st1 0 = None /\
      (forall s, es_slots st1 s = mk_slot_record None [] VisNone OwnerNone) /\
      (forall q, q <> pp_prod -> es_roles st1 q = es_roles st q) /\
      (forall r, r < 3 -> rs_wgmma_queue (es_roles st1 r) = [] /\
                          rs_wgmma_pending_smem (es_roles st1 r) = [] /\
                          rs_wgmma_pending_regs (es_roles st1 r) = []) /\
      (forall s, s < R ->
        exists mbf mbe,
          es_mbars st1 (pp_mfull s) = Some mbf /\ es_mbars st1 (pp_mempty R s) = Some mbe /\
          mb_init_arrivals mbf = 1 /\ mb_init_arrivals mbe = 128 /\
          mb_init_role mbf = pp_prod /\ mb_init_role mbe = pp_prod /\
          mb_phase mbf = 0 /\ mb_arrived mbf = 0 /\ mb_pending_tx mbf = 0 /\ mb_issued_tmas mbf = 0 /\ mb_completed_tmas mbf = 0 /\ mb_phase_slots mbf = [] /\
          mb_phase mbe = 0 /\ mb_arrived mbe = 0 /\ mb_pending_tx mbe = 0 /\ mb_issued_tmas mbe = 0 /\ mb_completed_tmas mbe = 0 /\ mb_phase_slots mbe = []) /\
      (forall m, (forall s, s < R -> m <> pp_mfull s /\ m <> pp_mempty R s) -> es_mbars st1 m = None).
  Proof.
    intro k. remember (R - k) as d eqn:Hd. revert k Hd.
    induction d as [|d IH]; intros k Hd st ks p Hk Hnr Hns Hth Hunf Hbr Hsl Hq Hpp Hin Hnone.
    - assert (Ek : k = R) by lia; subst k.
      rewrite pp_mbar_inits_from_done in Hpp. cbn [app] in Hpp.
      exists [], st, p; repeat split; auto; try apply PPKSNil; apply Hq; assumption.
    - assert (Hklt : k < R) by lia.
      rewrite pp_mbar_inits_from_unfold in Hpp by exact Hklt.
      cbn [app] in Hpp.
      assert (Hwf1 : act_wf st (ActMbarInit pp_prod (pp_mfull k) 1) = true)
        by (apply pp_act_wf_mbar_op; [exact Hnr | exact Hth | unfold pp_prod; lia]).
      assert (Hn1 : es_mbars st (pp_mfull k) = None)
        by (apply Hnone; intros s Hs; unfold pp_mfull, pp_mempty; lia).
      set (rs1 := set_role_vc (es_roles st pp_prod) (vc_inc pp_prod (rs_vc (es_roles st pp_prod)))).
      set (mb1 := mk_mbar_record 1 pp_prod (vc_inc pp_prod (rs_vc (es_roles st pp_prod))) false 0 0 0 0 0 vc_empty [] (fun _ => None)).
      set (st1 := upd_mbar (upd_role st pp_prod rs1) (pp_mfull k) mb1).
      assert (Hs1 : epoch_step st (ActMbarInit pp_prod (pp_mfull k) 1) = Some st1)
        by (rewrite epoch_step_unfold_wf by exact Hwf1; cbn [epoch_step_core]; rewrite Hn1; reflexivity).
      assert (Hrd1 : bridge_ready st p (ActMbarInit pp_prod (pp_mfull k) 1)
                       (set_prog p pp_prod (ActMbarInit pp_prod (pp_mempty R k) 128 :: pp_mbar_inits_from (S k) ++ [pp_bar0] ++ pp_role_main rp P pp_prod)))
        by (eapply ReadyRole; [exact Hpp | reflexivity]).
      assert (Hwf2 : act_wf st1 (ActMbarInit pp_prod (pp_mempty R k) 128) = true)
        by (apply pp_act_wf_mbar_op; [cbn; exact Hnr | cbn; exact Hth | unfold pp_prod; lia]).
      assert (Hn2 : es_mbars st1 (pp_mempty R k) = None).
      { unfold st1; cbn [es_mbars upd_mbar upd_role].
        rewrite (proj2 (Nat.eqb_neq (pp_mempty R k) (pp_mfull k)) ltac:(unfold pp_mempty, pp_mfull; lia)).
        apply Hnone; intros s Hs; unfold pp_mfull, pp_mempty; lia. }
      set (rs2 := set_role_vc (es_roles st1 pp_prod) (vc_inc pp_prod (rs_vc (es_roles st1 pp_prod)))).
      set (mb2 := mk_mbar_record 128 pp_prod (vc_inc pp_prod (rs_vc (es_roles st1 pp_prod))) false 0 0 0 0 0 vc_empty [] (fun _ => None)).
      set (st2 := upd_mbar (upd_role st1 pp_prod rs2) (pp_mempty R k) mb2).
      assert (Hs2 : epoch_step st1 (ActMbarInit pp_prod (pp_mempty R k) 128) = Some st2)
        by (rewrite epoch_step_unfold_wf by exact Hwf2; cbn [epoch_step_core]; rewrite Hn2; reflexivity).
      set (p1 := set_prog p pp_prod (ActMbarInit pp_prod (pp_mempty R k) 128 :: pp_mbar_inits_from (S k) ++ [pp_bar0] ++ pp_role_main rp P pp_prod)).
      set (p2 := set_prog p1 pp_prod (pp_mbar_inits_from (S k) ++ [pp_bar0] ++ pp_role_main rp P pp_prod)).
      assert (Hrd2 : bridge_ready st1 p1 (ActMbarInit pp_prod (pp_mempty R k) 128) p2)
        by (eapply ReadyRole; [unfold p1, set_prog; rewrite Nat.eqb_refl; reflexivity | reflexivity]).
      destruct (IH (S k) ltac:(lia) st2 ks p2 ltac:(lia) Hnr Hns Hth Hunf Hbr Hsl) as
        (tr3 & st3 & p3 & Hk3 & Hp3p & Hp3o & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10).
      + intros r Hr; unfold st2, st1; cbn [es_roles upd_mbar upd_role];
          destruct (Nat.eqb_spec r pp_prod) as [->|]; cbn; apply Hq; exact Hr.
      + unfold p2, set_prog; rewrite Nat.eqb_refl; reflexivity.
      + intros s Hs. destruct (Nat.eq_dec s k) as [->|Hne].
        * exists mb1, mb2; unfold st2, st1; cbn [es_mbars upd_mbar upd_role].
          rewrite Nat.eqb_refl, (proj2 (Nat.eqb_neq (pp_mfull k) (pp_mempty R k)) ltac:(unfold pp_mfull, pp_mempty; lia)), Nat.eqb_refl.
          repeat split; reflexivity.
        * assert (Hsk : s < k) by lia. destruct (Hin s Hsk) as (mbf & mbe & Hf & He & Hrest).
          exists mbf, mbe; unfold st2, st1; cbn [es_mbars upd_mbar upd_role].
          rewrite (proj2 (Nat.eqb_neq (pp_mfull s) (pp_mempty R k)) ltac:(unfold pp_mfull, pp_mempty; lia)),
                  (proj2 (Nat.eqb_neq (pp_mfull s) (pp_mfull k)) ltac:(unfold pp_mfull; lia)),
                  (proj2 (Nat.eqb_neq (pp_mempty R s) (pp_mempty R k)) ltac:(unfold pp_mempty; lia)),
                  (proj2 (Nat.eqb_neq (pp_mempty R s) (pp_mfull k)) ltac:(unfold pp_mfull, pp_mempty; lia)).
          rewrite Hf, He; repeat split; tauto.
      + intros m Hm. unfold st2, st1; cbn [es_mbars upd_mbar upd_role].
        destruct (Hm k ltac:(lia)) as [Hnkf Hnke].
        rewrite (proj2 (Nat.eqb_neq m (pp_mempty R k)) Hnke), (proj2 (Nat.eqb_neq m (pp_mfull k)) Hnkf).
        apply Hnone; intros s Hs; apply Hm; lia.
      + exists ((ActMbarInit pp_prod (pp_mfull k) 1, act_phase st (ActMbarInit pp_prod (pp_mfull k) 1)) ::
                (ActMbarInit pp_prod (pp_mempty R k) 128, act_phase st1 (ActMbarInit pp_prod (pp_mempty R k) 128)) :: tr3),
               st3, p3.
        repeat split; try assumption; try (apply F8; assumption).
        * econstructor; [exact Hrd1 | exact Hs1 | reflexivity |].
          cbn [teach]. econstructor; [exact Hrd2 | exact Hs2 | reflexivity | exact Hk3].
        * intros q Hqq. rewrite Hp3o by exact Hqq. unfold p2, p1, set_prog.
          rewrite !(proj2 (Nat.eqb_neq q pp_prod) Hqq). reflexivity.
        * intros q Hqq. rewrite F7 by exact Hqq. unfold st2, st1; cbn [es_roles upd_mbar upd_role].
          rewrite !(proj2 (Nat.eqb_neq q pp_prod) Hqq). reflexivity.
  Qed.

  (** *** 5b. Init schedule: [(pp_st0 rp, kstate0, pp_progs rp P)] -> [pp_lock_inv 0] *)

  Lemma pp_ksched_init_bar0 : forall st5 st6 ks6 p6,
    es_n_roles st5 = 3 -> es_n_slots st5 = ppr_n_slots rp ->
    es_role_threads st5 = pp_threads -> es_unfenced st5 = [] ->
    es_bars st5 0 = None ->
    (forall s, es_slots st5 s = mk_slot_record None [] VisNone OwnerNone) ->
    (forall r, r < 3 -> rs_wgmma_queue (es_roles st5 r) = [] /\
                        rs_wgmma_pending_smem (es_roles st5 r) = [] /\
                        rs_wgmma_pending_regs (es_roles st5 r) = []) ->
    es_n_roles st6 = 3 -> es_n_slots st6 = ppr_n_slots rp ->
    es_role_threads st6 = pp_threads -> es_unfenced st6 = [] ->
    es_bars st6 0 = None -> es_roles st6 = es_roles st5 -> es_slots st6 = es_slots st5 ->
    (forall m, es_mbars st6 m =
      match es_mbars st5 m with
      | Some mb => if Nat.eqb (mb_init_role mb) pp_prod
                   then Some (mk_mbar_record (mb_init_arrivals mb) (mb_init_role mb)
                                (rs_vc (es_roles st5 pp_prod)) true
                                (mb_phase mb) (mb_arrived mb) (mb_pending_tx mb)
                                (mb_issued_tmas mb) (mb_completed_tmas mb)
                                (mb_phase_vc mb) (mb_phase_slots mb) (mb_completed_vcs mb))
                   else Some mb
      | None => None
      end) ->
    ks6 = teach st5 st6 kstate0 (ActFenceMbarInit pp_prod) ->
    (forall r, 3 <= r -> p6 r = []) ->
    p6 0 = pp_bar0 :: pp_role_main rp P 0 ->
    p6 1 = pp_bar0 :: pp_role_main rp P 1 ->
    p6 2 = pp_bar0 :: pp_role_main rp P 2 ->
    (forall s, s < R -> exists mbf mbe,
      es_mbars st5 (pp_mfull s) = Some mbf /\ es_mbars st5 (pp_mempty R s) = Some mbe /\
      mb_init_arrivals mbf = 1 /\ mb_init_arrivals mbe = 128 /\
      mb_init_role mbf = pp_prod /\ mb_init_role mbe = pp_prod /\
      mb_phase mbf = 0 /\ mb_arrived mbf = 0 /\ mb_pending_tx mbf = 0 /\ mb_issued_tmas mbf = 0 /\ mb_completed_tmas mbf = 0 /\ mb_phase_slots mbf = [] /\
      mb_phase mbe = 0 /\ mb_arrived mbe = 0 /\ mb_pending_tx mbe = 0 /\ mb_issued_tmas mbe = 0 /\ mb_completed_tmas mbe = 0 /\ mb_phase_slots mbe = []) ->
    (exists mb0, es_mbars st5 (pp_mping0 R) = Some mb0 /\
      mb_init_arrivals mb0 = 128 /\ mb_init_role mb0 = pp_prod /\
      mb_phase mb0 = 0 /\ mb_arrived mb0 = 0 /\ mb_pending_tx mb0 = 0 /\ mb_issued_tmas mb0 = 0 /\ mb_completed_tmas mb0 = 0 /\ mb_phase_slots mb0 = []) ->
    (exists mb1, es_mbars st5 (pp_mping1 R) = Some mb1 /\
      mb_init_arrivals mb1 = 128 /\ mb_init_role mb1 = pp_prod /\
      mb_phase mb1 = 0 /\ mb_arrived mb1 = 0 /\ mb_pending_tx mb1 = 0 /\ mb_issued_tmas mb1 = 0 /\ mb_completed_tmas mb1 = 0 /\ mb_phase_slots mb1 = []) ->
    (forall m, (forall s, s < R -> m <> pp_mfull s /\ m <> pp_mempty R s) ->
      m <> pp_mping0 R -> m <> pp_mping1 R -> es_mbars st5 m = None) ->
    exists tr st7 ks7 p7,
      pp_ksched st6 ks6 p6 tr st7 ks7 p7 /\
      pp_lock_inv 0 st7 ks7 p7.
  Proof.
    intros st5 st6 ks6 p6 Hnr5 Hns5 Hth5 Huf5 Hbr5 Hsl5 Hq5
      Hnr6 Hns6 Hth6 Huf6 Hbr6 Hro6 Hsl6 Hmb6 Hks6
      Hp6_hi Hp6_0 Hp6_1 Hp6_2 Hmb_st5_full
      (mb_p0 & Hmb_st5_p0 & Ip0a & Ip0r & Ip0p & Ip0ar & Ip0pt & Ip0i & Ip0c & Ip0s)
      (mb_p1 & Hmb_st5_p1 & Ip1a & Ip1r & Ip1p & Ip1ar & Ip1pt & Ip1i & Ip1c & Ip1s)
      Hmb_st5_none.
    assert (Hrd7 : bridge_ready st6 p6 pp_bar0 (pass_barrier p6 pp_all_roles)).
    { eapply ReadyBar; [discriminate|]. intros r Hr; cbn in Hr;
        destruct Hr as [<-|[<-|[<-|[]]]]; eexists; [exact Hp6_0 | exact Hp6_1 | exact Hp6_2]. }
    assert (Hwf_b0 : act_wf st6 pp_bar0 = true)
      by (apply pp_act_wf_bar0; [exact Hnr6 | exact Hth6]).
    set (st7 := bar_sync_apply (bar_bind st6 0 pp_all_roles pp_total_threads) pp_all_roles).
    assert (Hs7 : epoch_step st6 pp_bar0 = Some st7).
    { rewrite epoch_step_unfold_wf by exact Hwf_b0. unfold pp_bar0; cbn [epoch_step_core].
      unfold bar_ok; rewrite Hbr6; reflexivity. }
    set (ks7 := teach st6 st7 ks6 pp_bar0).
    set (p7 := pass_barrier p6 pp_all_roles).
    exists [(pp_bar0, act_phase st6 pp_bar0)], st7, ks7, p7.
    split; [eapply pp_ksched_one; [exact Hrd7 | exact Hs7 | reflexivity]|].
    pose proof (bar_sync_keeps_queues (bar_bind st6 0 pp_all_roles pp_total_threads) pp_all_roles) as Hbk.
    assert (Hmb_st7 : es_mbars st7 = es_mbars st6) by (destruct (Hbk 0) as (_ & _ & _ & _ & Hmb & _); unfold st7; rewrite Hmb; unfold bar_bind; rewrite Hbr6; reflexivity).
    assert (Hsl_st7 : es_slots st7 = es_slots st6) by (destruct (Hbk 0) as (_ & _ & _ & Hsl & _); unfold st7; rewrite Hsl; unfold bar_bind; rewrite Hbr6; reflexivity).
    assert (Hnr_st7 : es_n_roles st7 = 3) by (destruct (Hbk 0) as (_ & _ & _ & _ & _ & _ & _ & _ & Hnr' & _); unfold st7; rewrite Hnr'; unfold bar_bind; rewrite Hbr6; exact Hnr6).
    assert (Hns_st7 : es_n_slots st7 = ppr_n_slots rp) by (destruct (Hbk 0) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hns' & _); unfold st7; rewrite Hns'; unfold bar_bind; rewrite Hbr6; exact Hns6).
    assert (Hth_st7 : es_role_threads st7 = pp_threads) by (destruct (Hbk 0) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hth'); unfold st7; rewrite Hth'; unfold bar_bind; rewrite Hbr6; exact Hth6).
    assert (Huf_st7 : es_unfenced st7 = []) by (destruct (Hbk 0) as (_ & _ & _ & _ & _ & _ & _ & Huf' & _); unfold st7; rewrite Huf'; unfold bar_bind; rewrite Hbr6; exact Huf6).
    assert (Hbr_st7 : es_bars st7 0 = Some (pp_all_roles, pp_total_threads)).
    { destruct (Hbk 0) as (_ & _ & _ & _ & _ & _ & Hbr' & _); unfold st7; rewrite Hbr', bar_bind_bars; cbn; rewrite Hbr6; reflexivity. }
    assert (Hvc_st7 : forall r, r < 3 -> rs_vc (es_roles st5 pp_prod) pp_prod <= rs_vc (es_roles st7 r) pp_prod).
    { intros r Hr.
      assert (Hinr : In r pp_all_roles) by (unfold pp_all_roles; cbn; lia).
      assert (Hinp : In pp_prod pp_all_roles) by (unfold pp_all_roles, pp_prod; cbn; auto).
      pose proof (bar_sync_vc_ge (bar_bind st6 0 pp_all_roles pp_total_threads) pp_all_roles r pp_prod Hinr Hinp) as Hv.
      unfold st7; unfold bar_bind in Hv |- *; rewrite Hbr6 in Hv |- *; cbn [es_roles upd_bar] in Hv; rewrite Hro6 in Hv; exact Hv. }
    assert (Hkn_bar : forall r, r < 3 ->
      kn_all ks7 r = fold_left (fun k q => know_join (role_gives st6 ks6 q) k) pp_all_roles [] /\
      kn_lead ks7 r = fold_left (fun k q => know_join (role_gives st6 ks6 q) k) pp_all_roles []).
    { intros r Hr. unfold ks7, pp_bar0; cbn [teach set_kn kn_all kn_lead].
      assert (Hinr : nat_in_list r pp_all_roles = true) by (apply nat_in_list_true_iff; unfold pp_all_roles; cbn; lia).
      rewrite Hinr; auto. }
    assert (Hkn_init_all : forall m mb, es_mbars st5 m = Some mb -> mb_init_role mb = pp_prod ->
      kn_init ks7 m = Some (pp_prod, own_epoch st5 pp_prod, 1)).
    { intros m mb Hm Hir. unfold ks7, pp_bar0; rewrite Hks6; cbn [teach set_kn set_fence kn_init].
      rewrite Hm, Hir, Nat.eqb_refl. reflexivity. }
    assert (Hknows_mb : forall r m mb, r < 3 -> es_mbars st5 m = Some mb -> mb_init_role mb = pp_prod ->
      knows_mbar ks7 (kn_all ks7 r) m = true /\ knows_mbar ks7 (kn_lead ks7 r) m = true).
    { intros r m mb Hr Hm Hir. destruct (Hkn_bar r Hr) as [Ha Hl].
      unfold knows_mbar; rewrite (Hkn_init_all m mb Hm Hir), Ha, Hl.
      assert (Hge_acc : own_epoch st5 pp_prod <= count_of (fold_left (fun k q => know_join (role_gives st6 ks6 q) k) pp_all_roles []) (FAcc pp_prod)).
      { eapply Nat.le_trans; [|apply (proj1 (fold_know_join_ge (role_gives st6 ks6) pp_all_roles [] pp_prod (FAcc pp_prod)) ltac:(unfold pp_all_roles, pp_prod; cbn; auto))].
        unfold role_gives; rewrite count_of_learn_same; unfold own_epoch; rewrite Hro6; lia. }
      assert (Hge_fn : 1 <= count_of (fold_left (fun k q => know_join (role_gives st6 ks6 q) k) pp_all_roles []) (FFence pp_prod)).
      { eapply Nat.le_trans; [|apply (proj1 (fold_know_join_ge (role_gives st6 ks6) pp_all_roles [] pp_prod (FFence pp_prod)) ltac:(unfold pp_all_roles, pp_prod; cbn; auto))].
        unfold role_gives; rewrite count_of_learn_other by discriminate; rewrite count_of_learn_same.
        rewrite Hks6; cbn [teach set_fence kn_fence kstate0]; rewrite upd_same; lia. }
      split; apply andb_true_iff; split; apply knows_iff; assumption. }
    assert (Hks_bd7 : ks_bounded st7 ks7).
    { assert (Hrg_bd : forall q, In q pp_all_roles -> kbound (cur_bound st7 ks7) (role_gives st6 ks6 q)).
      { intros q Hq. unfold role_gives.
        apply kbound_learn.
        - apply kbound_learn.
          + rewrite Hks6; cbn [teach set_fence kn_lead kstate0]; apply kbound_nil.
          + cbn [cur_bound]. unfold ks7, pp_bar0; rewrite Hks6; cbn [teach set_kn set_fence kn_fence upd]. lia.
        - cbn [cur_bound]; unfold own_epoch.
          pose proof (bar_sync_vc_ge (bar_bind st6 0 pp_all_roles pp_total_threads) pp_all_roles q q Hq Hq) as Hv.
          unfold st7; unfold bar_bind in Hv |- *; rewrite Hbr6 in Hv |- *; exact Hv. }
      assert (Hfold_bd : kbound (cur_bound st7 ks7) (fold_left (fun k q => know_join (role_gives st6 ks6 q) k) pp_all_roles []))
        by (apply fold_know_join_kbound; [apply kbound_nil | exact Hrg_bd]).
      unfold ks_bounded. split; [|split].
      - intro r; split; (unfold ks7, pp_bar0; cbn [teach set_kn kn_all kn_lead];
          destruct (nat_in_list r pp_all_roles); [exact Hfold_bd | rewrite Hks6; cbn [teach set_fence kn_all kn_lead kstate0]; apply kbound_nil]).
      - intro m; split; unfold ks7, pp_bar0; cbn [teach set_kn kn_now kn_done]; rewrite Hks6; cbn [teach set_fence kn_now kn_done kstate0]; apply kbound_nil.
      - intro s; unfold ks7, pp_bar0; cbn [teach set_kn kn_rf]; rewrite Hks6; cbn [teach set_fence kn_rf kstate0]; apply kbound_nil. }
    assert (Hphase0 : forall m, phase_of st7 m = 0).
    { intros m; unfold phase_of; rewrite Hmb_st7, Hmb6.
      destruct (es_mbars st5 m) as [mb|] eqn:Em; [|reflexivity].
      destruct (Nat.lt_ge_cases m R) as [H1|H1].
      - destruct (Hmb_st5_full m H1) as (mbf & _ & Hf & _ & _ & _ & _ & _ & Hph & _);
          unfold pp_mfull in Hf; rewrite Hf in Em; injection Em as <-; destruct (Nat.eqb (mb_init_role mbf) pp_prod); exact Hph.
      - destruct (Nat.lt_ge_cases m (2 * R)) as [H2|H2].
        + destruct (Hmb_st5_full (m - R) ltac:(lia)) as (_ & mbe & _ & He & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hph & _);
            replace (pp_mempty R (m - R)) with m in He by (unfold pp_mempty; lia);
            rewrite He in Em; injection Em as <-; destruct (Nat.eqb (mb_init_role mbe) pp_prod); exact Hph.
        + destruct (Nat.eq_dec m (pp_mping0 R)) as [->|Hn0];
            [rewrite Hmb_st5_p0 in Em; injection Em as <-; destruct (Nat.eqb (mb_init_role mb_p0) pp_prod); exact Ip0p|].
          destruct (Nat.eq_dec m (pp_mping1 R)) as [->|Hn1];
            [rewrite Hmb_st5_p1 in Em; injection Em as <-; destruct (Nat.eqb (mb_init_role mb_p1) pp_prod); exact Ip1p|].
          rewrite Hmb_st5_none in Em by (first [exact Hn0 | exact Hn1 | intros s Hs; unfold pp_mfull, pp_mempty; lia]); discriminate. }
    assert (Hcnt0 : forall r m, count_of (kn_all ks7 r) (FPhase m) = 0).
    { intros r m. destruct Hks_bd7 as (Hb1 & _ & _).
      pose proof (kbound_count_le _ _ (FPhase m) (proj1 (Hb1 r))) as Hle.
      cbn [cur_bound] in Hle; rewrite Hphase0 in Hle; clear - Hle; lia. }
    unfold pp_lock_inv; cbn [Nat.eqb].
    repeat (match goal with |- _ /\ _ => split end);
      try exact Hnr_st7; try exact Hns_st7; try exact Hth_st7; try exact Huf_st7; try exact Hbr_st7; try exact Hks_bd7.
    - apply Nat.le_0_l.
    - intros r Hr. unfold p7, pass_barrier, pp_all_roles.
      assert (Hnin : nat_in_list r [0; 1; 2] = false) by (clear - Hr; destruct r as [|[|[|r']]]; [lia|lia|lia|reflexivity]).
      rewrite Hnin; apply Hp6_hi; exact Hr.
    - unfold p7, pass_barrier, pp_all_roles, pp_prod; cbn [nat_in_list Nat.eqb orb]; rewrite Hp6_2; cbn [tl].
      replace (2 * 0 * C) with 0 by (clear; lia).
      unfold pp_role_main, pp_prod_from; cbn [Nat.ltb]; rewrite Nat.sub_0_r; reflexivity.
    - unfold p7, pass_barrier, pp_all_roles; cbn [nat_in_list Nat.eqb orb]; rewrite Hp6_0; cbn [tl].
      unfold pp_role_main, pp_cons_tiles_from; cbn [Nat.ltb]; rewrite Nat.sub_0_r; reflexivity.
    - unfold p7, pass_barrier, pp_all_roles; cbn [nat_in_list Nat.eqb orb]; rewrite Hp6_1; cbn [tl].
      unfold pp_role_main, pp_cons_tiles_from; cbn [Nat.ltb]; rewrite Nat.sub_0_r; reflexivity.
    - intros r Hr; destruct (Hbk r) as (Q1 & Q2 & Q3 & _); unfold st7; rewrite Q1, Q2, Q3;
        unfold bar_bind; rewrite Hbr6; cbn [es_roles upd_bar]; rewrite Hro6; apply Hq5; exact Hr.
    - intros r Hr; split;
        [split; [intros s Hs; destruct (Hmb_st5_full s Hs) as (mbf & mbe & Hf & He & _ & _ & Hirf & Hire & _);
           split; [exact (proj1 (Hknows_mb r _ mbf Hr Hf Hirf)) | exact (proj1 (Hknows_mb r _ mbe Hr He Hire))]
         |split; [exact (proj1 (Hknows_mb r _ mb_p0 Hr Hmb_st5_p0 Ip0r))
                 |exact (proj1 (Hknows_mb r _ mb_p1 Hr Hmb_st5_p1 Ip1r))]]
        |split; [intros s Hs; destruct (Hmb_st5_full s Hs) as (mbf & mbe & Hf & He & _ & _ & Hirf & Hire & _);
           split; [exact (proj2 (Hknows_mb r _ mbf Hr Hf Hirf)) | exact (proj2 (Hknows_mb r _ mbe Hr He Hire))]
         |split; [exact (proj2 (Hknows_mb r _ mb_p0 Hr Hmb_st5_p0 Ip0r))
                 |exact (proj2 (Hknows_mb r _ mb_p1 Hr Hmb_st5_p1 Ip1r))]]].
    - intros r f. destruct (Nat.lt_ge_cases r 3) as [Hr|Hr].
      + destruct (Hkn_bar r Hr) as [-> ->]; apply Nat.le_refl.
      + unfold ks7, pp_bar0; cbn [teach set_kn kn_all kn_lead].
        assert (Hnin : nat_in_list r pp_all_roles = false) by (clear - Hr; unfold pp_all_roles; destruct r as [|[|[|r']]]; [lia|lia|lia|reflexivity]).
        rewrite Hnin, Hks6; cbn [teach set_fence kn_all kn_lead kstate0]; apply Nat.le_refl.
    - unfold pp_lock_ping_inv; eexists; rewrite Hmb_st7, Hmb6, Hmb_st5_p0, Ip0r, Nat.eqb_refl.
      repeat (match goal with |- _ /\ _ => split end); try reflexivity; try assumption;
        try (intros r Hr; apply Hvc_st7; exact Hr); try (intros Hgt; inversion Hgt).
    - unfold pp_lock_ping_inv; eexists; rewrite Hmb_st7, Hmb6, Hmb_st5_p1, Ip1r, Nat.eqb_refl.
      repeat (match goal with |- _ /\ _ => split end); try reflexivity; try assumption;
        try (intros r Hr; apply Hvc_st7; exact Hr); try (intros Hgt; inversion Hgt).
    - intros m Hnr' Hn0 Hn1. rewrite Hmb_st7, Hmb6, (Hmb_st5_none m Hnr' Hn0 Hn1); reflexivity.
    - apply Hcnt0.
    - apply Hcnt0.
    - apply Hcnt0.
    - apply Hcnt0.
    - intros s _; apply Hcnt0.
    - intros s Hs. unfold pp_lock_stage_inv.
      replace (2 * 0 * C) with 0 by (clear; lia). rewrite rev_of_0 by exact HR.
      destruct (Hmb_st5_full s Hs) as (mbf & mbe & Hf & He & Iaf & Iae & Irf & Ire &
        Pf & Af & Ptf & If' & Cf & Sf & Pe & Ae & Pte & Ie' & Ce & Se).
      eexists _, _; rewrite !Hmb_st7, !Hmb6, Hf, He, Irf, Ire, !Nat.eqb_refl.
      repeat (match goal with |- _ /\ _ => split end);
        try reflexivity; try exact Iaf; try exact Iae; try exact Irf; try exact Ire;
        try exact Pf; try exact Af; try exact Ptf; try exact If'; try exact Cf; try exact Sf;
        try exact Pe; try exact Ae; try exact Pte; try exact Ie'; try exact Ce; try exact Se.
      + intros r Hr; split; apply Hvc_st7; exact Hr.
      + apply Nat.le_0_l.
      + intros Hgt; inversion Hgt.
      + intros x _; split; [rewrite Hsl_st7, Hsl6, Hsl5; reflexivity|].
        split; [unfold ks7, pp_bar0; cbn [teach set_kn kn_rf]; rewrite Hks6; cbn [teach set_fence kn_rf kstate0]; reflexivity|].
        intros _; rewrite Hsl_st7, Hsl6, Hsl5; repeat split; reflexivity.
  Qed.

  Lemma pp_ksched_init :
    exists tr st ks p,
      pp_ksched (pp_st0 rp) kstate0 (pp_progs rp P) tr st ks p /\
      pp_lock_inv 0 st ks p.
  Proof.
    pose proof Hpok as (_ & Hini & _ & _ & _ & _).
    destruct (pp_ksched_sc_list 0 (pp_init_pre P 0) (pp_st0 rp) kstate0 (pp_progs rp P)
                ([pp_bar0] ++ pp_role_main rp P 0) eq_refl eq_refl ltac:(lia) (Hini 0 ltac:(lia))
                eq_refl (fun _ _ => eq_refl))
      as (tr0 & st0 & p0 & Hk0 & Hp0_0 & Hp0_o & E0_nr & E0_ns & E0_th & E0_sl & E0_mb & _ & E0_br & _ & E0_uf & E0_ro & E0_rv & _).
    destruct (pp_ksched_sc_list 1 (pp_init_pre P 1) st0 kstate0 p0
                ([pp_bar0] ++ pp_role_main rp P 1) E0_nr E0_th ltac:(lia) (Hini 1 ltac:(lia))
                ltac:(rewrite Hp0_o by lia; reflexivity)
                ltac:(intros rg _; rewrite E0_ro by lia; reflexivity))
      as (tr1 & st1 & p1 & Hk1 & Hp1_1 & Hp1_o & E1_nr & E1_ns & E1_th & E1_sl & E1_mb & _ & E1_br & _ & E1_uf & E1_ro & E1_rv & _).
    destruct (pp_ksched_sc_list 2 (pp_init_pre P 2) st1 kstate0 p1
                (pp_mbar_inits_from 0 ++ [pp_bar0] ++ pp_role_main rp P pp_prod)
                E1_nr E1_th ltac:(lia) (Hini 2 ltac:(lia))
                ltac:(rewrite Hp1_o, Hp0_o by lia; unfold pp_progs, pp_prod; cbn; rewrite pp_mbar_inits_from_0, !app_assoc; reflexivity)
                ltac:(intros rg _; rewrite E1_ro, E0_ro by lia; reflexivity))
      as (tr2 & st2 & p2 & Hk2 & Hp2_2 & Hp2_o & E2_nr & E2_ns & E2_th & E2_sl & E2_mb & _ & E2_br & _ & E2_uf & E2_ro & E2_rv & _).
    destruct (pp_ksched_init_mbars 0 st2 kstate0 p2 ltac:(lia) E2_nr ltac:(rewrite E2_ns, E1_ns, E0_ns; reflexivity) E2_th ltac:(rewrite E2_uf, E1_uf, E0_uf; reflexivity)
                ltac:(rewrite E2_br, E1_br, E0_br; reflexivity) ltac:(intros s; rewrite E2_sl, E1_sl, E0_sl; reflexivity)
                ltac:(intros r Hr; destruct (E2_rv r) as (? & ? & ? & ?), (E1_rv r) as (? & ? & ? & ?), (E0_rv r) as (? & ? & ? & ?); repeat split; cbn in *; congruence)
                Hp2_2 ltac:(intros s Hs; lia) ltac:(intros m _; rewrite E2_mb, E1_mb, E0_mb; reflexivity))
      as (tr3 & st3 & p3 & Hk3 & Hp3_p & Hp3_o & E3_nr & E3_ns & E3_th & E3_uf & E3_br & E3_sl & E3_ro & E3_q & E3_mb & E3_no).
    assert (Hwf_p0 : act_wf st3 (ActMbarInit pp_prod (pp_mping0 R) 128) = true)
      by (apply pp_act_wf_mbar_op; [exact E3_nr | exact E3_th | unfold pp_prod; lia]).
    assert (Hn_p0 : es_mbars st3 (pp_mping0 R) = None)
      by (apply E3_no; intros s Hs; unfold pp_mping0, pp_mfull, pp_mempty; lia).
    set (rs4 := set_role_vc (es_roles st3 pp_prod) (vc_inc pp_prod (rs_vc (es_roles st3 pp_prod)))).
    set (mb_p0 := mk_mbar_record 128 pp_prod (vc_inc pp_prod (rs_vc (es_roles st3 pp_prod))) false 0 0 0 0 0 vc_empty [] (fun _ => None)).
    set (st4 := upd_mbar (upd_role st3 pp_prod rs4) (pp_mping0 R) mb_p0).
    assert (Hs4 : epoch_step st3 (ActMbarInit pp_prod (pp_mping0 R) 128) = Some st4)
      by (rewrite epoch_step_unfold_wf by exact Hwf_p0; cbn [epoch_step_core]; rewrite Hn_p0; reflexivity).
    set (p4 := set_prog p3 pp_prod ([ActMbarInit pp_prod (pp_mping1 R) 128; ActFenceMbarInit pp_prod; pp_bar0] ++ pp_role_main rp P pp_prod)).
    assert (Hrd4 : bridge_ready st3 p3 (ActMbarInit pp_prod (pp_mping0 R) 128) p4)
      by (eapply ReadyRole; [exact Hp3_p | reflexivity]).
    assert (Hwf_p1 : act_wf st4 (ActMbarInit pp_prod (pp_mping1 R) 128) = true)
      by (apply pp_act_wf_mbar_op; [exact E3_nr | exact E3_th | unfold pp_prod; lia]).
    assert (Hn_p1 : es_mbars st4 (pp_mping1 R) = None).
    { unfold st4; cbn [es_mbars upd_mbar upd_role].
      rewrite (proj2 (Nat.eqb_neq (pp_mping1 R) (pp_mping0 R)) ltac:(unfold pp_mping0, pp_mping1; lia)).
      apply E3_no; intros s Hs; unfold pp_mping1, pp_mfull, pp_mempty; lia. }
    set (rs5 := set_role_vc (es_roles st4 pp_prod) (vc_inc pp_prod (rs_vc (es_roles st4 pp_prod)))).
    set (mb_p1 := mk_mbar_record 128 pp_prod (vc_inc pp_prod (rs_vc (es_roles st4 pp_prod))) false 0 0 0 0 0 vc_empty [] (fun _ => None)).
    set (st5 := upd_mbar (upd_role st4 pp_prod rs5) (pp_mping1 R) mb_p1).
    assert (Hs5 : epoch_step st4 (ActMbarInit pp_prod (pp_mping1 R) 128) = Some st5)
      by (rewrite epoch_step_unfold_wf by exact Hwf_p1; cbn [epoch_step_core]; rewrite Hn_p1; reflexivity).
    set (p5 := set_prog p4 pp_prod ([ActFenceMbarInit pp_prod; pp_bar0] ++ pp_role_main rp P pp_prod)).
    assert (Hrd5 : bridge_ready st4 p4 (ActMbarInit pp_prod (pp_mping1 R) 128) p5)
      by (eapply ReadyRole; [unfold p4, set_prog; rewrite Nat.eqb_refl; reflexivity | reflexivity]).
    assert (Hwf_fn : act_wf st5 (ActFenceMbarInit pp_prod) = true)
      by (apply pp_act_wf_mbar_op; [exact E3_nr | exact E3_th | unfold pp_prod; lia]).
    set (st6 := mk_epoch_state (es_n_roles st5) (es_n_slots st5) (es_role_threads st5)
                  (es_roles st5) (es_slots st5)
                  (fun m => match es_mbars st5 m with
                            | Some mb => if Nat.eqb (mb_init_role mb) pp_prod
                                         then Some (mk_mbar_record (mb_init_arrivals mb) (mb_init_role mb)
                                                      (rs_vc (es_roles st5 pp_prod)) true
                                                      (mb_phase mb) (mb_arrived mb) (mb_pending_tx mb)
                                                      (mb_issued_tmas mb) (mb_completed_tmas mb)
                                                      (mb_phase_vc mb) (mb_phase_slots mb) (mb_completed_vcs mb))
                                         else Some mb
                            | None => None end)
                  (es_mbar_ids st5) (es_bars st5) (es_syncs st5) (es_unfenced st5)).
    assert (Hs6 : epoch_step st5 (ActFenceMbarInit pp_prod) = Some st6)
      by (rewrite epoch_step_unfold_wf by exact Hwf_fn; reflexivity).
    set (p6 := set_prog p5 pp_prod (pp_bar0 :: pp_role_main rp P pp_prod)).
    assert (Hrd6 : bridge_ready st5 p5 (ActFenceMbarInit pp_prod) p6)
      by (eapply ReadyRole; [unfold p5, set_prog; rewrite Nat.eqb_refl; reflexivity | reflexivity]).
    set (ks6 := teach st5 st6 kstate0 (ActFenceMbarInit pp_prod)).
    destruct (pp_ksched_init_bar0 st5 st6 ks6 p6 E3_nr E3_ns E3_th E3_uf E3_br E3_sl
                ltac:(intros r Hr; unfold st5, st4; cbn; destruct (Nat.eqb_spec r pp_prod) as [->|]; cbn; apply E3_q; exact Hr)
                E3_nr E3_ns E3_th E3_uf E3_br eq_refl eq_refl (fun _ => eq_refl) eq_refl)
      as (tr7 & st7 & ks7 & p7 & Hk7 & Hinv0).
    - intros r Hr. unfold p6, p5, p4, set_prog; rewrite !(proj2 (Nat.eqb_neq r pp_prod) ltac:(unfold pp_prod; lia));
        rewrite Hp3_o, Hp2_o, Hp1_o, Hp0_o by (unfold pp_prod; lia); unfold pp_progs;
        rewrite (proj2 (Nat.ltb_ge r 3) Hr); reflexivity.
    - unfold p6, p5, p4, set_prog; cbn; rewrite Hp3_o, Hp2_o, Hp1_o by (unfold pp_prod; lia); exact Hp0_0.
    - unfold p6, p5, p4, set_prog; cbn; rewrite Hp3_o, Hp2_o by (unfold pp_prod; lia); exact Hp1_1.
    - unfold p6, set_prog; rewrite Nat.eqb_refl; reflexivity.
    - intros s Hs; destruct (E3_mb s Hs) as (mbf & mbe & Hf & He & Hrest).
      exists mbf, mbe; unfold st5, st4; cbn [es_mbars upd_mbar upd_role].
      rewrite (proj2 (Nat.eqb_neq (pp_mfull s) (pp_mping1 R)) ltac:(unfold pp_mfull, pp_mping1; lia)),
              (proj2 (Nat.eqb_neq (pp_mfull s) (pp_mping0 R)) ltac:(unfold pp_mfull, pp_mping0; lia)),
              (proj2 (Nat.eqb_neq (pp_mempty R s) (pp_mping1 R)) ltac:(unfold pp_mempty, pp_mping1; lia)),
              (proj2 (Nat.eqb_neq (pp_mempty R s) (pp_mping0 R)) ltac:(unfold pp_mempty, pp_mping0; lia)), Hf, He.
      repeat split; tauto.
    - exists mb_p0; unfold st5, st4; cbn [es_mbars upd_mbar upd_role].
      rewrite (proj2 (Nat.eqb_neq (pp_mping0 R) (pp_mping1 R)) ltac:(unfold pp_mping0, pp_mping1; lia)), Nat.eqb_refl; repeat split; reflexivity.
    - exists mb_p1; unfold st5; cbn [es_mbars upd_mbar upd_role]; rewrite Nat.eqb_refl; repeat split; reflexivity.
    - intros m Hnr' Hn0 Hn1; unfold st5, st4; cbn [es_mbars upd_mbar upd_role].
      rewrite (proj2 (Nat.eqb_neq m (pp_mping1 R)) Hn1), (proj2 (Nat.eqb_neq m (pp_mping0 R)) Hn0), (E3_no m Hnr'); reflexivity.
    - exists (tr0 ++ tr1 ++ tr2 ++ tr3 ++
              [(ActMbarInit pp_prod (pp_mping0 R) 128, act_phase st3 (ActMbarInit pp_prod (pp_mping0 R) 128));
               (ActMbarInit pp_prod (pp_mping1 R) 128, act_phase st4 (ActMbarInit pp_prod (pp_mping1 R) 128));
               (ActFenceMbarInit pp_prod, act_phase st5 (ActFenceMbarInit pp_prod))] ++ tr7),
             st7, ks7, p7.
      split; [|exact Hinv0].
      eapply pp_ksched_trans; [exact Hk0|].
      eapply pp_ksched_trans; [exact Hk1|].
      eapply pp_ksched_trans; [exact Hk2|].
      eapply pp_ksched_trans; [exact Hk3|].
      cbn [app].
      econstructor; [exact Hrd4 | exact Hs4 | reflexivity | cbn [teach]].
      econstructor; [exact Hrd5 | exact Hs5 | reflexivity | cbn [teach]].
      econstructor; [exact Hrd6 | exact Hs6 | reflexivity | exact Hk7].
  Qed.

  (** *** 5c. Producer TMA issue & completion lockstep helpers *)

  Lemma pp_ksched_tma_issues : forall s q (slots : list slot_id) rem k st ks p tail,
    s < R ->
    es_n_roles st = 3 -> es_n_slots st = ppr_n_slots rp ->
    es_role_threads st = pp_threads -> es_unfenced st = [] ->
    NoDup rem ->
    Forall (fun x => In x (ppr_stage_slots rp s)) rem ->
    (forall x, In x rem ->
      sl_owner (es_slots st x) = OwnerNone /\
      sl_proxy (es_slots st x) <> VisGeneric /\
      slot_writer_happens_before (rs_vc (es_roles st pp_prod)) (es_slots st x) = true /\
      slot_readers_happen_before (rs_vc (es_roles st pp_prod)) (es_slots st x) = true /\
      knows_writer st ks (kn_lead ks pp_prod) x = true /\
      knows_readers st (kn_lead ks pp_prod) x = true /\
      knows_store_fence st ks (kn_lead ks pp_prod) x = true /\
      kn_rf ks x = []) ->
    knows_mbar ks (kn_lead ks pp_prod) (pp_mfull s) = true ->
    count_of (kn_lead ks pp_prod) (FPhase (pp_mfull s)) = q ->
    p pp_prod = map (fun x => ActMbarTmaIssue pp_prod (pp_mfull s) [x]) rem ++ tail ->
    (exists mbf,
      es_mbars st (pp_mfull s) = Some mbf /\
      mb_init_arrivals mbf = 1 /\ mb_init_role mbf = pp_prod /\ mb_fenced_init mbf = true /\
      mb_phase mbf = q /\ mb_arrived mbf = 1 /\ mb_pending_tx mbf = length slots /\
      mb_issued_tmas mbf = k /\ mb_completed_tmas mbf = 0 /\
      (forall x, In x (mb_phase_slots mbf) -> sl_owner (es_slots st x) = OwnerTma (pp_mfull s) q)) ->
    exists tr st' p' mbf',
      pp_ksched st ks p tr st' ks p' /\
      p' pp_prod = tail /\ (forall r, r <> pp_prod -> p' r = p r) /\
      es_n_roles st' = 3 /\ es_n_slots st' = ppr_n_slots rp /\
      es_role_threads st' = pp_threads /\ es_unfenced st' = [] /\
      es_roles st' = es_roles st /\ es_bars st' = es_bars st /\ es_syncs st' = es_syncs st /\
      (forall m, m <> pp_mfull s -> es_mbars st' m = es_mbars st m) /\
      es_mbars st' (pp_mfull s) = Some mbf' /\
      mb_init_arrivals mbf' = 1 /\ mb_init_role mbf' = pp_prod /\ mb_fenced_init mbf' = true /\
      mb_phase mbf' = q /\ mb_arrived mbf' = 1 /\ mb_pending_tx mbf' = length slots /\
      mb_issued_tmas mbf' = k + length rem /\ mb_completed_tmas mbf' = 0 /\
      (forall x, In x rem -> In x (mb_phase_slots mbf') /\ sl_owner (es_slots st' x) = OwnerTma (pp_mfull s) q) /\
      (forall x, ~ In x rem -> es_slots st' x = es_slots st x) /\
      (forall mbf0, es_mbars st (pp_mfull s) = Some mbf0 ->
        mb_init_vc mbf' = mb_init_vc mbf0 /\ mb_phase_vc mbf' = mb_phase_vc mbf0 /\
        mb_completed_vcs mbf' = mb_completed_vcs mbf0 /\
        (forall x, In x (mb_phase_slots mbf0) -> In x (mb_phase_slots mbf')) /\
        (forall x, In x (mb_phase_slots mbf') -> In x (mb_phase_slots mbf0) \/ In x rem)).
  Proof.
    intros s q slots rem. induction rem as [|x rem IH]; intros k st ks p tail Hs Hnr Hns Hth Huf Hnd Hall Hxok Hkm Hkp Hpp Hmbf.
    - destruct Hmbf as (mbf & Em & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
      exists [], st, p, mbf; cbn [map app length] in Hpp |- *; rewrite Nat.add_0_r.
      repeat (match goal with |- _ /\ _ => split end);
        try assumption; try reflexivity; try apply PPKSNil;
        try (intros y Hy; contradiction);
        try (intros mbf0 Em0; rewrite Em in Em0; injection Em0 as ->; repeat split; auto).
    - inversion Hnd as [|? ? Hnin Hnd']; subst x0 l.
      inversion Hall as [|? ? Hxin Hall']; subst x0 l.
      destruct Hmbf as (mbf & Em & Iaf & Irf & Ifn & Hph & Har & Hpt & Hiss & Hcmp & Hps).
      destruct (Hxok x (or_introl eq_refl)) as (Hown & Hprx & Hwhb & Hrhb & Hkw & Hkr & Hksf & Hkrf).
      cbn [map app] in Hpp.
      set (a := ActMbarTmaIssue pp_prod (pp_mfull s) [x]).
      assert (Hxlt : x < ppr_n_slots rp) by (apply (pp_stage_slots_in s x Hs Hxin)).
      assert (Hwf_a : act_wf st a = true) by (apply pp_act_wf_tma_issue; [exact Hnr | exact Hns | exact Hth | unfold pp_prod; lia | exact Hxlt]).
      assert (Hrd_a : bridge_ready st p a (set_prog p pp_prod (map (fun y => ActMbarTmaIssue pp_prod (pp_mfull s) [y]) rem ++ tail)))
        by (eapply ReadyRole; [exact Hpp | reflexivity]).
      assert (Hvis : mbar_visible_to (rs_vc (es_roles st pp_prod)) pp_prod mbf = true)
        by (unfold mbar_visible_to; rewrite Irf, Nat.eqb_refl; reflexivity).
      assert (Hsf : slot_store_fenced st x = true)
        by (unfold slot_store_fenced; destruct (sl_writer (es_slots st x)) as [[? ?]|]; [destruct (sl_proxy (es_slots st x)); try contradiction; reflexivity | reflexivity]).
      assert (Hrf : slot_reads_fenced st x = true) by (unfold slot_reads_fenced; rewrite Huf; reflexivity).
      assert (Hwr : slot_writable_by (rs_vc (es_roles st pp_prod)) (es_slots st x) = true)
        by (unfold slot_writable_by; rewrite Hown, Hwhb, Hrhb; reflexivity).
      set (mbf1 := mk_mbar_record (mb_init_arrivals mbf) (mb_init_role mbf) (mb_init_vc mbf) (mb_fenced_init mbf)
                     (mb_phase mbf) (mb_arrived mbf) (mb_pending_tx mbf) (S (mb_issued_tmas mbf)) (mb_completed_tmas mbf)
                     (mb_phase_vc mbf) (nat_list_union (mb_phase_slots mbf) [x]) (mb_completed_vcs mbf)).
      set (st1 := upd_slot (upd_mbar st (pp_mfull s) mbf1) x
                    (mk_slot_record (sl_writer (es_slots st x)) (sl_readers (es_slots st x)) VisNone (OwnerTma (pp_mfull s) (mb_phase mbf)))).
      assert (Hs1 : epoch_step st a = Some st1).
      { rewrite epoch_step_unfold_wf by exact Hwf_a. unfold a; cbn [epoch_step_core].
        rewrite Em, Hvis; cbn [forallb andb]. rewrite Hwr, Hrf, Hsf; cbn [andb fold_left].
        unfold st1, mbf1; reflexivity. }
      assert (Hnm : needs_met st ks a = true).
      { unfold a, needs_met, phase_of; rewrite Em, Hph, Hkm, Hkp, Nat.eqb_refl; cbn [forallb andb].
        rewrite Hkw, Hkr, Hksf. unfold knows_read_fences; rewrite Hkrf; reflexivity. }
      set (p1 := set_prog p pp_prod (map (fun y => ActMbarTmaIssue pp_prod (pp_mfull s) [y]) rem ++ tail)).
      destruct (IH (S k) st1 ks p1 tail Hs Hnr Hns Hth Huf Hnd' Hall')
        as (tr2 & st2 & p2 & mbf2 & Hk2 & Hp2p & Hp2o & Fnr & Fns & Fth & Fuf & Fro & Fbr & Fsy & Fmbo & Fmb &
            Fia & Fir & Ffn & Fph & Far & Fpt & Fiss & Fcmp & Fslin & Fslot & Fmbmeta).
      + intros y Hy.
        assert (Hne : y <> x) by (intro E; subst y; contradiction).
        assert (Esl : es_slots st1 y = es_slots st y) by (unfold st1; cbn [es_slots upd_slot upd_mbar]; rewrite (proj2 (Nat.eqb_neq y x) Hne); reflexivity).
        destruct (Hxok y (or_intror Hy)) as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8).
        unfold knows_writer, knows_readers, knows_store_fence, role_env in *.
        rewrite Esl; cbn [es_roles es_n_roles st1 upd_slot upd_mbar]; auto 10.
      + exact Hkm.
      + exact Hkp.
      + unfold p1, set_prog; rewrite Nat.eqb_refl; reflexivity.
      + exists mbf1; unfold st1; cbn [es_mbars upd_slot upd_mbar]; rewrite Nat.eqb_refl.
        repeat (match goal with |- _ /\ _ => split end); try assumption; try reflexivity; [cbn [mb_issued_tmas mbf1]; rewrite Hiss; reflexivity|].
        intros y Hy. cbn [mb_phase_slots mbf1] in Hy. apply nat_list_union_in in Hy as [Hy|[<-|[]]];
          cbn [es_slots upd_slot upd_mbar];
          [destruct (Nat.eqb_spec y x) as [->|Hne]; [cbn; rewrite Hph; reflexivity | apply Hps; exact Hy]
          |rewrite Nat.eqb_refl; cbn; rewrite Hph; reflexivity].
      + exists ((a, act_phase st a) :: tr2), st2, p2, mbf2.
        repeat (match goal with |- _ /\ _ => split end); try assumption; try reflexivity.
        * econstructor; [exact Hrd_a | exact Hs1 | exact Hnm | cbn [teach]; exact Hk2].
        * intros r Hr; rewrite Hp2o by exact Hr; unfold p1, set_prog; rewrite (proj2 (Nat.eqb_neq r pp_prod) Hr); reflexivity.
        * intros m Hm; rewrite Fmbo by exact Hm; unfold st1; cbn [es_mbars upd_slot upd_mbar];
            rewrite (proj2 (Nat.eqb_neq m (pp_mfull s)) Hm); reflexivity.
        * rewrite Fiss; cbn [length]; lia.
        * intros y [<-|Hy].
          -- destruct (Fmbmeta mbf1 ltac:(unfold st1; cbn [es_mbars upd_slot upd_mbar]; rewrite Nat.eqb_refl; reflexivity)) as (_ & _ & _ & Hsub).
             split.
             ++ apply Hsub; cbn [mb_phase_slots mbf1]; apply nat_list_union_in; right; left; reflexivity.
             ++ rewrite (Fslot x Hnin); unfold st1; cbn [es_slots upd_slot upd_mbar]; rewrite Nat.eqb_refl; cbn; rewrite Hph; reflexivity.
          -- apply Fslin; exact Hy.
        * intros y Hy. assert (Hne : y <> x) by (intro E; apply Hy; left; symmetry; exact E).
          assert (Hnr' : ~ In y rem) by (intro E; apply Hy; right; exact E).
          rewrite (Fslot y Hnr'); unfold st1; cbn [es_slots upd_slot upd_mbar];
            rewrite (proj2 (Nat.eqb_neq y x) Hne); reflexivity.
        * intros mbf0 Em0; rewrite Em in Em0; injection Em0 as <-.
          destruct (Fmbmeta mbf1 ltac:(unfold st1; cbn [es_mbars upd_slot upd_mbar]; rewrite Nat.eqb_refl; reflexivity)) as (M1 & M2 & M3 & M4 & M5).
          repeat split; try exact M1; try exact M2; try exact M3.
          -- intros y Hy; apply M4; cbn [mb_phase_slots mbf1]; apply nat_list_union_in; left; exact Hy.
          -- intros y Hy; destruct (M5 y Hy) as [H1|H2]; [|right; right; exact H2].
             cbn [mb_phase_slots mbf1] in H1; apply nat_list_union_in in H1; destruct H1 as [H1|[<-|[]]]; [left; exact H1 | right; left; reflexivity].
  Qed.

  Lemma pp_ksched_tma_completes : forall d s q L st ks p mbf,
    s < R -> 1 <= d ->
    es_n_roles st = 3 -> es_n_slots st = ppr_n_slots rp ->
    es_role_threads st = pp_threads -> es_unfenced st = [] ->
    es_mbars st (pp_mfull s) = Some mbf ->
    mb_init_arrivals mbf = 1 -> mb_init_role mbf = pp_prod -> mb_fenced_init mbf = true ->
    mb_phase mbf = q -> mb_arrived mbf = 1 ->
    mb_issued_tmas mbf = L -> mb_completed_tmas mbf + d = L -> mb_pending_tx mbf = d ->
    (forall x, In x (ppr_stage_slots rp s) ->
      In x (mb_phase_slots mbf) /\ sl_owner (es_slots st x) = OwnerTma (pp_mfull s) q) ->
    (forall x, In x (mb_phase_slots mbf) -> In x (ppr_stage_slots rp s)) ->
    exists tr st' ks' mbf' env_ep,
      pp_ksched st ks p tr st' ks' p /\
      es_n_roles st' = 3 /\ es_n_slots st' = ppr_n_slots rp /\
      es_role_threads st' = pp_threads /\ es_unfenced st' = [] /\
      es_bars st' = es_bars st /\ es_syncs st' = es_syncs st /\
      (forall r, r <> pp_env_role -> es_roles st' r = es_roles st r) /\
      env_ep = S (rs_vc (es_roles st pp_env_role) pp_env_role) /\
      rs_vc (es_roles st' pp_env_role) pp_env_role = env_ep /\
      (forall m, m <> pp_mfull s -> es_mbars st' m = es_mbars st m) /\
      es_mbars st' (pp_mfull s) = Some mbf' /\
      mb_init_arrivals mbf' = 1 /\ mb_init_role mbf' = pp_prod /\
      mb_init_vc mbf' = mb_init_vc mbf /\ mb_fenced_init mbf' = true /\
      mb_phase mbf' = S q /\ mb_arrived mbf' = 0 /\ mb_pending_tx mbf' = 0 /\
      mb_issued_tmas mbf' = 0 /\ mb_completed_tmas mbf' = 0 /\ mb_phase_slots mbf' = [] /\
      mb_completed_vcs mbf' q = Some (vc_set pp_env_role env_ep (mb_phase_vc mbf)) /\
      (forall x, In x (ppr_stage_slots rp s) ->
        es_slots st' x = mk_slot_record (Some (pp_env_role, env_ep)) [] VisBoth OwnerNone) /\
      (forall x, ~ In x (ppr_stage_slots rp s) -> es_slots st' x = es_slots st x) /\
      ks' = mk_kstate (kn_all ks) (kn_lead ks) (kn_fence ks)
              (upd (kn_now ks) (pp_mfull s) [])
              (upd (kn_done ks) (pp_mfull s) (learn (FPhase (pp_mfull s)) (S q) (kn_now ks (pp_mfull s))))
              ((env_ep, (pp_mfull s, S q)) :: kn_env ks) (kn_px ks) (kn_init ks) (kn_rf ks).
  Proof.
    induction d as [|d IH]; intros s q L st ks p mbf Hs Hd Hnr Hns Hth Huf Em Iaf Irf Ifn Hph Har Hiss Hcmp Hpt Hsin Hsub; [lia|].
    set (a := ActMbarTmaComplete (pp_mfull s)).
    assert (Hwf_a : act_wf st a = true) by (apply pp_act_wf_mbar_op; [exact Hnr | exact Hth | exact I]).
    assert (Hrd_a : bridge_ready st p a p) by (eapply ReadyTma; [exact Em | lia]).
    set (mb1 := mk_mbar_record (mb_init_arrivals mbf) (mb_init_role mbf) (mb_init_vc mbf) (mb_fenced_init mbf)
                  (mb_phase mbf) (mb_arrived mbf) d (mb_issued_tmas mbf) (S (mb_completed_tmas mbf))
                  (mb_phase_vc mbf) (mb_phase_slots mbf) (mb_completed_vcs mbf)).
    assert (Hs1 : epoch_step st a = Some (mbar_maybe_complete st (pp_mfull s) mb1)).
    { rewrite epoch_step_unfold_wf by exact Hwf_a. unfold a; cbn [epoch_step_core].
      rewrite Em, Hpt, (proj2 (Nat.ltb_lt (mb_completed_tmas mbf) (mb_issued_tmas mbf)) ltac:(lia)); reflexivity. }
    destruct d as [|d'].
    - (* Final TMA completion: triggers mbar_maybe_complete! *)
      set (st1 := mbar_maybe_complete st (pp_mfull s) mb1).
      assert (Htrig : (mb_arrived mb1 =? mb_init_arrivals mb1) && (mb_pending_tx mb1 =? 0) &&
                      (mb_completed_tmas mb1 =? mb_issued_tmas mb1) = true).
      { unfold mb1; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas];
        rewrite Har, Iaf, Hiss, (proj2 (Nat.eqb_eq (S (mb_completed_tmas mbf)) L) ltac:(lia)); reflexivity. }
      set (env_ep := S (rs_vc (es_roles st pp_env_role) pp_env_role)).
      set (mbf' := mk_mbar_record 1 pp_prod (mb_init_vc mbf) true (S q) 0 0 0 0 vc_empty []
                     (fun p' => if p' =? q then Some (vc_set pp_env_role env_ep (mb_phase_vc mbf)) else mb_completed_vcs mbf p')).
      set (st_base := upd_mbar (upd_role st pp_env_role (set_role_vc (es_roles st pp_env_role) (vc_set pp_env_role env_ep (rs_vc (es_roles st pp_env_role))))) (pp_mfull s) mbf').
      assert (Hst1_eq : st1 =
        fold_left (fun acc x =>
          let sl := es_slots acc x in
          match sl_owner sl with
          | OwnerTma m' p' => if (m' =? pp_mfull s) && (p' =? q)
                              then upd_slot acc x (mk_slot_record (Some (pp_env_role, env_ep)) [] VisBoth OwnerNone)
                              else acc
          | _ => acc
          end) (mb_phase_slots mbf) st_base).
      { unfold st1, mbar_maybe_complete. rewrite Htrig.
        unfold mb1; cbn [mb_phase mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase_vc mb_phase_slots mb_completed_vcs].
        unfold role_env; rewrite Hnr, Hph, Iaf, Irf, Ifn; reflexivity. }
      assert (Hfold_meta :
        es_mbars st1 = es_mbars st_base /\ es_mbar_ids st1 = es_mbar_ids st_base /\
        es_n_roles st1 = es_n_roles st_base /\ es_n_slots st1 = es_n_slots st_base /\
        es_role_threads st1 = es_role_threads st_base /\ es_roles st1 = es_roles st_base /\
        es_bars st1 = es_bars st_base /\ es_unfenced st1 = es_unfenced st_base).
      { rewrite Hst1_eq; apply fold_left_mbars; intros acc x; cbn zeta;
          destruct (sl_owner (es_slots acc x)) as [|?|m' p'|?|?|?]; try (repeat split; reflexivity);
          destruct ((m' =? pp_mfull s) && (p' =? q)); repeat split; reflexivity. }
      assert (Hfold_sy : es_syncs st1 = es_syncs st_base).
      { rewrite Hst1_eq.
        assert (Hsy_gen : forall l acc,
          es_syncs (fold_left (fun a0 y =>
            let sl := es_slots a0 y in
            match sl_owner sl with
            | OwnerTma m' p' => if (m' =? pp_mfull s) && (p' =? q)
                                then upd_slot a0 y (mk_slot_record (Some (pp_env_role, env_ep)) [] VisBoth OwnerNone)
                                else a0
            | _ => a0 end) l acc) = es_syncs acc).
        { induction l as [|y ys IHy]; intros acc; [reflexivity|].
          cbn [fold_left]; rewrite IHy.
          destruct (sl_owner (es_slots acc y)) as [|?|m' p'|?|?|?]; try reflexivity.
          destruct ((m' =? pp_mfull s) && (p' =? q)); reflexivity. }
        apply Hsy_gen. }
      assert (Hfold_sl_in : forall l acc x,
        In x l ->
        (sl_owner (es_slots acc x) = OwnerTma (pp_mfull s) q \/
         es_slots acc x = mk_slot_record (Some (pp_env_role, env_ep)) [] VisBoth OwnerNone) ->
        es_slots (fold_left (fun a0 y =>
          let sl := es_slots a0 y in
          match sl_owner sl with
          | OwnerTma m' p' => if (m' =? pp_mfull s) && (p' =? q)
                              then upd_slot a0 y (mk_slot_record (Some (pp_env_role, env_ep)) [] VisBoth OwnerNone)
                              else a0
          | _ => a0 end) l acc) x = mk_slot_record (Some (pp_env_role, env_ep)) [] VisBoth OwnerNone).
      { induction l as [|y ys IHy]; intros acc x Hin Hstx; [contradiction|]; cbn [fold_left].
        assert (Hpres_done : forall l0 a0, es_slots a0 x = mk_slot_record (Some (pp_env_role, env_ep)) [] VisBoth OwnerNone ->
          es_slots (fold_left (fun a1 z =>
            let sl := es_slots a1 z in
            match sl_owner sl with
            | OwnerTma m' p' => if (m' =? pp_mfull s) && (p' =? q)
                                then upd_slot a1 z (mk_slot_record (Some (pp_env_role, env_ep)) [] VisBoth OwnerNone)
                                else a1
            | _ => a1 end) l0 a0) x = mk_slot_record (Some (pp_env_role, env_ep)) [] VisBoth OwnerNone).
        { induction l0 as [|z zs IHz]; intros a0 Ha0; [exact Ha0|]; cbn [fold_left]; apply IHz; cbv beta zeta.
          destruct (sl_owner (es_slots a0 z)) as [|?|m' p'|?|?|?] eqn:Ez; try exact Ha0.
          destruct ((m' =? pp_mfull s) && (p' =? q)); [cbn [es_slots upd_slot]; destruct (Nat.eqb_spec x z); [reflexivity | exact Ha0] | exact Ha0]. }
        destruct Hin as [<-|Hrest].
        - destruct Hstx as [Hown|Hdone].
          + cbv beta zeta; rewrite Hown, !Nat.eqb_refl; cbn [andb]; apply Hpres_done; cbn [es_slots upd_slot]; rewrite Nat.eqb_refl; reflexivity.
          + cbv beta zeta; rewrite Hdone; cbn [sl_owner]; apply Hpres_done; exact Hdone.
        - apply IHy; [exact Hrest|].
          destruct (Nat.eq_dec x y) as [<-|Hne].
          + cbv beta zeta; destruct Hstx as [Hown|Hdone]; [rewrite Hown, !Nat.eqb_refl; cbn [andb]; right; cbn [es_slots upd_slot]; rewrite Nat.eqb_refl; reflexivity
                                           |rewrite Hdone; cbn [sl_owner]; right; exact Hdone].
          + cbv beta zeta; destruct (sl_owner (es_slots acc y)) as [|?|m' p'|?|?|?]; try exact Hstx;
              destruct ((m' =? pp_mfull s) && (p' =? q)); try exact Hstx;
              cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq x y) Hne); exact Hstx. }
      destruct Hfold_meta as (Fm1 & _ & Fm3 & Fm4 & Fm5 & Fm6 & Fm7 & Fm8).
      set (ks1 := teach st st1 ks a).
      assert (Hks1_eq : ks1 = mk_kstate (kn_all ks) (kn_lead ks) (kn_fence ks)
                          (upd (kn_now ks) (pp_mfull s) [])
                          (upd (kn_done ks) (pp_mfull s) (learn (FPhase (pp_mfull s)) (S q) (kn_now ks (pp_mfull s))))
                          ((env_ep, (pp_mfull s, S q)) :: kn_env ks) (kn_px ks) (kn_init ks) (kn_rf ks)).
      { unfold ks1, a; cbn [teach]; unfold close_phase, phase_of.
        rewrite Em, Hph, Fm1; unfold st_base; cbn [es_mbars upd_mbar upd_role]; rewrite Nat.eqb_refl; cbn [mb_phase mbf'].
        rewrite (proj2 (Nat.eqb_neq q (S q)) ltac:(lia)).
        unfold own_epoch, role_env; rewrite Fm3, Fm6; unfold st_base; cbn [es_n_roles es_roles upd_mbar upd_role].
        rewrite Hnr; change (es_roles st pp_env_role) with (es_roles st 3); unfold pp_env_role; rewrite Nat.eqb_refl;
          cbn [rs_vc set_role_vc]; unfold vc_set; rewrite Nat.eqb_refl; reflexivity. }
      exists [(a, act_phase st a)], st1, ks1, mbf', env_ep.
      repeat (match goal with |- _ /\ _ => split end);
        try reflexivity; try exact Hks1_eq; try exact env_ep.
      + eapply pp_ksched_one; [exact Hrd_a | exact Hs1 | reflexivity].
      + rewrite Fm3; exact Hnr.
      + rewrite Fm4; exact Hns.
      + rewrite Fm5; exact Hth.
      + rewrite Fm8; exact Huf.
      + rewrite Fm7; reflexivity.
      + rewrite Hfold_sy; reflexivity.
      + intros r Hr; rewrite Fm6; unfold st_base; cbn [es_roles upd_mbar upd_role];
          rewrite (proj2 (Nat.eqb_neq r pp_env_role) Hr); reflexivity.
      + rewrite Fm6; unfold st_base; cbn [es_roles upd_mbar upd_role]; rewrite Nat.eqb_refl;
          cbn [rs_vc set_role_vc]; unfold vc_set; rewrite Nat.eqb_refl; reflexivity.
      + intros m Hm; rewrite Fm1; unfold st_base; cbn [es_mbars upd_mbar upd_role];
          rewrite (proj2 (Nat.eqb_neq m (pp_mfull s)) Hm); reflexivity.
      + rewrite Fm1; unfold st_base; cbn [es_mbars upd_mbar upd_role]; rewrite Nat.eqb_refl; reflexivity.
      + cbn [mb_completed_vcs mbf']; rewrite Nat.eqb_refl; reflexivity.
      + intros x Hx; rewrite Hst1_eq; apply Hfold_sl_in; [apply (proj1 (Hsin x Hx))|].
        left; unfold st_base; cbn [es_slots upd_mbar upd_role]; apply (proj2 (Hsin x Hx)).
      + intros x Hnx; rewrite Hst1_eq; transitivity (es_slots st_base x); [|reflexivity].
        apply fold_left_slots_other with (P := fun z => ~ In z (ppr_stage_slots rp s)); [|exact Hnx].
        intros acc y Hy Hnz.
        assert (Hne : x <> y) by (intro E; subst y; apply Hnz, Hsub; exact Hy).
        cbv beta zeta; destruct (sl_owner (es_slots acc y)) as [|?|m' p'|?|?|?]; try reflexivity;
          destruct ((m' =? pp_mfull s) && (p' =? q)); try reflexivity;
          cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq x y) Hne); reflexivity.
    - (* Intermediate TMA completion: [S d' >= 1] pending remaining, no phase completion *)
      set (st1 := upd_mbar st (pp_mfull s) mb1).
      assert (Hst1_eq : mbar_maybe_complete st (pp_mfull s) mb1 = st1).
      { unfold mbar_maybe_complete, mb1; cbn; rewrite andb_false_r; reflexivity. }
      rewrite Hst1_eq in Hs1.
      assert (Htc : teach st st1 ks a = ks).
      { unfold a; cbn [teach]; unfold close_phase, phase_of.
        rewrite Em; unfold st1; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; cbn [mb_phase mb1].
        rewrite Nat.eqb_refl; reflexivity. }
      destruct (IH s q L st1 ks p mb1 Hs ltac:(lia) Hnr Hns Hth Huf
                  ltac:(unfold st1; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; reflexivity)
                  Iaf Irf Ifn Hph Har Hiss ltac:(cbn; lia) eq_refl Hsin Hsub)
        as (tr2 & st2 & ks2 & mbf2 & env_ep & Hk2 & Fnr & Fns & Fth & Fuf & Fbr & Fsy & Fro & Fep & Fepr &
            Fmbo & Fmb & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14).
      exists ((a, act_phase st a) :: tr2), st2, ks2, mbf2, env_ep.
      repeat (match goal with |- _ /\ _ => split end); try assumption; try reflexivity.
      + econstructor; [exact Hrd_a | exact Hs1 | reflexivity | rewrite Htc; exact Hk2].
      + intros m Hm; rewrite Fmbo by exact Hm; unfold st1; cbn [es_mbars upd_mbar];
          rewrite (proj2 (Nat.eqb_neq m (pp_mfull s)) Hm); reflexivity.
  Qed.

  Lemma pp_ks_bounded_step_know : forall st st' ks ks',
    ks_bounded st ks ->
    (forall r, own_epoch st r <= own_epoch st' r) ->
    (forall r, kn_fence ks r <= kn_fence ks' r) ->
    (forall m, phase_of st m <= phase_of st' m) ->
    (forall r, kbound (cur_bound st' ks') (kn_all ks' r) /\ kbound (cur_bound st' ks') (kn_lead ks' r)) ->
    (forall m, kbound (cur_bound st' ks') (kn_now ks' m) /\ kbound (cur_bound st' ks') (kn_done ks' m)) ->
    (forall x, kbound (cur_bound st' ks') (kn_rf ks' x)) ->
    ks_bounded st' ks'.
  Proof. intros * _ _ _ _ H1 H2 H3; exact (conj H1 (conj H2 H3)). Qed.

  Lemma pp_kbound_mono_st : forall st st' ks ks' k,
    (forall r, own_epoch st r <= own_epoch st' r) ->
    (forall r, kn_fence ks r <= kn_fence ks' r) ->
    (forall m, phase_of st m <= phase_of st' m) ->
    kbound (cur_bound st ks) k ->
    kbound (cur_bound st' ks') k.
  Proof.
    intros st st' ks ks' k H1 H2 H3 Hk; apply kbound_mono with (B1 := cur_bound st ks);
      [intros [r|r|m]; cbn [cur_bound]; [apply H1 | apply H2 | apply H3] | exact Hk].
  Qed.

  (** *** 5c. Producer single-chunk schedule *)

  Lemma pp_ksched_prod_chunk : forall g st ks p prod_tail,
    g < N ->
    let s := g mod R in
    let q := rev_of R g s in
    es_n_roles st = 3 -> es_n_slots st = ppr_n_slots rp ->
    es_role_threads st = pp_threads -> es_unfenced st = [] ->
    p pp_prod = pp_prod_chunk_acts rp g (pp_prod_ch P g) ++ prod_tail ->
    rs_wgmma_queue (es_roles st pp_prod) = [] ->
    rs_wgmma_pending_smem (es_roles st pp_prod) = [] ->
    rs_wgmma_pending_regs (es_roles st pp_prod) = [] ->
    pp_mbar_known ks (kn_lead ks pp_prod) ->
    ks_bounded st ks ->
    pp_lock_stage_inv st ks g s ->
    exists tr st' ks' p' mbf' cvc_f env_ep,
      pp_ksched st ks p tr st' ks' p' /\
      p' pp_prod = prod_tail /\ (forall r, r <> pp_prod -> p' r = p r) /\
      es_n_roles st' = 3 /\ es_n_slots st' = ppr_n_slots rp /\
      es_role_threads st' = pp_threads /\ es_unfenced st' = [] /\
      es_bars st' = es_bars st /\ es_syncs st' = es_syncs st /\
      (forall r, r < 3 -> r <> pp_prod -> es_roles st' r = es_roles st r) /\
      (forall r x, r < 3 -> rs_vc (es_roles st r) x <= rs_vc (es_roles st' r) x) /\
      rs_wgmma_queue (es_roles st' pp_prod) = [] /\
      rs_wgmma_pending_smem (es_roles st' pp_prod) = [] /\
      rs_wgmma_pending_regs (es_roles st' pp_prod) = [] /\
      env_ep = S (rs_vc (es_roles st pp_env_role) pp_env_role) /\
      rs_vc (es_roles st' pp_env_role) pp_env_role = env_ep /\
      (forall m, m <> pp_mfull s -> es_mbars st' m = es_mbars st m) /\
      es_mbars st' (pp_mfull s) = Some mbf' /\
      mb_init_arrivals mbf' = 1 /\ mb_init_role mbf' = pp_prod /\
      mb_fenced_init mbf' = true /\
      (forall r, r < 3 -> mb_init_vc mbf' pp_prod <= rs_vc (es_roles st' r) pp_prod) /\
      mb_phase mbf' = S q /\ mb_arrived mbf' = 0 /\ mb_pending_tx mbf' = 0 /\
      mb_issued_tmas mbf' = 0 /\ mb_completed_tmas mbf' = 0 /\ mb_phase_slots mbf' = [] /\
      mb_completed_vcs mbf' q = Some cvc_f /\ env_ep <= cvc_f pp_env_role /\
      (forall x, In x (ppr_stage_slots rp s) ->
        es_slots st' x = mk_slot_record (Some (pp_env_role, env_ep)) [] VisBoth OwnerNone) /\
      (forall x, ~ In x (ppr_stage_slots rp s) -> es_slots st' x = es_slots st x) /\
      ks_bounded st' ks' /\
      kn_all ks' = kn_all ks /\ kn_fence ks' = kn_fence ks /\
      kn_px ks' = kn_px ks /\ kn_init ks' = kn_init ks /\ kn_rf ks' = kn_rf ks /\
      (forall r, r <> pp_prod -> kn_lead ks' r = kn_lead ks r) /\
      (forall f, count_of (kn_lead ks pp_prod) f <= count_of (kn_lead ks' pp_prod) f) /\
      q <= count_of (kn_lead ks' pp_prod) (FPhase (pp_mempty R s)) /\
      (forall m, m <> pp_mfull s -> kn_done ks' m = kn_done ks m) /\
      S q <= count_of (kn_done ks' (pp_mfull s)) (FPhase (pp_mfull s)) /\
      q <= count_of (kn_done ks' (pp_mfull s)) (FPhase (pp_mempty R s)) /\
      find (fun e => fst e =? env_ep) (kn_env ks') = Some (env_ep, (pp_mfull s, S q)) /\
      (forall e0 m0 ph0,
        e0 <= rs_vc (es_roles st pp_env_role) pp_env_role ->
        find (fun e => fst e =? e0) (kn_env ks) = Some (e0, (m0, ph0)) ->
        find (fun e => fst e =? e0) (kn_env ks') = Some (e0, (m0, ph0))).
  Proof.
    intros g st ks p prod_tail Hg s q Hnr Hns Hth Huf Hpp Hq0 Hps0 Hpr0 Hmk Hbd Hstg.
    assert (Hs : s < R) by (unfold s; apply Nat.mod_upper_bound; lia).
    pose proof Hpok as (_ & _ & Hpc_ok & _).
    destruct (Hpc_ok g Hg) as (Hpre_sc & Hmid_sc & Hpost_sc).
    assert (Hq_div : q = g / R) by (unfold q, s; rewrite rev_of_at; [reflexivity | exact HR]).
    unfold pp_prod_chunk_acts in Hpp; cbv zeta in Hpp; fold R in Hpp; fold s in Hpp; rewrite <- Hq_div in Hpp; rewrite <- !app_assoc in Hpp.
    (* Step 1: ppp_pre *)
    destruct (pp_ksched_sc_list pp_prod (ppp_pre (pp_prod_ch P g)) st ks p _ Hnr Hth ltac:(unfold pp_prod; lia) Hpre_sc Hpp)
      as (tr1 & st1 & p1 & Hk1 & Hp1p & Hp1o & N1 & Ns1 & Th1 & Sl1 & Mb1 & _ & Br1 & Sy1 & Uf1 & Roo1 & Ro1 & _).
    { intros rg _; unfold reg_in_flight; rewrite Hq0, Hpr0; reflexivity. }
    (* Step 2: ActMbarTryWait pp_prod (pp_mempty R s) (negb (Nat.odd q)) true *)
    destruct Hstg as (mbf & mbe & Emf & Eme & Iaf & Iae & Irf & Ire & Ifnf & Ifne &
      Ivc & Phf & Phe & Arf & Ptf & Isf & Cmf & Slf & Are & Pte & Ise & Cme & Sle &
      Hpl_le & Hpos & Hslot0).
    fold q in Phf, Phe, Hpl_le, Hpos, Hslot0.
    assert (Hst1_env : rs_vc (es_roles st1 pp_env_role) pp_env_role = rs_vc (es_roles st pp_env_role) pp_env_role)
      by (rewrite Roo1 by (unfold pp_env_role, pp_prod; lia); reflexivity).
    assert (Hbd1 : ks_bounded st1 ks).
    { apply pp_ks_bounded_vc_mono with (st := st); [| |exact Hbd].
      - intros r; unfold own_epoch; destruct (Ro1 r) as [-> _]; lia.
      - intros m; unfold phase_of; rewrite Mb1; lia. }
    set (aw := ActMbarTryWait pp_prod (pp_mempty R s) (negb (Nat.odd q)) true).
    assert (Hwf_w : act_wf st1 aw = true)
      by (unfold aw; apply pp_act_wf_mbar_op; [exact N1 | exact Th1 | unfold pp_prod; lia]).
    cbn [app] in Hp1p.
    set (p2_next := set_prog p1 pp_prod (ppp_mid (pp_prod_ch P g) ++
        [ActMbarExpectTx pp_prod (pp_mfull s) (length (ppr_stage_slots rp s)) true] ++
        map (fun x => ActMbarTmaIssue pp_prod (pp_mfull s) [x]) (ppr_stage_slots rp s) ++
        ppp_post (pp_prod_ch P g) ++ prod_tail)).
    assert (Hrd_w : bridge_ready st1 p1 aw p2_next)
      by (eapply ReadyRole; [exact Hp1p | reflexivity]).
    assert (Hnm_w : needs_met st1 ks aw = true).
    { unfold aw; cbn [needs_met]; unfold phase_of; rewrite Mb1, Eme, Phe.
      destruct Hmk as [Hmks _]; destruct (Hmks s Hs) as [_ Hme_kn]; rewrite Hme_kn.
      apply Nat.leb_le; exact Hpl_le. }
    assert (Hwait : exists tr2 st2 ks2 p2,
      pp_ksched st1 ks p1 tr2 st2 ks2 p2 /\
      p2 pp_prod = ppp_mid (pp_prod_ch P g) ++
                   [ActMbarExpectTx pp_prod (pp_mfull s) (length (ppr_stage_slots rp s)) true] ++
                   map (fun x => ActMbarTmaIssue pp_prod (pp_mfull s) [x]) (ppr_stage_slots rp s) ++
                   ppp_post (pp_prod_ch P g) ++ prod_tail /\
      (forall r, r <> pp_prod -> p2 r = p1 r) /\
      es_n_roles st2 = 3 /\ es_n_slots st2 = ppr_n_slots rp /\
      es_role_threads st2 = pp_threads /\ es_unfenced st2 = [] /\
      es_slots st2 = es_slots st /\ es_mbars st2 = es_mbars st /\
      es_bars st2 = es_bars st /\ es_syncs st2 = es_syncs st /\
      (forall r, r <> pp_prod -> es_roles st2 r = es_roles st1 r) /\
      (forall r x, r < 3 -> rs_vc (es_roles st1 r) x <= rs_vc (es_roles st2 r) x) /\
      rs_wgmma_queue (es_roles st2 pp_prod) = [] /\
      rs_wgmma_pending_smem (es_roles st2 pp_prod) = [] /\
      rs_wgmma_pending_regs (es_roles st2 pp_prod) = [] /\
      ks_bounded st2 ks2 /\
      kn_all ks2 = kn_all ks /\ kn_fence ks2 = kn_fence ks /\
      kn_now ks2 = kn_now ks /\ kn_done ks2 = kn_done ks /\
      kn_env ks2 = kn_env ks /\ kn_px ks2 = kn_px ks /\
      kn_init ks2 = kn_init ks /\ kn_rf ks2 = kn_rf ks /\
      (forall r, r <> pp_prod -> kn_lead ks2 r = kn_lead ks r) /\
      (forall f, count_of (kn_lead ks pp_prod) f <= count_of (kn_lead ks2 pp_prod) f) /\
      q <= count_of (kn_lead ks2 pp_prod) (FPhase (pp_mempty R s)) /\
      count_of (kn_lead ks2 pp_prod) (FPhase (pp_mfull s)) = q /\
      (forall x, In x (ppr_stage_slots rp s) ->
        sl_owner (es_slots st2 x) = OwnerNone /\
        sl_proxy (es_slots st2 x) <> VisGeneric /\
        slot_writer_happens_before (rs_vc (es_roles st2 pp_prod)) (es_slots st2 x) = true /\
        slot_readers_happen_before (rs_vc (es_roles st2 pp_prod)) (es_slots st2 x) = true /\
        knows_writer st2 ks2 (kn_lead ks2 pp_prod) x = true /\
        knows_readers st2 (kn_lead ks2 pp_prod) x = true /\
        knows_store_fence st2 ks2 (kn_lead ks2 pp_prod) x = true /\
        kn_rf ks2 x = [])).
    { destruct (Nat.ltb_spec 0 q) as [Hqpos|Hq0'].
      - destruct (Hpos Hqpos) as (cvc & Hcvc & Hdf & Hde & Hsx).
        set (st2 := upd_role st1 pp_prod (set_role_vc (es_roles st1 pp_prod) (vc_join (rs_vc (es_roles st1 pp_prod)) cvc))).
        assert (Hs2 : epoch_step st1 aw = Some st2).
        { rewrite epoch_step_unfold_wf by exact Hwf_w; unfold aw; cbn [epoch_step_core].
          rewrite Mb1, Eme.
          assert (Hvis : mbar_visible_to (rs_vc (es_roles st1 pp_prod)) pp_prod mbe = true)
            by (unfold mbar_visible_to; rewrite Ifne, Ire, Nat.eqb_refl; reflexivity).
          rewrite Hvis, Phe.
          assert (Hq_succ : exists q', q = S q') by (destruct q as [|q']; [lia | exists q'; reflexivity]).
          destruct Hq_succ as [q' Hq']; rewrite Hq' in *.
          replace (S q' - 1) with q' in Hcvc by lia.
          destruct (Nat.odd (S q')); cbn [negb Bool.eqb]; rewrite Hcvc; reflexivity. }
        set (ks2 := teach st1 st2 ks aw).
        assert (Hks2_eq : ks2 = set_kn ks (kn_all ks)
          (upd (kn_lead ks) pp_prod (know_join (kn_done ks (pp_mempty R s)) (kn_lead ks pp_prod))) (kn_now ks))
          by (unfold ks2, aw; cbn [teach]; reflexivity).
        assert (Hbd2 : ks_bounded st2 ks2).
        { assert (Hoe : forall r, own_epoch st1 r <= own_epoch st2 r)
            by (intros r; unfold own_epoch, st2; cbn [es_roles upd_role]; destruct (Nat.eqb_spec r pp_prod) as [->|]; [cbn; apply vc_join_ge_l | lia]).
          assert (Hphm : forall m, phase_of st1 m <= phase_of st2 m) by (intros m; unfold phase_of, st2; cbn; lia).
          assert (Hfnm : forall r, kn_fence ks r <= kn_fence ks2 r) by (intros r; rewrite Hks2_eq; cbn; lia).
          destruct Hbd1 as (B1 & B2 & B3); split; [|split].
          - intros r; split.
            + rewrite Hks2_eq at 2; cbn [set_kn kn_all]; eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (proj1 (B1 r)).
            + rewrite Hks2_eq at 2; cbn [set_kn kn_lead]; unfold upd; destruct (Nat.eqb_spec r pp_prod) as [->|];
                [apply kbound_join; eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm;
                   [exact (proj2 (B2 (pp_mempty R s))) | exact (proj2 (B1 pp_prod))]
                |eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (proj2 (B1 r))].
          - intros m; split; rewrite Hks2_eq at 2; cbn [set_kn kn_now kn_done];
              eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm;
              [exact (proj1 (B2 m)) | exact (proj2 (B2 m))].
          - intros x; rewrite Hks2_eq at 2; cbn [set_kn kn_rf];
              eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (B3 x). }
        assert (Hkn_le_prod : forall f, count_of (kn_lead ks pp_prod) f <= count_of (kn_lead ks2 pp_prod) f).
        { intros f; rewrite Hks2_eq; cbn [set_kn kn_lead]; unfold upd; rewrite Nat.eqb_refl; apply count_of_join_ge_r. }
        assert (Hkn_done_prod : forall f, count_of (kn_done ks (pp_mempty R s)) f <= count_of (kn_lead ks2 pp_prod) f).
        { intros f; rewrite Hks2_eq; cbn [set_kn kn_lead]; unfold upd; rewrite Nat.eqb_refl; apply count_of_join_ge_l. }
        exists [(aw, act_phase st1 aw)], st2, ks2, p2_next.
        repeat (match goal with |- _ /\ _ => split end);
          try (eapply pp_ksched_one; [exact Hrd_w | exact Hs2 | exact Hnm_w]);
          try (unfold p2_next, set_prog; rewrite Nat.eqb_refl; reflexivity);
          try (intros r Hr; unfold p2_next, set_prog; rewrite (proj2 (Nat.eqb_neq r pp_prod) Hr); reflexivity);
          try (unfold st2; cbn; congruence);
          try (rewrite Hks2_eq; reflexivity);
          try exact Hbd2; try exact Hkn_le_prod.
        + intros r Hr; unfold st2; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq r pp_prod) Hr); reflexivity.
        + intros r x Hr; unfold st2; cbn [es_roles upd_role]; destruct (Nat.eqb_spec r pp_prod) as [->|]; [cbn; apply vc_join_ge_l | lia].
        + unfold st2; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn; destruct (Ro1 pp_prod) as (_ & -> & _); exact Hq0.
        + unfold st2; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn; destruct (Ro1 pp_prod) as (_ & _ & -> & _); exact Hps0.
        + unfold st2; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn; destruct (Ro1 pp_prod) as (_ & _ & _ & ->); exact Hpr0.
        + intros r Hr; rewrite Hks2_eq; cbn [set_kn kn_lead]; unfold upd; rewrite (proj2 (Nat.eqb_neq r pp_prod) Hr); reflexivity.
        + eapply Nat.le_trans; [exact Hde | apply Hkn_done_prod].
        + destruct Hbd2 as (Hb1 & _ & _); pose proof (kbound_count_le _ _ (FPhase (pp_mfull s)) (proj2 (Hb1 pp_prod))) as Hle;
            cbn [cur_bound] in Hle; unfold phase_of in Hle; unfold st2 in Hle; cbn [es_mbars upd_role] in Hle;
            rewrite Mb1, Emf, Phf in Hle.
          pose proof (Nat.le_trans _ _ _ Hdf (Hkn_done_prod (FPhase (pp_mfull s)))) as Hge; lia.
        + intros x Hx. destruct (Hsx x Hx) as (we & Hw & Hpx & Hwe_cvc & _ & Henv & Hrds).
          destruct (Hslot0 x Hx) as (Hown & Hrf & _).
          repeat (match goal with |- _ /\ _ => split end).
          * unfold st2; cbn [es_slots upd_role]; rewrite Sl1; exact Hown.
          * unfold st2; cbn [es_slots upd_role]; rewrite Sl1, Hpx; discriminate.
          * unfold slot_writer_happens_before, st2; cbn [es_slots es_roles upd_role]; rewrite Sl1, Hw, Nat.eqb_refl; cbn [rs_vc set_role_vc];
              unfold vc_happens_after; apply Nat.leb_le; eapply Nat.le_trans; [exact Hwe_cvc | apply vc_join_ge_r].
          * unfold slot_readers_happen_before, st2; cbn [es_slots es_roles upd_role]; rewrite Sl1, Nat.eqb_refl; cbn [rs_vc set_role_vc];
              apply forallb_forall; intros [rr re] Hin; unfold vc_happens_after; apply Nat.leb_le;
              destruct (Hrds rr re Hin) as [Hrc _]; eapply Nat.le_trans; [exact Hrc | apply vc_join_ge_r].
          * unfold knows_writer, st2; cbn [es_slots upd_role]; rewrite Sl1, Hw;
              unfold role_env; cbn [es_n_roles upd_role]; rewrite N1; change pp_env_role with 3; rewrite Nat.eqb_refl;
              rewrite Hks2_eq; cbn [set_kn kn_env]; rewrite Henv; unfold knows; apply Nat.leb_le;
              eapply Nat.le_trans; [exact Hdf | apply Hkn_done_prod].
          * unfold knows_readers, st2; cbn [es_slots upd_role]; rewrite Sl1; apply forallb_forall; intros [rr re] Hin;
              cbn [fst snd]; unfold knows; apply Nat.leb_le;
              destruct (Hrds rr re Hin) as [_ Hrk]; eapply Nat.le_trans; [exact Hrk | apply Hkn_done_prod].
          * unfold knows_store_fence, st2; cbn [es_slots upd_role]; rewrite Sl1, Hw;
              unfold role_env; cbn [es_n_roles upd_role]; rewrite N1; change pp_env_role with 3; rewrite Nat.eqb_refl; reflexivity.
          * rewrite Hks2_eq; cbn [set_kn kn_rf]; exact Hrf.
      - (* q = 0: try_wait still executes, returning Some st1! *)
        assert (Hq_eq : q = 0) by lia.
        assert (Hs2 : epoch_step st1 aw = Some st1).
        { rewrite epoch_step_unfold_wf by exact Hwf_w; unfold aw; cbn [epoch_step_core].
          rewrite Mb1, Eme.
          assert (Hvis : mbar_visible_to (rs_vc (es_roles st1 pp_prod)) pp_prod mbe = true)
            by (unfold mbar_visible_to; rewrite Ifne, Ire, Nat.eqb_refl; reflexivity).
          rewrite Hvis, Phe, Hq_eq; reflexivity. }
        set (ks2 := teach st1 st1 ks aw).
        assert (Hks2_eq : ks2 = set_kn ks (kn_all ks)
          (upd (kn_lead ks) pp_prod (know_join (kn_done ks (pp_mempty R s)) (kn_lead ks pp_prod))) (kn_now ks))
          by (unfold ks2, aw; cbn [teach]; reflexivity).
        assert (Hbd2 : ks_bounded st1 ks2).
        { assert (Hoe : forall r, own_epoch st1 r <= own_epoch st1 r) by (intros; lia).
          assert (Hphm : forall m, phase_of st1 m <= phase_of st1 m) by (intros; lia).
          assert (Hfnm : forall r, kn_fence ks r <= kn_fence ks2 r) by (intros r; rewrite Hks2_eq; cbn; lia).
          destruct Hbd1 as (B1 & B2 & B3); split; [|split].
          - intros r; split.
            + rewrite Hks2_eq at 2; cbn [set_kn kn_all]; eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (proj1 (B1 r)).
            + rewrite Hks2_eq at 2; cbn [set_kn kn_lead]; unfold upd; destruct (Nat.eqb_spec r pp_prod) as [->|];
                [apply kbound_join; eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm;
                   [exact (proj2 (B2 (pp_mempty R s))) | exact (proj2 (B1 pp_prod))]
                |eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (proj2 (B1 r))].
          - intros m; split; rewrite Hks2_eq at 2; cbn [set_kn kn_now kn_done];
              eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm;
              [exact (proj1 (B2 m)) | exact (proj2 (B2 m))].
          - intros x; rewrite Hks2_eq at 2; cbn [set_kn kn_rf];
              eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (B3 x). }
        assert (Hkn_le_prod : forall f, count_of (kn_lead ks pp_prod) f <= count_of (kn_lead ks2 pp_prod) f).
        { intros f; rewrite Hks2_eq; cbn [set_kn kn_lead]; unfold upd; rewrite Nat.eqb_refl; apply count_of_join_ge_r. }
        exists [(aw, act_phase st1 aw)], st1, ks2, p2_next.
        repeat (match goal with |- _ /\ _ => split end);
          try (eapply pp_ksched_one; [exact Hrd_w | exact Hs2 | exact Hnm_w]);
          try (unfold p2_next, set_prog; rewrite Nat.eqb_refl; reflexivity);
          try (intros r Hr; unfold p2_next, set_prog; rewrite (proj2 (Nat.eqb_neq r pp_prod) Hr); reflexivity);
          try (rewrite Hks2_eq; reflexivity);
          try congruence; try exact Hbd2; try exact Hkn_le_prod; try lia.
        + destruct (Ro1 pp_prod) as (_ & -> & _); exact Hq0.
        + destruct (Ro1 pp_prod) as (_ & _ & -> & _); exact Hps0.
        + destruct (Ro1 pp_prod) as (_ & _ & _ & ->); exact Hpr0.
        + intros r Hr; rewrite Hks2_eq; cbn [set_kn kn_lead]; unfold upd; rewrite (proj2 (Nat.eqb_neq r pp_prod) Hr); reflexivity.
        + destruct Hbd2 as (Hb1 & _ & _); pose proof (kbound_count_le _ _ (FPhase (pp_mfull s)) (proj2 (Hb1 pp_prod))) as Hle;
            cbn [cur_bound] in Hle; unfold phase_of in Hle; rewrite Mb1, Emf, Phf, Hq_eq in Hle; lia.
        + intros x Hx. destruct (Hslot0 x Hx) as (Hown & Hrf & H0).
          destruct (H0 Hq_eq) as (Hw & Hrds & Hpx).
          repeat (match goal with |- _ /\ _ => split end);
            try (rewrite Sl1; exact Hown); try (rewrite Sl1, Hpx; discriminate);
            try (unfold slot_writer_happens_before; rewrite Sl1, Hw; reflexivity);
            try (unfold slot_readers_happen_before; rewrite Sl1, Hrds; reflexivity);
            try (unfold knows_writer; rewrite Sl1, Hw; reflexivity);
            try (unfold knows_readers; rewrite Sl1, Hrds; reflexivity);
            try (unfold knows_store_fence; rewrite Sl1, Hw; reflexivity);
            try (rewrite Hks2_eq; cbn [set_kn kn_rf]; exact Hrf). }
    destruct Hwait as (tr2 & st2 & ks2 & p2 & Hk2 & Hp2p & Hp2o & N2 & Ns2 & Th2 & Uf2 & Sl2 & Mb2 & Br2 & Sy2 &
      Ro2o & Vc2 & Q2 & Ps2 & Pr2 & Hbd2 & Kal2 & Kf2 & Knw2 & Kdn2 & Kev2 & Kpx2 & Kin2 & Krf2 & Kld2o & Kld2ge &
      Hpe2 & Hpf2 & Hsl2_ok).
    (* Step 3: ppp_mid *)
    destruct (pp_ksched_sc_list pp_prod (ppp_mid (pp_prod_ch P g)) st2 ks2 p2 _ N2 Th2 ltac:(unfold pp_prod; lia) Hmid_sc Hp2p)
      as (tr3 & st3 & p3 & Hk3 & Hp3p & Hp3o & N3 & Ns3 & Th3 & Sl3 & Mb3 & _ & Br3 & Sy3 & Uf3 & Roo3 & Ro3 & _).
    { intros rg _; unfold reg_in_flight; rewrite Q2, Pr2; reflexivity. }
    (* Step 4: ActMbarExpectTx pp_prod (pp_mfull s) (length (ppr_stage_slots rp s)) true *)
    set (L := length (ppr_stage_slots rp s)).
    destruct (ppr_Hslots_ok rp Hwf s Hs) as (Hsl_ne & Hsl_nd & Hsl_lt).
    assert (HL_pos : 1 <= L) by (unfold L; destruct (ppr_stage_slots rp s); [contradiction | cbn; lia]).
    set (a_etx := ActMbarExpectTx pp_prod (pp_mfull s) L true).
    assert (Hwf_etx : act_wf st3 a_etx = true)
      by (unfold a_etx; apply pp_act_wf_mbar_op; [exact N3 | exact Th3 | unfold pp_prod; lia]).
    assert (Hrd_etx : bridge_ready st3 p3 a_etx
      (set_prog p3 pp_prod (map (fun x => ActMbarTmaIssue pp_prod (pp_mfull s) [x]) (ppr_stage_slots rp s) ++ ppp_post (pp_prod_ch P g) ++ prod_tail)))
      by (eapply ReadyRole; [exact Hp3p | reflexivity]).
    set (mbf_etx := mk_mbar_record 1 pp_prod (mb_init_vc mbf) true q 1 L 0 0 (vc_join (mb_phase_vc mbf) (rs_vc (es_roles st3 pp_prod))) [] (mb_completed_vcs mbf)).
    set (st4 := upd_mbar st3 (pp_mfull s) mbf_etx).
    assert (Hs4 : epoch_step st3 a_etx = Some st4).
    { rewrite epoch_step_unfold_wf by exact Hwf_etx; unfold a_etx; cbn [epoch_step_core].
      rewrite Mb3, Mb2, Emf.
      assert (Hvis : mbar_visible_to (rs_vc (es_roles st3 pp_prod)) pp_prod mbf = true)
        by (unfold mbar_visible_to; rewrite Ifnf, Irf, Nat.eqb_refl; reflexivity).
      rewrite Hvis, Arf, Iaf; cbn [andb Nat.add Nat.leb].
      unfold mbar_maybe_complete; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas].
      rewrite Ptf; cbn [Nat.add]; rewrite (proj2 (Nat.eqb_neq L 0) ltac:(lia)), andb_false_r.
      unfold st4, mbf_etx; rewrite Irf, Ifnf, Phf, Isf, Cmf, Slf; reflexivity. }
    assert (Hmk2 : pp_mbar_known ks2 (kn_lead ks2 pp_prod)).
    { split; [intros s' Hs'; destruct Hmk as [Hmks _]; destruct (Hmks s' Hs') as [H1 H2];
              split; eapply knows_mbar_mono; try exact H1; try exact H2; try exact Kld2ge; rewrite Kin2; reflexivity
             |destruct Hmk as [_ [Hp0 Hp1]];
              split; eapply knows_mbar_mono; try exact Hp0; try exact Hp1; try exact Kld2ge; rewrite Kin2; reflexivity]. }
    assert (Hnm_etx : needs_met st3 ks2 a_etx = true).
    { unfold a_etx; cbn [needs_met]; unfold phase_of; rewrite Mb3, Mb2, Emf, Phf.
      destruct Hmk2 as [Hmks2 _]; rewrite (proj1 (Hmks2 s Hs)), Hpf2, Nat.eqb_refl; reflexivity. }
    set (ks4 := teach st3 st4 ks2 a_etx).
    assert (Hks4_eq : ks4 = set_kn ks2 (kn_all ks2) (kn_lead ks2)
      (upd (kn_now ks2) (pp_mfull s) (know_join (kn_lead ks2 pp_prod) (kn_now ks2 (pp_mfull s))))).
    { unfold ks4, a_etx; cbn [teach]; unfold close_phase, phase_of.
      rewrite Mb3, Mb2, Emf, Phf; unfold st4; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl;
      cbn [mb_phase mbf_etx]; rewrite Nat.eqb_refl; reflexivity. }
    assert (Hbd3 : ks_bounded st3 ks2).
    { apply pp_ks_bounded_vc_mono with (st := st2); [| |exact Hbd2].
      - intros r; unfold own_epoch; destruct (Ro3 r) as [-> _]; lia.
      - intros m; unfold phase_of; rewrite Mb3; lia. }
    assert (Hbd4 : ks_bounded st4 ks4).
    { assert (Hoe : forall r, own_epoch st3 r <= own_epoch st4 r) by (intros r; unfold own_epoch, st4; cbn; lia).
      assert (Hfnm : forall r, kn_fence ks2 r <= kn_fence ks4 r) by (intros r; rewrite Hks4_eq; cbn; lia).
      assert (Hphm : forall m, phase_of st3 m <= phase_of st4 m).
      { intros m; unfold phase_of, st4; cbn [es_mbars upd_mbar];
          destruct (Nat.eqb_spec m (pp_mfull s)) as [->|]; [rewrite Mb3, Mb2, Emf, Phf; cbn; lia | lia]. }
      destruct Hbd3 as (B1 & B2 & B3); split; [|split].
      - intros r; split; eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm;
          rewrite Hks4_eq; cbn [set_kn kn_all kn_lead]; [exact (proj1 (B1 r)) | exact (proj2 (B1 r))].
      - intros m; split.
        + rewrite Hks4_eq at 2; cbn [set_kn kn_now]; unfold upd; destruct (Nat.eqb_spec m (pp_mfull s)) as [->|];
            [apply kbound_join; eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm;
               [exact (proj2 (B1 pp_prod)) | exact (proj1 (B2 (pp_mfull s)))]
            |eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (proj1 (B2 m))].
        + rewrite Hks4_eq at 2; cbn [set_kn kn_done];
            eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (proj2 (B2 m)).
      - intros x; rewrite Hks4_eq at 2; cbn [set_kn kn_rf];
          eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (B3 x). }
    (* Step 5: TMA issues *)
    set (p4 := set_prog p3 pp_prod (map (fun x => ActMbarTmaIssue pp_prod (pp_mfull s) [x]) (ppr_stage_slots rp s) ++ ppp_post (pp_prod_ch P g) ++ prod_tail)).
    assert (Hst4_sl_ok : forall x, In x (ppr_stage_slots rp s) ->
      sl_owner (es_slots st4 x) = OwnerNone /\
      sl_proxy (es_slots st4 x) <> VisGeneric /\
      slot_writer_happens_before (rs_vc (es_roles st4 pp_prod)) (es_slots st4 x) = true /\
      slot_readers_happen_before (rs_vc (es_roles st4 pp_prod)) (es_slots st4 x) = true /\
      knows_writer st4 ks4 (kn_lead ks4 pp_prod) x = true /\
      knows_readers st4 (kn_lead ks4 pp_prod) x = true /\
      knows_store_fence st4 ks4 (kn_lead ks4 pp_prod) x = true /\
      kn_rf ks4 x = []).
    { intros x Hx; destruct (Hsl2_ok x Hx) as (Hown2 & Hpx2 & Hwh2 & Hrh2 & Kwr2 & Krd2 & Ksf2 & Krf2').
      destruct (Ro3 pp_prod) as [Rvc3 _].
      repeat (match goal with |- _ /\ _ => split end).
      - unfold st4; cbn [es_slots upd_mbar]; rewrite Sl3; exact Hown2.
      - unfold st4; cbn [es_slots upd_mbar]; rewrite Sl3; exact Hpx2.
      - unfold st4; cbn [es_slots es_roles upd_mbar]; rewrite Sl3, Rvc3; exact Hwh2.
      - unfold st4; cbn [es_slots es_roles upd_mbar]; rewrite Sl3, Rvc3; exact Hrh2.
      - unfold knows_writer, st4; cbn [es_slots upd_mbar]; rewrite Sl3, Hks4_eq; cbn [set_kn kn_lead kn_env];
          unfold role_env; cbn [es_n_roles upd_mbar]; rewrite N3; unfold knows_writer, role_env in Kwr2; rewrite N2 in Kwr2; exact Kwr2.
      - unfold knows_readers, st4; cbn [es_slots upd_mbar]; rewrite Sl3, Hks4_eq; cbn [set_kn kn_lead]; exact Krd2.
      - unfold knows_store_fence, st4; cbn [es_slots upd_mbar]; rewrite Sl3, Hks4_eq; cbn [set_kn kn_lead kn_px];
          unfold role_env; cbn [es_n_roles upd_mbar]; rewrite N3; unfold knows_store_fence, role_env in Ksf2; rewrite N2 in Ksf2; exact Ksf2.
      - rewrite Hks4_eq; cbn [set_kn kn_rf]; exact Krf2'. }
    destruct (pp_ksched_tma_issues s q (ppr_stage_slots rp s) (ppr_stage_slots rp s) 0 st4 ks4 p4 (ppp_post (pp_prod_ch P g) ++ prod_tail) Hs
                ltac:(unfold st4; cbn; congruence) ltac:(unfold st4; cbn; congruence)
                ltac:(unfold st4; cbn; congruence) ltac:(unfold st4; cbn; congruence)
                Hsl_nd ltac:(apply Forall_forall; auto) Hst4_sl_ok
                ltac:(rewrite Hks4_eq; cbn [set_kn kn_lead kn_init]; destruct Hmk2 as [Hmks2 _]; exact (proj1 (Hmks2 s Hs)))
                ltac:(rewrite Hks4_eq; cbn [set_kn kn_lead]; exact Hpf2)
                ltac:(unfold p4, set_prog; rewrite Nat.eqb_refl; reflexivity))
      as (tr5 & st5 & p5 & mbf5 & Hk5 & Hp5p & Hp5o & N5 & Ns5 & Th5 & Uf5 & Ro5 & Br5 & Sy5 & Mb5o &
          Emf5 & Iaf5 & Irf5 & Ifnf5 & Phf5 & Arf5 & Ptf5 & Isf5 & Cmf5 & Sl5in & Sl5out & Mb5_meta).
    { exists mbf_etx; unfold st4; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl;
        repeat (match goal with |- _ /\ _ => split end); try reflexivity; intros x []. }
    destruct (Mb5_meta mbf_etx ltac:(unfold st4; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl; reflexivity))
      as (Mv5 & Mvc5 & Mcv5 & _ & Hmb5_sub).
    (* Step 6: TMA completions *)
    assert (Hsub5 : forall x, In x (mb_phase_slots mbf5) -> In x (ppr_stage_slots rp s)).
    { intros x Hx; destruct (Hmb5_sub x Hx) as [[]|Hin]; exact Hin. }
    destruct (pp_ksched_tma_completes L s q L st5 ks4 p5 mbf5 Hs HL_pos N5 Ns5 Th5 Uf5 Emf5
                Iaf5 Irf5 Ifnf5 Phf5 Arf5 ltac:(cbn [Nat.add] in Isf5; exact Isf5)
                ltac:(cbn [Nat.add] in Cmf5; lia) Ptf5 Sl5in Hsub5)
      as (tr6 & st6 & ks6 & mbf6 & env_ep & Hk6 & N6 & Ns6 & Th6 & Uf6 & Br6 & Sy6 & Ro6 &
          Heep & Heep_st6 & Mb6o & Emf6 & Iaf6 & Irf6 & Ivc6 & Ifnf6 & Phf6 & Arf6 & Ptf6 &
          Isf6 & Cmf6 & Slf6 & Mcv6 & Sl6in & Sl6out & Hks6_eq).
    assert (Hbd5 : ks_bounded st5 ks4).
    { apply pp_ks_bounded_vc_mono with (st := st4); [| |exact Hbd4].
      - intros r; unfold own_epoch; rewrite Ro5; lia.
      - intros m; unfold phase_of; destruct (Nat.eq_dec m (pp_mfull s)) as [->|Hne];
          [unfold st4; cbn [es_mbars upd_mbar]; rewrite Nat.eqb_refl, Emf5, Phf5; cbn [mb_phase mbf_etx]; lia
          |rewrite Mb5o by exact Hne; lia]. }
    assert (Hbd6 : ks_bounded st6 ks6).
    { assert (Hoe : forall r, own_epoch st5 r <= own_epoch st6 r).
      { intros r; unfold own_epoch; destruct (Nat.eq_dec r pp_env_role) as [->|Hne];
          [rewrite Heep_st6, Heep; lia | rewrite Ro6 by exact Hne; lia]. }
      assert (Hfnm : forall r, kn_fence ks4 r <= kn_fence ks6 r) by (intros r; rewrite Hks6_eq; cbn; lia).
      assert (Hphm : forall m, phase_of st5 m <= phase_of st6 m).
      { intros m; unfold phase_of; destruct (Nat.eq_dec m (pp_mfull s)) as [->|Hne];
          [rewrite Emf5, Emf6, Phf5, Phf6; lia | rewrite Mb6o by exact Hne; lia]. }
      destruct Hbd5 as (B1 & B2 & B3); split; [|split].
      - intros r; split; eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm;
          rewrite Hks6_eq; cbn [kn_all kn_lead]; [exact (proj1 (B1 r)) | exact (proj2 (B1 r))].
      - intros m; split.
        + rewrite Hks6_eq at 2; cbn [kn_now]; unfold upd; destruct (Nat.eqb_spec m (pp_mfull s)) as [->|];
            [apply kbound_nil | eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (proj1 (B2 m))].
        + rewrite Hks6_eq at 2; cbn [kn_done]; unfold upd; destruct (Nat.eqb_spec m (pp_mfull s)) as [->|].
          * apply kbound_learn.
            -- eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (proj1 (B2 (pp_mfull s))).
            -- cbn [cur_bound]; unfold phase_of; rewrite Emf6, Phf6; lia.
          * eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (proj2 (B2 m)).
      - intros x; rewrite Hks6_eq at 2; cbn [kn_rf];
          eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (B3 x). }
    (* Step 7: ppp_post *)
    destruct (pp_ksched_sc_list pp_prod (ppp_post (pp_prod_ch P g)) st6 ks6 p5 prod_tail N6 Th6 ltac:(unfold pp_prod; lia) Hpost_sc Hp5p)
      as (tr7 & st7 & p7 & Hk7 & Hp7p & Hp7o & N7 & Ns7 & Th7 & Sl7 & Mb7 & _ & Br7 & Sy7 & Uf7 & Roo7 & Ro7 & _).
    { intros rg _; unfold reg_in_flight; rewrite (Ro6 pp_prod ltac:(unfold pp_prod, pp_env_role; lia)), Ro5;
        unfold st4; cbn [es_roles upd_mbar]; destruct (Ro3 pp_prod) as (_ & -> & _ & ->); rewrite Q2, Pr2; reflexivity. }
    assert (Hbd7 : ks_bounded st7 ks6).
    { apply pp_ks_bounded_vc_mono with (st := st6); [| |exact Hbd6].
      - intros r; unfold own_epoch; destruct (Ro7 r) as [-> _]; lia.
      - intros m; unfold phase_of; rewrite Mb7; lia. }
    (* Combine all 7 steps! *)
    exists (tr1 ++ tr2 ++ tr3 ++ [(a_etx, act_phase st3 a_etx)] ++ tr5 ++ tr6 ++ tr7),
           st7, ks6, p7, mbf6, (vc_set pp_env_role env_ep (mb_phase_vc mbf5)), env_ep.
    repeat (match goal with |- _ /\ _ => split end).
    - eapply pp_ksched_trans; [exact Hk1|].
      eapply pp_ksched_trans; [exact Hk2|].
      eapply pp_ksched_trans; [exact Hk3|].
      eapply pp_ksched_trans; [eapply pp_ksched_one; [exact Hrd_etx | exact Hs4 | exact Hnm_etx]|].
      eapply pp_ksched_trans; [exact Hk5|].
      eapply pp_ksched_trans; [exact Hk6 | exact Hk7].
    - exact Hp7p.
    - intros r Hr; rewrite Hp7o by exact Hr; rewrite Hp5o by exact Hr; unfold p4, set_prog;
        rewrite (proj2 (Nat.eqb_neq r pp_prod) Hr), Hp3o by exact Hr; rewrite Hp2o by exact Hr; apply Hp1o; exact Hr.
    - exact N7.
    - congruence.
    - exact Th7.
    - congruence.
    - rewrite Br7, Br6, Br5; unfold st4; cbn [es_bars upd_mbar]; congruence.
    - rewrite Sy7, Sy6, Sy5; unfold st4; cbn [es_syncs upd_mbar]; congruence.
    - intros r Hr Hne; rewrite Roo7 by exact Hne; rewrite Ro6 by (unfold pp_env_role; lia); rewrite Ro5;
        unfold st4; cbn [es_roles upd_mbar]; rewrite Roo3 by exact Hne; rewrite Ro2o by exact Hne; apply Roo1; exact Hne.
    - intros r x Hr. destruct (Ro7 r) as [-> _]; rewrite Ro6 by (unfold pp_env_role; lia); rewrite Ro5;
        unfold st4; cbn [es_roles upd_mbar]; destruct (Ro3 r) as [-> _];
        destruct (Ro1 r) as [<- _]; apply Vc2; exact Hr.
    - destruct (Ro7 pp_prod) as (_ & -> & _); rewrite Ro6 by (unfold pp_prod, pp_env_role; lia); rewrite Ro5;
        unfold st4; cbn [es_roles upd_mbar]; destruct (Ro3 pp_prod) as (_ & -> & _); exact Q2.
    - destruct (Ro7 pp_prod) as (_ & _ & -> & _); rewrite Ro6 by (unfold pp_prod, pp_env_role; lia); rewrite Ro5;
        unfold st4; cbn [es_roles upd_mbar]; destruct (Ro3 pp_prod) as (_ & _ & -> & _); exact Ps2.
    - destruct (Ro7 pp_prod) as (_ & _ & _ & ->); rewrite Ro6 by (unfold pp_prod, pp_env_role; lia); rewrite Ro5;
        unfold st4; cbn [es_roles upd_mbar]; destruct (Ro3 pp_prod) as (_ & _ & _ & ->); exact Pr2.
    - rewrite Heep, Ro5; unfold st4; cbn [es_roles upd_mbar];
        rewrite Roo3 by (unfold pp_env_role, pp_prod; lia);
        rewrite Ro2o by (unfold pp_env_role, pp_prod; lia); rewrite Hst1_env; reflexivity.
    - destruct (Ro7 pp_env_role) as [-> _]; exact Heep_st6.
    - intros m Hm; rewrite Mb7, Mb6o by exact Hm; rewrite Mb5o by exact Hm;
        unfold st4; cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq m (pp_mfull s)) Hm); congruence.
    - rewrite Mb7; exact Emf6.
    - exact Iaf6.
    - exact Irf6.
    - exact Ifnf6.
    - intros r Hr; rewrite Ivc6, Mv5; destruct (Ivc r Hr) as [Hiv _].
      destruct (Ro7 r) as [-> _]; rewrite Ro6 by (unfold pp_env_role; lia); rewrite Ro5;
        unfold st4; cbn [es_roles upd_mbar]; destruct (Ro3 r) as [-> _].
      eapply Nat.le_trans; [exact Hiv | destruct (Ro1 r) as [<- _]; apply Vc2; exact Hr].
    - exact Phf6.
    - exact Arf6.
    - exact Ptf6.
    - exact Isf6.
    - exact Cmf6.
    - exact Slf6.
    - exact Mcv6.
    - unfold vc_set; rewrite Nat.eqb_refl; lia.
    - intros x Hx; rewrite Sl7; apply Sl6in; exact Hx.
    - intros x Hnx; rewrite Sl7, Sl6out by exact Hnx; rewrite Sl5out by exact Hnx;
        unfold st4; cbn [es_slots upd_mbar]; congruence.
    - exact Hbd7.
    - rewrite Hks6_eq; cbn [kn_all]; rewrite Hks4_eq; cbn [set_kn kn_all]; exact Kal2.
    - rewrite Hks6_eq; cbn [kn_fence]; rewrite Hks4_eq; cbn [set_kn kn_fence]; exact Kf2.
    - rewrite Hks6_eq; cbn [kn_px]; rewrite Hks4_eq; cbn [set_kn kn_px]; exact Kpx2.
    - rewrite Hks6_eq; cbn [kn_init]; rewrite Hks4_eq; cbn [set_kn kn_init]; exact Kin2.
    - rewrite Hks6_eq; cbn [kn_rf]; rewrite Hks4_eq; cbn [set_kn kn_rf]; exact Krf2.
    - intros r Hr; rewrite Hks6_eq; cbn [kn_lead]; rewrite Hks4_eq; cbn [set_kn kn_lead]; apply Kld2o; exact Hr.
    - intros f; rewrite Hks6_eq; cbn [kn_lead]; rewrite Hks4_eq; cbn [set_kn kn_lead]; apply Kld2ge.
    - rewrite Hks6_eq; cbn [kn_lead]; rewrite Hks4_eq; cbn [set_kn kn_lead]; exact Hpe2.
    - intros m Hm; rewrite Hks6_eq; cbn [kn_done]; unfold upd; rewrite (proj2 (Nat.eqb_neq m (pp_mfull s)) Hm);
        rewrite Hks4_eq; cbn [set_kn kn_done]; rewrite Kdn2; reflexivity.
    - rewrite Hks6_eq; cbn [kn_done]; unfold upd; rewrite Nat.eqb_refl, count_of_learn_same; lia.
    - rewrite Hks6_eq; cbn [kn_done]; unfold upd; rewrite Nat.eqb_refl.
      rewrite count_of_learn_other by (intro E; injection E; unfold pp_mempty, pp_mfull; lia).
      rewrite Hks4_eq; cbn [set_kn kn_now]; unfold upd; rewrite Nat.eqb_refl.
      eapply Nat.le_trans; [exact Hpe2 | apply count_of_join_ge_l].
    - rewrite Hks6_eq; cbn [kn_env find fst]; rewrite Nat.eqb_refl; reflexivity.
    - intros e0 m0 ph0 He0 Hfind; rewrite Hks6_eq; cbn [kn_env find fst].
      assert (Hne : env_ep <> e0).
      { rewrite Heep, Ro5; unfold st4; cbn [es_roles upd_mbar];
          rewrite Roo3 by (unfold pp_env_role, pp_prod; lia);
          rewrite Ro2o by (unfold pp_env_role, pp_prod; lia); rewrite Hst1_env; lia. }
      rewrite (proj2 (Nat.eqb_neq env_ep e0) Hne), Hks4_eq; cbn [set_kn kn_env]; rewrite Kev2; exact Hfind.
  Qed.

  (** *** 5d. Consumer scalar-disjoint, wgmma-issue, and stage-retire helpers *)

  Lemma pp_ksched_scx_list : forall c l st ks p tail,
    es_n_roles st = 3 -> es_role_threads st = pp_threads -> c < 2 ->
    forallb (is_scx_r AR c) l = true ->
    p c = l ++ tail ->
    (forall rg, In rg (rs_wgmma_pending_regs (es_roles st c)) -> In rg AR) ->
    (forall grp, In grp (rs_wgmma_queue (es_roles st c)) -> forall rg, In rg (wg_regs grp) -> In rg AR) ->
    exists tr st1 p1,
      pp_ksched st ks p tr st1 ks p1 /\
      p1 c = tail /\ (forall q, q <> c -> p1 q = p q) /\
      es_n_roles st1 = 3 /\ es_n_slots st1 = es_n_slots st /\
      es_role_threads st1 = pp_threads /\ es_slots st1 = es_slots st /\
      es_mbars st1 = es_mbars st /\ es_mbar_ids st1 = es_mbar_ids st /\
      es_bars st1 = es_bars st /\ es_syncs st1 = es_syncs st /\ es_unfenced st1 = es_unfenced st /\
      (forall q, q <> c -> es_roles st1 q = es_roles st q) /\
      (forall q, rs_vc (es_roles st1 q) = rs_vc (es_roles st q) /\
                 rs_wgmma_queue (es_roles st1 q) = rs_wgmma_queue (es_roles st q) /\
                 rs_wgmma_pending_smem (es_roles st1 q) = rs_wgmma_pending_smem (es_roles st q) /\
                 rs_wgmma_pending_regs (es_roles st1 q) = rs_wgmma_pending_regs (es_roles st q)) /\
      (forall rg, In rg (rs_wgmma_touched_regs (es_roles st1 c)) ->
        In rg (rs_wgmma_touched_regs (es_roles st c)) \/ ~ In rg AR).
  Proof.
    intros c l st ks p tail Hnr Hth Hc Hscx Hpc Hpr Hqr.
    assert (Hsc : forallb (is_sc_r c) l = true).
    { apply forallb_forall; intros a Ha; apply forallb_forall with (x := a) in Hscx; [|exact Ha].
      destruct a; cbn in Hscx |- *; try discriminate; apply andb_prop in Hscx; exact (proj1 Hscx). }
    assert (HnotAR : forall rg, In (ActScalarRegRead c rg) l \/ In (ActScalarRegWrite c rg) l -> ~ In rg AR).
    { intros rg [Hin|Hin] Har;
        (eapply forallb_forall in Hscx; [|exact Hin];
         cbn in Hscx; apply andb_prop in Hscx as [_ Hn];
         rewrite (proj2 (nat_in_list_true_iff _ _) Har) in Hn; discriminate). }
    assert (Hnif : forall rg, In (ActScalarRegRead c rg) l \/ In (ActScalarRegWrite c rg) l ->
      reg_in_flight (es_roles st c) rg = false).
    { intros rg Hin. pose proof (HnotAR rg Hin) as Hn.
      unfold reg_in_flight; apply orb_false_intro.
      - destruct (nat_in_list rg (rs_wgmma_pending_regs (es_roles st c))) eqn:E; [|reflexivity].
        apply nat_in_list_true_iff in E; exfalso; apply Hn, Hpr; exact E.
      - unfold reg_in_wgmma_queue; destruct (existsb (fun grp => nat_in_list rg (wg_regs grp)) (rs_wgmma_queue (es_roles st c))) eqn:E; [|reflexivity].
        apply existsb_exists in E as (grp & Hgrp & Hrg); apply nat_in_list_true_iff in Hrg.
        exfalso; apply Hn; eapply Hqr; eassumption. }
    destruct (pp_ksched_sc_list c l st ks p tail Hnr Hth ltac:(lia) Hsc Hpc Hnif)
      as (tr & st1 & p1 & Hk & Hp1c & Hp1o & N1 & Ns1 & Th1 & Sl1 & Mb1 & Mbi1 & Br1 & Sy1 & Uf1 & Roo & Ro & Ht).
    exists tr, st1, p1; repeat (match goal with |- _ /\ _ => split end); try assumption.
    intros rg Hrg; destruct (Ht rg Hrg) as [H1|H2]; [left; exact H1 | right; apply HnotAR; right; exact H2].
  Qed.

  Lemma pp_ksched_cons_iss : forall c s q env_ep l st ks p tail,
    c < 2 -> s < R ->
    es_n_roles st = 3 -> es_n_slots st = ppr_n_slots rp ->
    es_role_threads st = pp_threads -> es_unfenced st = [] ->
    forallb (pp_is_iss_r rp c s) l = true ->
    p c = l ++ tail ->
    (forall rg, In rg (rs_wgmma_touched_regs (es_roles st c)) -> ~ In rg AR) ->
    (forall rg, In rg (rs_wgmma_pending_regs (es_roles st c)) -> In rg AR) ->
    (forall grp, In grp (rs_wgmma_queue (es_roles st c)) -> forall rg, In rg (wg_regs grp) -> In rg AR) ->
    (forall x, In x (rs_wgmma_pending_smem (es_roles st c)) -> In x (ppr_stage_slots rp s)) ->
    (forall x, In x (ppr_stage_slots rp s) ->
      sl_writer (es_slots st x) = Some (pp_env_role, env_ep) /\
      sl_proxy (es_slots st x) = VisBoth /\
      owner_eq_wgmma pcrp st x (sl_owner (es_slots st x))) ->
    env_ep <= rs_vc (es_roles st c) pp_env_role ->
    find (fun e => fst e =? env_ep) (kn_env ks) = Some (env_ep, (pp_mfull s, q)) ->
    q <= count_of (kn_all ks c) (FPhase (pp_mfull s)) ->
    exists tr st1 p1,
      pp_ksched st ks p tr st1 ks p1 /\
      p1 c = tail /\ (forall r, r <> c -> p1 r = p r) /\
      es_n_roles st1 = 3 /\ es_n_slots st1 = ppr_n_slots rp /\
      es_role_threads st1 = pp_threads /\ es_unfenced st1 = [] /\
      es_mbars st1 = es_mbars st /\ es_mbar_ids st1 = es_mbar_ids st /\
      es_bars st1 = es_bars st /\ es_syncs st1 = es_syncs st /\
      (forall r, r <> c -> es_roles st1 r = es_roles st r) /\
      rs_vc (es_roles st1 c) = rs_vc (es_roles st c) /\
      rs_wgmma_queue (es_roles st1 c) = rs_wgmma_queue (es_roles st c) /\
      (forall x, In x (rs_wgmma_pending_smem (es_roles st1 c)) -> In x (ppr_stage_slots rp s)) /\
      (forall rg, In rg (rs_wgmma_pending_regs (es_roles st1 c)) -> In rg AR) /\
      (forall x, In x (ppr_stage_slots rp s) ->
        sl_writer (es_slots st1 x) = Some (pp_env_role, env_ep) /\
        sl_readers (es_slots st1 x) = sl_readers (es_slots st x) /\
        sl_proxy (es_slots st1 x) = VisBoth /\
        owner_eq_wgmma pcrp st1 x (sl_owner (es_slots st1 x))) /\
      (forall x, ~ In x (ppr_stage_slots rp s) -> es_slots st1 x = es_slots st x).
  Proof.
    intros c s q env_ep l. induction l as [|a l IH]; intros st ks p tail Hc Hs Hnr Hns Hth Huf Hiss Hpc Htr Hpr Hqr Hps Hsl Hvc Henv Hkn.
    - cbn [app] in Hpc; exists [], st, p; repeat (match goal with |- _ /\ _ => split end);
        try apply PPKSNil; try assumption; try reflexivity;
        intros x Hx; destruct (Hsl x Hx) as (W & Pr & Ow); auto.
    - cbn [forallb app] in Hiss, Hpc; apply andb_prop in Hiss as [Ha Hl].
      apply orb_prop in Ha as [Hscx|Hwg].
      + (* Scalar action disjoint from AR *)
        destruct (pp_ksched_scx_list c [a] st ks p (l ++ tail) Hnr Hth Hc
                    ltac:(cbn [forallb]; unfold AR; rewrite Hscx; reflexivity) Hpc Hpr Hqr)
          as (tr1 & st1 & p1 & Hk1 & Hp1c & Hp1o & N1 & Ns1 & Th1 & Sl1 & Mb1 & Mbi1 & Br1 & Sy1 & Uf1 & Roo1 & Ro1 & Htr1).
        destruct (IH st1 ks p1 tail Hc Hs N1 ltac:(congruence) Th1 ltac:(congruence) Hl Hp1c
                    ltac:(intros rg Hrg; destruct (Htr1 rg Hrg) as [H1|H2]; [apply Htr; exact H1 | exact H2])
                    ltac:(destruct (Ro1 c) as (_ & _ & _ & ->); exact Hpr)
                    ltac:(destruct (Ro1 c) as (_ & -> & _); exact Hqr)
                    ltac:(destruct (Ro1 c) as (_ & _ & -> & _); exact Hps)
                    ltac:(intros x Hx; destruct (Hsl x Hx) as (W & Pr & Ow); rewrite Sl1; repeat split; try assumption;
                          eapply owner_eq_wgmma_ext; [intros r _; unfold wgq_of; destruct (Ro1 r) as (_ & -> & -> & _); reflexivity | exact Ow])
                    ltac:(destruct (Ro1 c) as [-> _]; exact Hvc) Henv Hkn)
          as (tr2 & st2 & p2 & Hk2 & Hp2c & Hp2o & N2 & Ns2 & Th2 & Uf2 & Mb2 & Mbi2 & Br2 & Sy2 & Roo2 & Vc2 & Q2 & Ps2 & Pr2 & Sl2 & Sl2o).
        exists (tr1 ++ tr2), st2, p2; repeat (match goal with |- _ /\ _ => split end);
          try (eapply pp_ksched_trans; [exact Hk1 | exact Hk2]); try congruence; try assumption.
        * intros r Hr; rewrite Hp2o by exact Hr; apply Hp1o; exact Hr.
        * intros r Hr; rewrite Roo2 by exact Hr; apply Roo1; exact Hr.
        * destruct (Ro1 c) as [<- _]; exact Vc2.
        * destruct (Ro1 c) as (_ & <- & _); exact Q2.
        * intros x Hx; destruct (Sl2 x Hx) as (W & Rd & Pr & Ow); rewrite Sl1 in Rd; auto.
        * intros x Hnx; rewrite Sl2o by exact Hnx; rewrite Sl1; reflexivity.
      + (* ActWgmmaIssue c ss regs *)
        destruct a as [| | | | | | | | | |q0 ss regs| | | | | | | | | | | | | | | |]; try discriminate.
        cbn [pp_is_iss_r] in Hwg.
        apply andb_prop in Hwg as [Hwg Hregs_ar].
        apply andb_prop in Hwg as [Hwg Hss_in].
        apply andb_prop in Hwg as [Hwg Hss_nd].
        apply andb_prop in Hwg as [Hwg Hss_ne].
        apply Nat.eqb_eq in Hwg; subst q0.
        assert (Hss_sub : forall x, In x ss -> In x (ppr_stage_slots rp s)).
        { intros x Hx; apply forallb_forall with (x := x) in Hss_in; [apply nat_in_list_true_iff; exact Hss_in | exact Hx]. }
        assert (Hregs_sub : forall rg, In rg regs -> In rg AR).
        { intros rg Hrg; apply forallb_forall with (x := rg) in Hregs_ar; [apply nat_in_list_true_iff; exact Hregs_ar | exact Hrg]. }
        set (a := ActWgmmaIssue c ss regs).
        assert (Hwf_a : act_wf st a = true).
        { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, slot_ok, a.
          rewrite Hnr, Hth, pp_layout_ok, (pp_role_wg_ok st c Hnr Hth ltac:(lia)), (proj2 (Nat.ltb_lt c 3) ltac:(lia)); cbn [andb].
          apply forallb_forall; intros x Hx; apply Nat.ltb_lt; rewrite Hns; apply (pp_stage_slots_in s x Hs (Hss_sub x Hx)). }
        assert (Hrd_a : bridge_ready st p a (set_prog p c (l ++ tail)))
          by (eapply ReadyRole; [exact Hpc | reflexivity]).
        set (rs_c := es_roles st c).
        set (rs_new := mk_role_state (rs_vc rs_c) (rs_cp_queue rs_c) (rs_cp_pending rs_c)
                         (rs_wgmma_queue rs_c) (ss ++ rs_wgmma_pending_smem rs_c)
                         (regs ++ rs_wgmma_pending_regs rs_c) (rs_wgmma_touched_regs rs_c)
                         (rs_bulk_queue rs_c) (rs_bulk_pending rs_c)).
        set (st1 := fold_left (fun acc s0 =>
                       let sl := es_slots acc s0 in
                       upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl))))
                      ss (upd_role st c rs_new)).
        assert (Hs1 : epoch_step st a = Some st1).
        { rewrite epoch_step_unfold_wf by exact Hwf_a; unfold a; cbn [epoch_step_core].
          assert (Hrok : forallb (fun reg => negb (nat_in_list reg (rs_wgmma_touched_regs (es_roles st c)))) regs = true).
          { apply forallb_forall; intros rg Hrg; destruct (nat_in_list rg (rs_wgmma_touched_regs (es_roles st c))) eqn:E; [|reflexivity].
            apply nat_in_list_true_iff in E; exfalso; exact (Htr rg E (Hregs_sub rg Hrg)). }
          assert (Hsok : forallb (fun s0 =>
            proxy_async_ok (sl_proxy (es_slots st s0)) && slot_owner_allows_wgmma (sl_owner (es_slots st s0)) && slot_has_visible_writer (rs_vc (es_roles st c)) (es_slots st s0)) ss = true).
          { apply forallb_forall; intros x Hx; destruct (Hsl x (Hss_sub x Hx)) as (W & Pr & Ow).
            rewrite Pr; cbn [proxy_async_ok andb].
            assert (Ho : slot_owner_allows_wgmma (sl_owner (es_slots st x)) = true)
              by (unfold owner_eq_wgmma in Ow; destruct (sl_owner (es_slots st x)); try contradiction; reflexivity).
            rewrite Ho; cbn [andb]; unfold slot_has_visible_writer; rewrite W; unfold vc_happens_after; apply Nat.leb_le; exact Hvc. }
          cbv zeta; rewrite Hrok, Hsok; reflexivity. }
        assert (Hnm_a : needs_met st ks a = true).
        { unfold a; cbn [needs_met]; apply forallb_forall; intros x Hx.
          destruct (Hsl x (Hss_sub x Hx)) as (W & _ & _).
          apply andb_true_intro; split.
          - unfold knows_writer; rewrite W; unfold role_env; rewrite Hnr; change pp_env_role with 3; rewrite Nat.eqb_refl, Henv;
              unfold knows; apply Nat.leb_le; exact Hkn.
          - unfold knows_fence; rewrite W; unfold role_env; rewrite Hnr; change pp_env_role with 3; rewrite Nat.eqb_refl;
              destruct (kn_px ks x) as [[? ?]|]; reflexivity. }
        assert (Hmeta1 : es_mbars st1 = es_mbars st /\ es_mbar_ids st1 = es_mbar_ids st /\
          es_n_roles st1 = 3 /\ es_n_slots st1 = ppr_n_slots rp /\
          es_role_threads st1 = pp_threads /\ es_roles st1 = es_roles (upd_role st c rs_new) /\
          es_bars st1 = es_bars st /\ es_unfenced st1 = []).
        { unfold st1; destruct (fold_left_mbars slot_id
            (fun acc s0 => let sl := es_slots acc s0 in
              upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl))))
            ss (upd_role st c rs_new)) as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8).
          - intros acc x; repeat split; reflexivity.
          - cbn [es_mbars es_mbar_ids es_n_roles es_n_slots es_role_threads es_bars es_unfenced upd_role] in M1, M2, M3, M4, M5, M7, M8;
              rewrite Hnr in M3; rewrite Hns in M4; rewrite Hth in M5; rewrite Huf in M8; repeat split; assumption. }
        destruct Hmeta1 as (Mb1 & Mbi1 & N1 & Ns1 & Th1 & Ro1_eq & Br1 & Uf1).
        assert (Sy1 : es_syncs st1 = es_syncs st).
        { unfold st1; assert (Hsyg : forall l0 acc,
            es_syncs (fold_left (fun a0 s0 => let sl := es_slots a0 s0 in
              upd_slot a0 s0 (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl)))) l0 acc) = es_syncs acc)
            by (intros l0; induction l0 as [|y l0 IHl]; intros acc; [reflexivity | cbn [fold_left]; rewrite IHl; reflexivity]);
            rewrite Hsyg; reflexivity. }
        set (rs_tmp := mk_role_state (rs_vc rs_c) (rs_cp_queue rs_c) (rs_cp_pending rs_c)
                         (rs_wgmma_queue rs_c) (ss ++ rs_wgmma_pending_smem rs_c)
                         (rs_wgmma_pending_regs rs_c) (rs_wgmma_touched_regs rs_c)
                         (rs_bulk_queue rs_c) (rs_bulk_pending rs_c)).
        set (st1_tmp := fold_left (fun acc s0 =>
                          let sl := es_slots acc s0 in
                          upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl))))
                         ss (upd_role st c rs_tmp)).
        pose proof (fold_wgmma_add pcrp ss c st ltac:(cbn; exact Hc)
                      ltac:(intros x Hx; exact (proj2 (proj2 (Hsl x (Hss_sub x Hx)))))
                      ltac:(intros x _ H; exact H) rs_tmp st1_tmp eq_refl eq_refl) as [Hown1_tmp Hmeta_sl1_tmp].
        assert (Hsl1_tmp_eq : es_slots st1 = es_slots st1_tmp).
        { unfold st1, st1_tmp.
          assert (Hf : forall l0 a b, es_slots a = es_slots b ->
            es_slots (fold_left (fun acc s0 => let sl := es_slots acc s0 in
              upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl)))) l0 a) =
            es_slots (fold_left (fun acc s0 => let sl := es_slots acc s0 in
              upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl)))) l0 b))
            by (intros l0; induction l0 as [|y l0 IHl]; intros a0 b0 E; [exact E | cbn [fold_left]; apply IHl; cbn; rewrite E; reflexivity]).
          apply Hf; reflexivity. }
        assert (Hroles_tmp : es_roles st1_tmp = es_roles (upd_role st c rs_tmp)).
        { unfold st1_tmp; destruct (fold_left_mbars slot_id
            (fun acc s0 => let sl := es_slots acc s0 in
              upd_slot acc s0 (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl))))
            ss (upd_role st c rs_tmp)) as (_ & _ & _ & _ & _ & M6 & _); [intros acc x; repeat split; reflexivity | exact M6]. }
        assert (Hown1 : forall x, owner_eq_wgmma pcrp st x (sl_owner (es_slots st x)) ->
                                  owner_eq_wgmma pcrp st1 x (sl_owner (es_slots st1 x))).
        { intros x Hx; rewrite Hsl1_tmp_eq; eapply owner_eq_wgmma_ext; [|apply Hown1_tmp; exact Hx].
          intros q0 _; rewrite Ro1_eq, Hroles_tmp; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c); reflexivity. }
        assert (Hmeta_sl1 : forall x, sl_writer (es_slots st1 x) = sl_writer (es_slots st x) /\
                                      sl_readers (es_slots st1 x) = sl_readers (es_slots st x) /\
                                      sl_proxy (es_slots st1 x) = sl_proxy (es_slots st x))
          by (intros x; rewrite Hsl1_tmp_eq; apply Hmeta_sl1_tmp).
        assert (Hsl1_out : forall x, ~ In x (ppr_stage_slots rp s) -> es_slots st1 x = es_slots st x).
        { intros x Hnx; unfold st1; transitivity (es_slots (upd_role st c rs_new) x); [|reflexivity].
          apply fold_left_slots_other with (P := fun z => ~ In z (ppr_stage_slots rp s)); [|exact Hnx].
          intros acc y Hy Hnz; assert (Hne : x <> y) by (intro E; subst y; apply Hnz, Hss_sub; exact Hy);
            cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq x y) Hne); reflexivity. }
        assert (Hro1_c : es_roles st1 c = rs_new) by (rewrite Ro1_eq; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity).
        assert (Hro1_o : forall r, r <> c -> es_roles st1 r = es_roles st r)
          by (intros r Hr; rewrite Ro1_eq; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq r c) Hr); reflexivity).
        destruct (IH st1 ks (set_prog p c (l ++ tail)) tail Hc Hs N1 Ns1 Th1 Uf1 Hl
                    ltac:(unfold set_prog; rewrite Nat.eqb_refl; reflexivity)
                    ltac:(rewrite Hro1_c; exact Htr)
                    ltac:(rewrite Hro1_c; cbn [rs_wgmma_pending_regs rs_new]; intros rg Hin;
                          apply in_app_or in Hin as [H1|H2]; [apply Hregs_sub; exact H1 | apply Hpr; exact H2])
                    ltac:(rewrite Hro1_c; exact Hqr)
                    ltac:(rewrite Hro1_c; cbn [rs_wgmma_pending_smem rs_new]; intros x Hin;
                          apply in_app_or in Hin as [H1|H2]; [apply Hss_sub; exact H1 | apply Hps; exact H2])
                    ltac:(intros x Hx; destruct (Hsl x Hx) as (W & Pr & Ow); destruct (Hmeta_sl1 x) as (W1 & Rd1 & Pr1);
                          repeat split; [congruence | congruence | apply Hown1; exact Ow])
                    ltac:(rewrite Hro1_c; exact Hvc) Henv Hkn)
          as (tr2 & st2 & p2 & Hk2 & Hp2c & Hp2o & N2 & Ns2 & Th2 & Uf2 & Mb2 & Mbi2 & Br2 & Sy2 & Roo2 & Vc2 & Q2 & Ps2 & Pr2 & Sl2 & Sl2o).
        exists ((a, act_phase st a) :: tr2), st2, p2.
        repeat (match goal with |- _ /\ _ => split end);
          try (econstructor; [exact Hrd_a | exact Hs1 | exact Hnm_a | exact Hk2]); try congruence; try assumption.
        * intros r Hr; rewrite Hp2o by exact Hr; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r c) Hr); reflexivity.
        * intros r Hr; rewrite Roo2 by exact Hr; apply Hro1_o; exact Hr.
        * rewrite Vc2, Hro1_c; reflexivity.
        * rewrite Q2, Hro1_c; reflexivity.
        * intros x Hx; destruct (Sl2 x Hx) as (W & Rd & Pr & Ow); destruct (Hmeta_sl1 x) as (_ & Rd1 & _);
            repeat split; try assumption; congruence.
        * intros x Hnx; rewrite Sl2o by exact Hnx; apply Hsl1_out; exact Hnx.
  Qed.

  (** Helper: consumer retires head wgmma group on [s_prev] ([ActWgmmaWait c keep])
      and arrives on [pp_mempty R s_prev] ([ActMbarArrive c (pp_mempty R s_prev) 1 false]). *)
  Lemma pp_ksched_cons_retire_stage : forall c s_prev q_prev keep grp kept_q env_ep st ks p tail,
    c < 2 -> s_prev < R -> 1 <= q_prev ->
    (keep = 0 /\ kept_q = [] \/ keep = 1 /\ exists grp_cur, kept_q = [grp_cur] /\
      (forall x, In x (wg_smem_slots grp_cur) -> ~ In x (ppr_stage_slots rp s_prev))) ->
    es_n_roles st = 3 -> es_n_slots st = ppr_n_slots rp ->
    es_role_threads st = pp_threads -> es_unfenced st = [] ->
    p c = ActWgmmaWait c keep :: ActMbarArrive c (pp_mempty R s_prev) 1 false :: tail ->
    rs_wgmma_queue (es_roles st c) = grp :: kept_q ->
    rs_wgmma_pending_smem (es_roles st c) = [] ->
    rs_wgmma_pending_regs (es_roles st c) = [] ->
    (forall r, r < 3 -> r <> c ->
      rs_wgmma_queue (es_roles st r) = [] /\ rs_wgmma_pending_smem (es_roles st r) = [] /\ rs_wgmma_pending_regs (es_roles st r) = []) ->
    (forall x, In x (wg_smem_slots grp) -> In x (ppr_stage_slots rp s_prev)) ->
    (forall x, In x (ppr_stage_slots rp s_prev) ->
      sl_writer (es_slots st x) = Some (pp_env_role, env_ep) /\
      sl_readers (es_slots st x) = [] /\
      sl_proxy (es_slots st x) = VisBoth /\
      owner_eq_wgmma pcrp st x (sl_owner (es_slots st x)) /\
      kn_rf ks x = []) ->
    env_ep <= rs_vc (es_roles st c) pp_env_role ->
    env_ep <= rs_vc (es_roles st pp_env_role) pp_env_role ->
    find (fun e => fst e =? env_ep) (kn_env ks) = Some (env_ep, (pp_mfull s_prev, q_prev)) ->
    (forall m, m = pp_mfull s_prev -> exists mbf,
      es_mbars st m = Some mbf /\
      mb_init_arrivals mbf = 1 /\ mb_init_role mbf = pp_prod /\ mb_fenced_init mbf = true /\
      (forall r, r < 3 -> mb_init_vc mbf pp_prod <= rs_vc (es_roles st r) pp_prod) /\
      mb_phase mbf = q_prev /\ mb_arrived mbf = 0 /\ mb_pending_tx mbf = 0 /\
      mb_issued_tmas mbf = 0 /\ mb_completed_tmas mbf = 0 /\ mb_phase_slots mbf = []) ->
    (exists mbe,
      es_mbars st (pp_mempty R s_prev) = Some mbe /\
      mb_init_arrivals mbe = 128 /\ mb_init_role mbe = pp_prod /\ mb_fenced_init mbe = true /\
      (forall r, r < 3 -> mb_init_vc mbe pp_prod <= rs_vc (es_roles st r) pp_prod) /\
      mb_phase mbe = q_prev - 1 /\ mb_arrived mbe = 0 /\ mb_pending_tx mbe = 0 /\
      mb_issued_tmas mbe = 0 /\ mb_completed_tmas mbe = 0 /\ mb_phase_slots mbe = []) ->
    pp_mbar_known ks (kn_all ks c) ->
    (forall f, count_of (kn_all ks c) f <= count_of (kn_lead ks c) f) ->
    q_prev <= count_of (kn_all ks c) (FPhase (pp_mfull s_prev)) ->
    q_prev - 1 <= count_of (kn_all ks c) (FPhase (pp_mempty R s_prev)) ->
    q_prev - 1 <= count_of (kn_lead ks pp_prod) (FPhase (pp_mempty R s_prev)) ->
    ks_bounded st ks ->
    exists tr st2 ks2 p2,
      pp_ksched st ks p tr st2 ks2 p2 /\
      p2 c = tail /\ (forall r, r <> c -> p2 r = p r) /\
      es_n_roles st2 = 3 /\ es_n_slots st2 = ppr_n_slots rp /\
      es_role_threads st2 = pp_threads /\ es_unfenced st2 = [] /\
      es_bars st2 = es_bars st /\ es_syncs st2 = es_syncs st /\
      (forall r, r < 3 -> r <> c -> es_roles st2 r = es_roles st r) /\
      rs_vc (es_roles st pp_env_role) pp_env_role <= rs_vc (es_roles st2 pp_env_role) pp_env_role /\
      (forall r x, r < 3 -> rs_vc (es_roles st r) x <= rs_vc (es_roles st2 r) x) /\
      rs_wgmma_queue (es_roles st2 c) = kept_q /\
      rs_wgmma_pending_smem (es_roles st2 c) = [] /\
      rs_wgmma_pending_regs (es_roles st2 c) = [] /\
      (forall m, m <> pp_mempty R s_prev -> es_mbars st2 m = es_mbars st m) /\
      (forall x, ~ In x (ppr_stage_slots rp s_prev) -> es_slots st2 x = es_slots st x) /\
      ks_bounded st2 ks2 /\
      kn_all ks2 = kn_all ks /\ kn_lead ks2 = kn_lead ks /\ kn_fence ks2 = kn_fence ks /\
      kn_px ks2 = kn_px ks /\ kn_init ks2 = kn_init ks /\ kn_rf ks2 = kn_rf ks /\
      (forall m, m <> pp_mempty R s_prev -> kn_done ks2 m = kn_done ks m) /\
      (forall e0 m0 ph0,
        e0 <= rs_vc (es_roles st pp_env_role) pp_env_role ->
        find (fun e => fst e =? e0) (kn_env ks) = Some (e0, (m0, ph0)) ->
        find (fun e => fst e =? e0) (kn_env ks2) = Some (e0, (m0, ph0))) /\
      (forall g', rev_of R g' s_prev = q_prev -> pp_lock_stage_inv st2 ks2 g' s_prev).
  Proof.
    intros c s_prev q_prev keep grp kept_q env_ep st ks p tail
      Hc Hsp Hqp Hkeep Hnr Hns Hth Huf Hpc Hqc Hpsc Hprc Hq_oth Hgrp_sub Hsl_sp
      Hvc_env Heep_le Henv Hmbf_ex Hmbe_ex Hmk_c Hal_ld Hkn_f Hkn_e Hpl_e Hbd.
    destruct (Hmbf_ex (pp_mfull s_prev) eq_refl) as (mbf & Emf & Iaf & Irf & Ifnf & Ivcf & Phf & Arf & Ptf & Isf & Cmf & Slf).
    destruct Hmbe_ex as (mbe & Eme & Iae & Ire & Ifne & Ivce & Phe & Are & Pte & Ise & Cme & Sle).
    (* Step 1: ActWgmmaWait c keep *)
    set (aw := ActWgmmaWait c keep).
    assert (Hwf_w : act_wf st aw = true).
    { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, aw.
      rewrite Hnr, Hth, pp_layout_ok, (pp_role_wg_ok st c Hnr Hth ltac:(lia)), (proj2 (Nat.ltb_lt c 3) ltac:(lia)); reflexivity. }
    set (p1 := set_prog p c (ActMbarArrive c (pp_mempty R s_prev) 1 false :: tail)).
    assert (Hrd_w : bridge_ready st p aw p1) by (eapply ReadyRole; [exact Hpc | reflexivity]).
    set (rs_c := es_roles st c).
    set (vc1 := vc_inc c (rs_vc rs_c)).
    set (rs1 := mk_role_state vc1 (rs_cp_queue rs_c) (rs_cp_pending rs_c) kept_q [] [] (rs_wgmma_touched_regs rs_c) (rs_bulk_queue rs_c) (rs_bulk_pending rs_c)).
    set (st1_base := upd_role st c rs1).
    set (st1 := fold_left (fun acc s0 =>
                   let sl := es_slots acc s0 in
                   upd_slot acc s0 (mk_slot_record (sl_writer sl) (epoch_pair_add c (vc1 c) (sl_readers sl)) (sl_proxy sl) (release_wgmma_owner c (sl_owner sl))))
                  (wg_smem_slots grp) st1_base).
    assert (Hret_eq : length (grp :: kept_q) - keep = 1 /\
                      concat (map wg_smem_slots (firstn (length (grp :: kept_q) - keep) (grp :: kept_q))) = wg_smem_slots grp /\
                      skipn (length (grp :: kept_q) - keep) (grp :: kept_q) = kept_q).
    { destruct Hkeep as [[-> ->] | [-> (grp_cur & -> & _)]]; cbn [length Nat.sub firstn map concat skipn]; rewrite app_nil_r; auto. }
    destruct Hret_eq as (Hrn & Hrcat & Hrskip).
    assert (Hs1 : epoch_step st aw = Some st1).
    { rewrite epoch_step_unfold_wf by exact Hwf_w; unfold aw; cbn [epoch_step_core].
      cbv zeta; rewrite Hqc, Hrcat, Hrskip, Hpsc, Hprc; reflexivity. }
    assert (Hmeta1 : es_mbars st1 = es_mbars st /\ es_mbar_ids st1 = es_mbar_ids st /\
      es_n_roles st1 = 3 /\ es_n_slots st1 = ppr_n_slots rp /\
      es_role_threads st1 = pp_threads /\ es_roles st1 = es_roles st1_base /\
      es_bars st1 = es_bars st /\ es_unfenced st1 = []).
    { unfold st1; destruct (fold_left_mbars slot_id
        (fun acc s0 => let sl := es_slots acc s0 in
          upd_slot acc s0 (mk_slot_record (sl_writer sl) (epoch_pair_add c (vc1 c) (sl_readers sl)) (sl_proxy sl) (release_wgmma_owner c (sl_owner sl))))
        (wg_smem_slots grp) st1_base) as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8).
      - intros acc x; repeat split; reflexivity.
      - unfold st1_base in M1, M2, M3, M4, M5, M7, M8; cbn [es_mbars es_mbar_ids es_n_roles es_n_slots es_role_threads es_bars es_unfenced upd_role] in M1, M2, M3, M4, M5, M7, M8;
          rewrite Hnr in M3; rewrite Hns in M4; rewrite Hth in M5; rewrite Huf in M8; repeat split; assumption. }
    destruct Hmeta1 as (Mb1 & Mbi1 & N1 & Ns1 & Th1 & Ro1_eq & Br1 & Uf1).
    assert (Sy1 : es_syncs st1 = es_syncs st).
    { unfold st1; assert (Hsyg : forall l0 acc,
        es_syncs (fold_left (fun a0 s0 => let sl := es_slots a0 s0 in
          upd_slot a0 s0 (mk_slot_record (sl_writer sl) (epoch_pair_add c (vc1 c) (sl_readers sl)) (sl_proxy sl) (release_wgmma_owner c (sl_owner sl)))) l0 acc) = es_syncs acc)
        by (intros l0; induction l0 as [|y l0 IHl]; intros acc; [reflexivity | cbn [fold_left]; rewrite IHl; reflexivity]);
        rewrite Hsyg; reflexivity. }
    pose proof (fold_wgmma_dec pcrp (wg_smem_slots grp) c vc1 st st1_base ltac:(cbn; exact Hc)) as Hdec.
    assert (Hdec_res : (forall s0, owner_eq_wgmma pcrp st s0 (sl_owner (es_slots st s0)) -> owner_eq_wgmma pcrp st1 s0 (sl_owner (es_slots st1 s0))) /\
                       (forall s0, sl_writer (es_slots st1 s0) = sl_writer (es_slots st s0) /\
                                   sl_proxy (es_slots st1 s0) = sl_proxy (es_slots st s0) /\
                                   (forall rr re, In (rr, re) (sl_readers (es_slots st1 s0)) ->
                                     (In s0 (wg_smem_slots grp) /\ rr = c /\ re = vc1 c) \/ In (rr, re) (sl_readers (es_slots st s0))))).
    { apply Hdec.
      - intros x _; unfold wgq_of; rewrite Hqc, Hpsc; cbn [app map concat]; rewrite !occ_app; lia.
      - intros q0 Hq0; unfold st1_base; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq q0 c) Hq0); reflexivity.
      - intros x; unfold st1_base; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; unfold wgq_of; rewrite Hqc, Hpsc;
          cbn [rs_wgmma_queue rs_wgmma_pending_smem rs1 app map concat]; rewrite !occ_app; lia.
      - reflexivity. }
    destruct Hdec_res as [Hown1 Hsl1_meta].
    assert (Hsl1_out : forall x, ~ In x (ppr_stage_slots rp s_prev) -> es_slots st1 x = es_slots st x).
    { intros x Hnx; unfold st1; transitivity (es_slots st1_base x); [|reflexivity].
      apply fold_left_slots_other with (P := fun z => ~ In z (ppr_stage_slots rp s_prev)); [|exact Hnx].
      intros acc y Hy Hnz; assert (Hne : x <> y) by (intro E; subst y; apply Hnz, Hgrp_sub; exact Hy);
        cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq x y) Hne); reflexivity. }
    assert (Hsp_none1 : forall x, In x (ppr_stage_slots rp s_prev) -> sl_owner (es_slots st1 x) = OwnerNone).
    { intros x Hx; destruct (Hsl_sp x Hx) as (_ & _ & _ & Ow0 & _).
      pose proof (Hown1 x Ow0) as Ow1.
      unfold owner_eq_wgmma in Ow1; destruct (sl_owner (es_slots st1 x)) as [| | |rds| |] eqn:Eo; try contradiction; [reflexivity|].
      exfalso; destruct Ow1 as [(r0 & Hr0 & Hocc) _].
      unfold pcrp in Hr0; cbn [pcr_n_cons pp_as_pc_rp] in Hr0.
      destruct (Nat.eq_dec r0 c) as [->|Hrne].
      - rewrite Ro1_eq in Hocc; unfold st1_base, rs1 in Hocc; cbn [es_roles upd_role] in Hocc; rewrite Nat.eqb_refl in Hocc;
          unfold wgq_of in Hocc; cbn [rs_wgmma_queue rs_wgmma_pending_smem] in Hocc.
        destruct Hkeep as [[_ ->] | [_ (grp_cur & -> & Hnot_in)]]; cbn [map concat app] in Hocc.
        + unfold occ in Hocc; cbn in Hocc; lia.
        + rewrite !app_nil_r in Hocc; pose proof (occ_zero_notin (wg_smem_slots grp_cur) x (fun Hin => Hnot_in x Hin Hx)) as Hocc0;
            unfold occ in Hocc, Hocc0; lia.
      - rewrite Ro1_eq in Hocc; unfold st1_base in Hocc; cbn [es_roles upd_role] in Hocc; rewrite (proj2 (Nat.eqb_neq r0 c) Hrne) in Hocc.
        destruct (Hq_oth r0 ltac:(lia) Hrne) as (Q0 & Ps0 & _); unfold wgq_of in Hocc; rewrite Q0, Ps0 in Hocc;
          unfold occ in Hocc; cbn in Hocc; lia. }
    assert (Hbd1 : ks_bounded st1 ks).
    { apply pp_ks_bounded_vc_mono with (st := st); [| |exact Hbd].
      - intros r; unfold own_epoch; rewrite Ro1_eq; unfold st1_base; cbn [es_roles upd_role];
          destruct (Nat.eqb_spec r c) as [->|]; [cbn; apply vc_inc_ge | lia].
      - intros m; unfold phase_of; rewrite Mb1; lia. }
    (* Step 2: ActMbarArrive c (pp_mempty R s_prev) 1 false *)
    set (aa := ActMbarArrive c (pp_mempty R s_prev) 1 false).
    assert (Hwf_a : act_wf st1 aa = true)
      by (unfold aa; apply pp_act_wf_mbar_op; [exact N1 | exact Th1 | lia]).
    set (p2 := set_prog p1 c tail).
    assert (Hrd_a : bridge_ready st1 p1 aa p2)
      by (eapply ReadyRole; [unfold p1, set_prog; rewrite Nat.eqb_refl; reflexivity | reflexivity]).
    assert (Hnm_a : needs_met st1 ks aa = true).
    { unfold aa; cbn [needs_met]; unfold phase_of; rewrite Mb1, Eme, Phe.
      destruct Hmk_c as [Hmks _]; rewrite (proj2 (Hmks s_prev Hsp)).
      destruct Hbd1 as (B1 & _ & _); pose proof (kbound_count_le _ _ (FPhase (pp_mempty R s_prev)) (proj1 (B1 c))) as Hle;
        cbn [cur_bound] in Hle; unfold phase_of in Hle; rewrite Mb1, Eme, Phe in Hle.
      apply Nat.eqb_eq; lia. }
    set (mbe_arr := mk_mbar_record 128 pp_prod (mb_init_vc mbe) true (q_prev - 1) 128 0 0 0
                      (vc_join (mb_phase_vc mbe) vc1) [] (mb_completed_vcs mbe)).
    set (env_ep2 := S (rs_vc (es_roles st1 pp_env_role) pp_env_role)).
    set (cvc2 := vc_set pp_env_role env_ep2 (vc_join (mb_phase_vc mbe) (rs_vc (es_roles st1 c)))).
    set (mbe2 := mk_mbar_record 128 pp_prod (mb_init_vc mbe) true q_prev 0 0 0 0 vc_empty []
                   (fun p' => if p' =? q_prev - 1 then Some cvc2 else mb_completed_vcs mbe p')).
    set (st2 := upd_mbar (upd_role st1 pp_env_role (set_role_vc (es_roles st1 pp_env_role) (vc_set pp_env_role env_ep2 (rs_vc (es_roles st1 pp_env_role))))) (pp_mempty R s_prev) mbe2).
    assert (Hs2 : epoch_step st1 aa = Some st2).
    { rewrite epoch_step_unfold_wf by exact Hwf_a; unfold aa; cbn [epoch_step_core].
      rewrite Mb1, Eme, Th1; unfold pp_threads; cbn [Nat.mul].
      assert (Hvis : mbar_visible_to (rs_vc (es_roles st1 c)) c mbe = true).
      { unfold mbar_visible_to; rewrite Ifne, Ire.
        destruct (Nat.eqb_spec c pp_prod); [unfold pp_prod in *; lia|].
        cbn [andb]; unfold vc_happens_after; apply Nat.leb_le; rewrite Ro1_eq; unfold st1_base; cbn [es_roles upd_role]; rewrite Nat.eqb_refl;
          cbn [rs_vc rs1]; eapply Nat.le_trans; [exact (Ivce c ltac:(lia)) | apply vc_inc_ge]. }
      rewrite Hvis, Are, Iae; cbn [andb Nat.add Nat.leb].
      unfold mbar_maybe_complete; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas mb_phase mb_init_role mb_init_vc mb_fenced_init mb_phase_vc mb_phase_slots mb_completed_vcs].
      rewrite Pte, Ise, Cme, Sle, Phe, Ire, Ifne; cbn [Nat.eqb andb fold_left].
      unfold st2, mbe2, cvc2, env_ep2, role_env; rewrite N1.
      replace (S (q_prev - 1)) with q_prev by lia; replace (128 * 1) with 128 by lia; change pp_env_role with 3;
      cbn [Nat.eqb Nat.leb andb negb]; reflexivity. }
    set (ks2 := teach st1 st2 ks aa).
    set (kn_now1 := upd (kn_now ks) (pp_mempty R s_prev) (know_join (role_gives st1 ks c) (kn_now ks (pp_mempty R s_prev)))).
    assert (Hks2_eq : ks2 = mk_kstate (kn_all ks) (kn_lead ks) (kn_fence ks)
                              (upd kn_now1 (pp_mempty R s_prev) [])
                              (upd (kn_done ks) (pp_mempty R s_prev)
                                (learn (FPhase (pp_mempty R s_prev)) q_prev (know_join (role_gives st1 ks c) (kn_now ks (pp_mempty R s_prev)))))
                              ((env_ep2, (pp_mempty R s_prev, q_prev)) :: kn_env ks) (kn_px ks) (kn_init ks) (kn_rf ks)).
    { unfold ks2, aa; cbn [teach set_kn]; unfold close_phase, phase_of.
      rewrite Mb1, Eme, Phe; unfold st2; cbn [es_mbars upd_mbar upd_role]; rewrite Nat.eqb_refl; cbn [mb_phase mbe2].
      rewrite (proj2 (Nat.eqb_neq (q_prev - 1) q_prev) ltac:(lia)).
      unfold own_epoch, role_env; cbn [es_n_roles es_roles upd_mbar upd_role]; rewrite N1; change 3 with pp_env_role;
        rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; unfold vc_set; rewrite Nat.eqb_refl;
        cbn [set_kn kn_now kn_done kn_all kn_lead kn_fence kn_env kn_px kn_init kn_rf]; f_equal; try reflexivity.
      f_equal; f_equal; rewrite upd_same; reflexivity. }
    assert (Henv_st1 : rs_vc (es_roles st1 pp_env_role) pp_env_role = rs_vc (es_roles st pp_env_role) pp_env_role)
      by (rewrite Ro1_eq; unfold st1_base; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_env_role c) ltac:(unfold pp_env_role; lia)); reflexivity).
    assert (Hbd2 : ks_bounded st2 ks2).
    { assert (Hoe : forall r, own_epoch st1 r <= own_epoch st2 r).
      { intros r; unfold own_epoch, st2; cbn [es_roles upd_mbar upd_role];
          destruct (Nat.eqb_spec r pp_env_role) as [->|]; [cbn; unfold vc_set, env_ep2; cbn [Nat.eqb]; lia | lia]. }
      assert (Hfnm : forall r, kn_fence ks r <= kn_fence ks2 r) by (intros r; rewrite Hks2_eq; cbn; lia).
      assert (Hphm : forall m, phase_of st1 m <= phase_of st2 m).
      { intros m; unfold phase_of, st2; cbn [es_mbars upd_mbar upd_role];
          destruct (Nat.eqb_spec m (pp_mempty R s_prev)) as [->|]; [rewrite Mb1, Eme, Phe; cbn; lia | lia]. }
      destruct Hbd1 as (B1 & B2 & B3); split; [|split].
      - intros r; split; eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm;
          rewrite Hks2_eq; cbn [kn_all kn_lead]; [exact (proj1 (B1 r)) | exact (proj2 (B1 r))].
      - intros m; split.
        + rewrite Hks2_eq at 2; cbn [kn_now]; unfold upd; destruct (Nat.eqb_spec m (pp_mempty R s_prev)) as [->|Hne];
            [apply kbound_nil | unfold kn_now1, upd; rewrite (proj2 (Nat.eqb_neq m (pp_mempty R s_prev)) Hne); eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (proj1 (B2 m))].
        + rewrite Hks2_eq at 2; cbn [kn_done]; unfold upd; destruct (Nat.eqb_spec m (pp_mempty R s_prev)) as [->|].
          * apply kbound_learn; [|cbn [cur_bound]; unfold phase_of, st2; cbn [es_mbars upd_mbar upd_role]; rewrite Nat.eqb_refl; cbn; lia].
            apply kbound_join.
            -- unfold role_gives; apply kbound_learn; [|cbn [cur_bound]; apply Hoe].
               apply kbound_learn; [eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (proj2 (B1 c)) | cbn [cur_bound]; apply Hfnm].
            -- eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (proj1 (B2 (pp_mempty R s_prev))).
          * eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (proj2 (B2 m)).
      - intros x; rewrite Hks2_eq at 2; cbn [kn_rf];
          eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (B3 x). }
    exists [(aw, act_phase st aw); (aa, act_phase st1 aa)], st2, ks2, p2.
    repeat (match goal with |- _ /\ _ => split end).
    - econstructor; [exact Hrd_w | exact Hs1 | reflexivity | cbn [teach]].
      eapply pp_ksched_one; [exact Hrd_a | exact Hs2 | exact Hnm_a].
    - unfold p2, set_prog; rewrite Nat.eqb_refl; reflexivity.
    - intros r Hr; unfold p2, p1, set_prog; rewrite !(proj2 (Nat.eqb_neq r c) Hr); reflexivity.
    - unfold st2; cbn [es_n_roles upd_mbar upd_role]; exact N1.
    - unfold st2; cbn [es_n_slots upd_mbar upd_role]; exact Ns1.
    - unfold st2; cbn [es_role_threads upd_mbar upd_role]; exact Th1.
    - unfold st2; cbn [es_unfenced upd_mbar upd_role]; exact Uf1.
    - unfold st2; cbn [es_bars upd_mbar upd_role]; exact Br1.
    - unfold st2; cbn [es_syncs upd_mbar upd_role]; exact Sy1.
    - intros r Hr Hne; unfold st2; cbn [es_roles upd_mbar upd_role];
        rewrite (proj2 (Nat.eqb_neq r pp_env_role) ltac:(unfold pp_env_role; lia)), Ro1_eq;
        unfold st1_base; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq r c) Hne); reflexivity.
    - unfold st2; cbn [es_roles upd_mbar upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc];
        unfold vc_set, env_ep2; rewrite Nat.eqb_refl, Henv_st1; lia.
    - intros r x Hr; unfold st2; cbn [es_roles upd_mbar upd_role];
        rewrite (proj2 (Nat.eqb_neq r pp_env_role) ltac:(unfold pp_env_role; lia)), Ro1_eq;
        unfold st1_base; cbn [es_roles upd_role]; destruct (Nat.eqb_spec r c) as [->|]; [cbn; apply vc_inc_ge | lia].
    - unfold st2; cbn [es_roles upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq c pp_env_role) ltac:(unfold pp_env_role; lia)), Ro1_eq;
        unfold st1_base; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity.
    - unfold st2; cbn [es_roles upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq c pp_env_role) ltac:(unfold pp_env_role; lia)), Ro1_eq;
        unfold st1_base; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity.
    - unfold st2; cbn [es_roles upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq c pp_env_role) ltac:(unfold pp_env_role; lia)), Ro1_eq;
        unfold st1_base; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity.
    - intros m Hm; unfold st2; cbn [es_mbars upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq m (pp_mempty R s_prev)) Hm), Mb1; reflexivity.
    - intros x Hnx; unfold st2; cbn [es_slots upd_mbar upd_role]; apply Hsl1_out; exact Hnx.
    - exact Hbd2.
    - rewrite Hks2_eq; reflexivity.
    - rewrite Hks2_eq; reflexivity.
    - rewrite Hks2_eq; reflexivity.
    - rewrite Hks2_eq; reflexivity.
    - rewrite Hks2_eq; reflexivity.
    - rewrite Hks2_eq; reflexivity.
    - intros m Hm; rewrite Hks2_eq; cbn [kn_done]; unfold upd; rewrite (proj2 (Nat.eqb_neq m (pp_mempty R s_prev)) Hm); reflexivity.
    - intros e0 m0 ph0 He0 Hf; rewrite Hks2_eq; cbn [kn_env find fst].
      assert (Hne : env_ep2 <> e0) by (unfold env_ep2; rewrite Henv_st1; lia).
      rewrite (proj2 (Nat.eqb_neq env_ep2 e0) Hne); exact Hf.
    - intros g' Hg'. unfold pp_lock_stage_inv; rewrite Hg'.
      exists mbf, mbe2.
      repeat (match goal with |- _ /\ _ => split end);
        try reflexivity; try assumption.
      + unfold st2; cbn [es_mbars upd_mbar upd_role];
          rewrite (proj2 (Nat.eqb_neq (pp_mfull s_prev) (pp_mempty R s_prev)) ltac:(unfold pp_mfull, pp_mempty; lia)), Mb1; exact Emf.
      + unfold st2; cbn [es_mbars upd_mbar upd_role]; rewrite Nat.eqb_refl; reflexivity.
      + intros r Hr; unfold st2; cbn [es_roles upd_mbar upd_role];
          rewrite (proj2 (Nat.eqb_neq r pp_env_role) ltac:(unfold pp_env_role; lia)), Ro1_eq;
          unfold st1_base; cbn [es_roles upd_role]; destruct (Nat.eqb_spec r c) as [->|];
          [cbn; split; [eapply Nat.le_trans; [exact (Ivcf c ltac:(lia)) | apply vc_inc_ge]
                       |eapply Nat.le_trans; [exact (Ivce c ltac:(lia)) | apply vc_inc_ge]]
          |split; [exact (Ivcf r Hr) | exact (Ivce r Hr)]].
      + rewrite Hks2_eq; cbn [kn_lead]; lia.
      + intros _. exists cvc2; repeat (match goal with |- _ /\ _ => split end).
        * cbn [mb_completed_vcs mbe2]; rewrite Nat.eqb_refl; reflexivity.
        * rewrite Hks2_eq; cbn [kn_done]; unfold upd; rewrite Nat.eqb_refl.
          rewrite count_of_learn_other by (intro E; injection E; unfold pp_mfull, pp_mempty; lia).
          eapply Nat.le_trans; [|apply count_of_join_ge_l].
          unfold role_gives; rewrite count_of_learn_other by discriminate; rewrite count_of_learn_other by discriminate.
          eapply Nat.le_trans; [exact Hkn_f | apply Hal_ld].
        * rewrite Hks2_eq; cbn [kn_done]; unfold upd; rewrite Nat.eqb_refl, count_of_learn_same; lia.
        * intros x Hx; destruct (Hsl_sp x Hx) as (W0 & Rd0 & Pr0 & _ & Rf0); destruct (Hsl1_meta x) as (W1 & Pr1 & Rds1).
          exists env_ep; repeat (match goal with |- _ /\ _ => split end).
          -- unfold st2; cbn [es_slots upd_mbar upd_role]; congruence.
          -- unfold st2; cbn [es_slots upd_mbar upd_role]; congruence.
          -- unfold cvc2, vc_set, env_ep2; rewrite Nat.eqb_refl, Henv_st1; lia.
          -- unfold st2; cbn [es_roles upd_mbar upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc];
               unfold vc_set, env_ep2; rewrite Nat.eqb_refl, Henv_st1; lia.
          -- rewrite Hks2_eq; cbn [kn_env find fst];
               rewrite (proj2 (Nat.eqb_neq env_ep2 env_ep) ltac:(unfold env_ep2; rewrite Henv_st1; lia)); exact Henv.
          -- intros rr re Hrd; unfold st2 in Hrd; cbn [es_slots upd_mbar upd_role] in Hrd.
             destruct (Rds1 rr re Hrd) as [(_ & -> & ->)|Hrd0]; [|rewrite Rd0 in Hrd0; contradiction].
             split.
             ++ unfold cvc2, vc_set; rewrite (proj2 (Nat.eqb_neq c pp_env_role) ltac:(unfold pp_env_role; lia)).
                eapply Nat.le_trans; [|apply vc_join_ge_r]; rewrite Ro1_eq; unfold st1_base; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn; lia.
             ++ rewrite Hks2_eq; cbn [kn_done]; unfold upd; rewrite Nat.eqb_refl;
                  rewrite count_of_learn_other by discriminate; eapply Nat.le_trans; [|apply count_of_join_ge_l].
                unfold role_gives; rewrite count_of_learn_same; unfold own_epoch; rewrite Ro1_eq;
                  unfold st1_base; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc rs1]; lia.
      + intros x Hx; destruct (Hsl_sp x Hx) as (_ & _ & _ & _ & Rf0); split; [|split].
        * unfold st2; cbn [es_slots upd_mbar upd_role]; apply Hsp_none1; exact Hx.
        * rewrite Hks2_eq; cbn [kn_rf]; exact Rf0.
        * intros ?; lia.
  Qed.

  (** *** 5e. Unified turn invariant & ping-mbarrier helpers *)

  Definition pp_ping_of (c : nat) : mbar_id := if c =? 0 then pp_mping0 R else pp_mping1 R.

  Definition pp_turn_inv (turn : nat) (st : epoch_state) (ks : kstate) (p : role_progs) : Prop :=
    let t0 := (turn + 1) / 2 in
    let t1 := turn / 2 in
    let c := turn mod 2 in
    let prev_c := 1 - c in
    let m_last := pp_ping_of prev_c in
    let m_own := pp_ping_of c in
    let ph_last := if prev_c =? 0 then t0 else t1 in
    let ph_own := if c =? 0 then t0 else t1 in
    turn <= 2 * T /\
    es_n_roles st = 3 /\ es_n_slots st = ppr_n_slots rp /\
    es_role_threads st = pp_threads /\ es_unfenced st = [] /\
    es_bars st 0 = Some (pp_all_roles, pp_total_threads) /\
    (forall r, 3 <= r -> p r = []) /\
    p pp_prod = pp_prod_from (turn * C) ++ pp_role_tail rp P pp_prod /\
    p 0 = pp_cons_tiles_from 0 t0 ++ pp_role_tail rp P 0 /\
    p 1 = pp_cons_tiles_from 1 t1 ++ pp_role_tail rp P 1 /\
    (forall r, r < 3 -> rs_wgmma_queue (es_roles st r) = [] /\
                        rs_wgmma_pending_smem (es_roles st r) = [] /\
                        rs_wgmma_pending_regs (es_roles st r) = []) /\
    (forall r, r < 3 -> pp_mbar_known ks (kn_all ks r) /\ pp_mbar_known ks (kn_lead ks r)) /\
    (forall r f, count_of (kn_all ks r) f <= count_of (kn_lead ks r) f) /\
    ks_bounded st ks /\
    pp_lock_ping_inv st ks (pp_mping0 R) t0 /\
    pp_lock_ping_inv st ks (pp_mping1 R) t1 /\
    (forall m, (forall s, s < R -> m <> pp_mfull s /\ m <> pp_mempty R s) ->
      m <> pp_mping0 R -> m <> pp_mping1 R -> es_mbars st m = None) /\
    (if turn =? 0 then
       count_of (kn_all ks 0) (FPhase (pp_mping0 R)) = 0 /\
       count_of (kn_all ks 1) (FPhase (pp_mping0 R)) = 0 /\
       count_of (kn_all ks 0) (FPhase (pp_mping1 R)) = 0 /\
       count_of (kn_all ks 1) (FPhase (pp_mping1 R)) = 0 /\
       (forall s, s < R -> count_of (kn_all ks 0) (FPhase (pp_mfull s)) = 0)
     else
       ph_last - 1 <= count_of (kn_all ks c) (FPhase m_last) /\
       ph_own <= count_of (kn_all ks prev_c) (FPhase m_own) /\
       ph_last <= count_of (kn_done ks m_last) (FPhase m_last) /\
       ph_own <= count_of (kn_done ks m_last) (FPhase m_own) /\
       (forall s, s < R -> rev_of R (turn * C) s <= count_of (kn_done ks m_last) (FPhase (pp_mfull s)))) /\
    (forall s, s < R -> pp_lock_stage_inv st ks (turn * C) s).

  Lemma pp_lock_inv_0_to_turn_0 : forall st ks p,
    pp_lock_inv 0 st ks p -> pp_turn_inv 0 st ks p.
  Proof.
    intros st ks p H; unfold pp_lock_inv in H; unfold pp_turn_inv; cbn [Nat.add Nat.div Nat.modulo Nat.sub Nat.eqb] in H |- *.
    replace (2 * 0 * C) with 0 in H by lia; replace (0 * C) with 0 by lia.
    decompose [and] H; repeat (match goal with |- _ /\ _ => split end); try assumption; try lia.
  Qed.

  Lemma pp_count_of_join_le_r : forall a b1 b2 g,
    count_of b1 g <= count_of b2 g -> count_of (know_join a b1) g <= count_of (know_join a b2) g.
  Proof.
    induction a as [|[f n] a IH]; intros b1 b2 g Hle; [exact Hle|]; cbn [know_join fold_left fst snd]; apply IH.
    destruct (fact_eqb f g) eqn:Ef;
      [apply fact_eqb_eq in Ef; subst; rewrite !count_of_learn_same; lia
      |rewrite !count_of_learn_other by (intro E; subst; rewrite fact_eqb_refl in Ef; discriminate); exact Hle].
  Qed.

  Lemma pp_ksched_ping_wait : forall c m ph st ks p tail,
    c < 2 -> 1 <= ph ->
    (m = pp_mping0 R \/ m = pp_mping1 R) ->
    es_n_roles st = 3 -> es_n_slots st = ppr_n_slots rp ->
    es_role_threads st = pp_threads -> es_unfenced st = [] ->
    p c = ActMbarTryWait c m (Nat.odd (ph - 1)) false :: tail ->
    pp_lock_ping_inv st ks m ph ->
    pp_mbar_known ks (kn_all ks c) ->
    (forall r f, count_of (kn_all ks r) f <= count_of (kn_lead ks r) f) ->
    ph - 1 <= count_of (kn_all ks c) (FPhase m) ->
    ks_bounded st ks ->
    exists tr st1 ks1 p1,
      pp_ksched st ks p tr st1 ks1 p1 /\
      p1 c = tail /\ (forall r, r <> c -> p1 r = p r) /\
      es_n_roles st1 = 3 /\ es_n_slots st1 = ppr_n_slots rp /\
      es_role_threads st1 = pp_threads /\ es_unfenced st1 = [] /\
      es_slots st1 = es_slots st /\ es_mbars st1 = es_mbars st /\
      es_bars st1 = es_bars st /\ es_syncs st1 = es_syncs st /\
      (forall r, r <> c -> es_roles st1 r = es_roles st r) /\
      (forall r x, r < 3 -> rs_vc (es_roles st r) x <= rs_vc (es_roles st1 r) x) /\
      rs_wgmma_queue (es_roles st1 c) = rs_wgmma_queue (es_roles st c) /\
      rs_wgmma_pending_smem (es_roles st1 c) = rs_wgmma_pending_smem (es_roles st c) /\
      rs_wgmma_pending_regs (es_roles st1 c) = rs_wgmma_pending_regs (es_roles st c) /\
      ks_bounded st1 ks1 /\
      (forall r, r <> c -> kn_all ks1 r = kn_all ks r /\ kn_lead ks1 r = kn_lead ks r) /\
      (forall f, count_of (kn_all ks c) f <= count_of (kn_all ks1 c) f) /\
      (forall f, count_of (kn_lead ks c) f <= count_of (kn_lead ks1 c) f) /\
      (forall f, count_of (kn_done ks m) f <= count_of (kn_all ks1 c) f) /\
      (forall r f, count_of (kn_all ks1 r) f <= count_of (kn_lead ks1 r) f) /\
      kn_fence ks1 = kn_fence ks /\ kn_done ks1 = kn_done ks /\
      kn_env ks1 = kn_env ks /\ kn_px ks1 = kn_px ks /\
      kn_init ks1 = kn_init ks /\ kn_rf ks1 = kn_rf ks.
  Proof.
    intros c m ph st ks p tail Hc Hph Hm Hnr Hns Hth Huf Hpc Hpi Hmk Hall_ld Hkn Hbd.
    destruct Hpi as (mb & Emb & Iam & Irm & Ifnm & Ivcm & Phm & Arm & Ptm & Ism & Cmm & Slm & Hcvc_ex).
    destruct (Hcvc_ex ltac:(lia)) as (cvc & Hcvc).
    set (aw := ActMbarTryWait c m (Nat.odd (ph - 1)) false).
    assert (Hwf_w : act_wf st aw = true) by (unfold aw; apply pp_act_wf_mbar_op; [exact Hnr | exact Hth | lia]).
    set (p1 := set_prog p c tail).
    assert (Hrd_w : bridge_ready st p aw p1) by (eapply ReadyRole; [exact Hpc | reflexivity]).
    set (st1 := upd_role st c (set_role_vc (es_roles st c) (vc_join (rs_vc (es_roles st c)) cvc))).
    assert (Hs1 : epoch_step st aw = Some st1).
    { rewrite epoch_step_unfold_wf by exact Hwf_w; unfold aw; cbn [epoch_step_core].
      rewrite Emb.
      assert (Hvis : mbar_visible_to (rs_vc (es_roles st c)) c mb = true).
      { unfold mbar_visible_to; rewrite Ifnm, Irm; destruct (Nat.eqb_spec c pp_prod); [unfold pp_prod in *; lia|].
        cbn [andb]; unfold vc_happens_after; apply Nat.leb_le; apply Ivcm; lia. }
      rewrite Hvis, Phm; destruct ph as [|ph']; [lia|]; replace (S ph' - 1) with ph' in * by lia.
      rewrite odd_succ_negb; destruct (Nat.odd ph'); cbn [negb Bool.eqb]; rewrite Hcvc; reflexivity. }
    assert (Hnm_w : needs_met st ks aw = true).
    { unfold aw; cbn [needs_met]; unfold phase_of; rewrite Emb, Phm.
      destruct Hmk as [_ [Hp0 Hp1]]; destruct Hm as [->| ->]; [rewrite Hp0 | rewrite Hp1]; apply Nat.leb_le; lia. }
    set (ks1 := teach st st1 ks aw).
    assert (Hks1_eq : ks1 = set_kn ks
      (upd (kn_all ks) c (know_join (kn_done ks m) (kn_all ks c)))
      (upd (kn_lead ks) c (know_join (kn_done ks m) (kn_lead ks c))) (kn_now ks))
      by (unfold ks1, aw; cbn [teach]; reflexivity).
    assert (Hbd1 : ks_bounded st1 ks1).
    { assert (Hoe : forall r, own_epoch st r <= own_epoch st1 r)
        by (intros r; unfold own_epoch, st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec r c) as [->|]; [cbn; apply vc_join_ge_l | lia]).
      assert (Hfnm : forall r, kn_fence ks r <= kn_fence ks1 r) by (intros r; rewrite Hks1_eq; cbn; lia).
      assert (Hphm : forall m0, phase_of st m0 <= phase_of st1 m0) by (intros m0; unfold phase_of, st1; cbn; lia).
      destruct Hbd as (B1 & B2 & B3); split; [|split].
      - intros r; split; rewrite Hks1_eq at 2; cbn [set_kn kn_all kn_lead]; unfold upd; destruct (Nat.eqb_spec r c) as [->|];
          try (apply kbound_join; eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm;
               [exact (proj2 (B2 m)) | first [exact (proj1 (B1 c)) | exact (proj2 (B1 c))]]);
          eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; [exact (proj1 (B1 r)) | exact (proj2 (B1 r))].
      - intros m0; split; rewrite Hks1_eq at 2; cbn [set_kn kn_now kn_done];
          eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; [exact (proj1 (B2 m0)) | exact (proj2 (B2 m0))].
      - intros x; rewrite Hks1_eq at 2; cbn [set_kn kn_rf];
          eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (B3 x). }
    exists [(aw, act_phase st aw)], st1, ks1, p1; repeat (match goal with |- _ /\ _ => split end);
      try (eapply pp_ksched_one; [exact Hrd_w | exact Hs1 | exact Hnm_w]);
      try (unfold p1, set_prog; rewrite Nat.eqb_refl; reflexivity);
      try (intros r Hr; unfold p1, set_prog; rewrite (proj2 (Nat.eqb_neq r c) Hr); reflexivity);
      try (unfold st1; cbn; assumption); try (unfold st1; cbn; reflexivity);
      try (rewrite Hks1_eq; reflexivity); try exact Hbd1.
    - intros r Hr; unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq r c) Hr); reflexivity.
    - intros r x Hr; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec r c) as [->|]; [cbn; apply vc_join_ge_l | lia].
    - unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity.
    - unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity.
    - unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity.
    - intros r Hr; rewrite Hks1_eq; cbn [set_kn kn_all kn_lead]; unfold upd; rewrite (proj2 (Nat.eqb_neq r c) Hr); auto.
    - intros f; rewrite Hks1_eq; cbn [set_kn kn_all]; unfold upd; rewrite Nat.eqb_refl; apply count_of_join_ge_r.
    - intros f; rewrite Hks1_eq; cbn [set_kn kn_lead]; unfold upd; rewrite Nat.eqb_refl; apply count_of_join_ge_r.
    - intros f; rewrite Hks1_eq; cbn [set_kn kn_all]; unfold upd; rewrite Nat.eqb_refl; apply count_of_join_ge_l.
    - intros r f; rewrite Hks1_eq; cbn [set_kn kn_all kn_lead]; unfold upd; destruct (Nat.eqb_spec r c) as [->|];
        [apply pp_count_of_join_le_r; apply Hall_ld | apply Hall_ld].
  Qed.

  Lemma pp_ksched_ping_arrive : forall c ph st ks p tail,
    c < 2 ->
    let m := pp_ping_of c in
    es_n_roles st = 3 -> es_n_slots st = ppr_n_slots rp ->
    es_role_threads st = pp_threads -> es_unfenced st = [] ->
    p c = ActMbarArrive c m 1 false :: tail ->
    pp_lock_ping_inv st ks m ph ->
    pp_mbar_known ks (kn_all ks c) ->
    (forall f, count_of (kn_all ks c) f <= count_of (kn_lead ks c) f) ->
    ph <= count_of (kn_all ks c) (FPhase m) ->
    ks_bounded st ks ->
    exists tr st1 ks1 p1,
      pp_ksched st ks p tr st1 ks1 p1 /\
      p1 c = tail /\ (forall r, r <> c -> p1 r = p r) /\
      es_n_roles st1 = 3 /\ es_n_slots st1 = ppr_n_slots rp /\
      es_role_threads st1 = pp_threads /\ es_unfenced st1 = [] /\
      es_slots st1 = es_slots st /\ es_bars st1 = es_bars st /\ es_syncs st1 = es_syncs st /\
      (forall r, r < 3 -> es_roles st1 r = es_roles st r) /\
      rs_vc (es_roles st pp_env_role) pp_env_role <= rs_vc (es_roles st1 pp_env_role) pp_env_role /\
      (forall m0, m0 <> m -> es_mbars st1 m0 = es_mbars st m0) /\
      pp_lock_ping_inv st1 ks1 m (S ph) /\
      ks_bounded st1 ks1 /\
      kn_all ks1 = kn_all ks /\ kn_lead ks1 = kn_lead ks /\ kn_fence ks1 = kn_fence ks /\
      kn_px ks1 = kn_px ks /\ kn_init ks1 = kn_init ks /\ kn_rf ks1 = kn_rf ks /\
      (forall m0, m0 <> m -> kn_done ks1 m0 = kn_done ks m0) /\
      S ph <= count_of (kn_done ks1 m) (FPhase m) /\
      (forall m0, m0 <> m -> count_of (kn_all ks c) (FPhase m0) <= count_of (kn_done ks1 m) (FPhase m0)) /\
      (forall e0 m0 ph0,
        e0 <= rs_vc (es_roles st pp_env_role) pp_env_role ->
        find (fun e => fst e =? e0) (kn_env ks) = Some (e0, (m0, ph0)) ->
        find (fun e => fst e =? e0) (kn_env ks1) = Some (e0, (m0, ph0))).
  Proof.
    intros c ph st ks p tail Hc m Hnr Hns Hth Huf Hpc Hpi Hmk Hal_ld Hkn Hbd.
    destruct Hpi as (mb & Emb & Iam & Irm & Ifnm & Ivcm & Phm & Arm & Ptm & Ism & Cmm & Slm & _).
    set (aa := ActMbarArrive c m 1 false).
    assert (Hwf_a : act_wf st aa = true) by (unfold aa; apply pp_act_wf_mbar_op; [exact Hnr | exact Hth | lia]).
    set (p1 := set_prog p c tail).
    assert (Hrd_a : bridge_ready st p aa p1) by (eapply ReadyRole; [exact Hpc | reflexivity]).
    assert (Hnm_a : needs_met st ks aa = true).
    { unfold aa; cbn [needs_met]; unfold phase_of; rewrite Emb, Phm.
      destruct Hmk as [_ [Hp0 Hp1]].
      assert (Hkm : knows_mbar ks (kn_all ks c) m = true)
        by (unfold m, pp_ping_of; destruct c; [exact Hp0 | exact Hp1]).
      rewrite Hkm. destruct Hbd as (B1 & _ & _);
        pose proof (kbound_count_le _ _ (FPhase m) (proj1 (B1 c))) as Hle;
        cbn [cur_bound] in Hle; unfold phase_of in Hle; rewrite Emb, Phm in Hle.
      apply Nat.eqb_eq; lia. }
    set (env_ep := S (rs_vc (es_roles st pp_env_role) pp_env_role)).
    set (cvc1 := vc_set pp_env_role env_ep (vc_join (mb_phase_vc mb) (rs_vc (es_roles st c)))).
    set (mb1 := mk_mbar_record 128 pp_prod (mb_init_vc mb) true (S ph) 0 0 0 0 vc_empty []
                  (fun p' => if p' =? ph then Some cvc1 else mb_completed_vcs mb p')).
    set (st1 := upd_mbar (upd_role st pp_env_role (set_role_vc (es_roles st pp_env_role) (vc_set pp_env_role env_ep (rs_vc (es_roles st pp_env_role))))) m mb1).
    assert (Hs1 : epoch_step st aa = Some st1).
    { rewrite epoch_step_unfold_wf by exact Hwf_a; unfold aa; cbn [epoch_step_core].
      rewrite Emb, Hth; unfold pp_threads.
      assert (Hvis : mbar_visible_to (rs_vc (es_roles st c)) c mb = true).
      { unfold mbar_visible_to; rewrite Ifnm, Irm; destruct (Nat.eqb_spec c pp_prod); [unfold pp_prod in *; lia|].
        cbn [andb]; unfold vc_happens_after; apply Nat.leb_le; apply Ivcm; lia. }
      rewrite Hvis, Arm, Iam; replace (128 * 1) with 128 by lia; cbn [Nat.add Nat.eqb Nat.leb andb negb].
      unfold mbar_maybe_complete; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas mb_phase mb_init_role mb_init_vc mb_fenced_init mb_phase_vc mb_phase_slots mb_completed_vcs].
      rewrite Ptm, Ism, Cmm, Slm, Phm, Irm, Ifnm; cbn [Nat.eqb andb fold_left].
      unfold st1, mb1, cvc1, env_ep, role_env; rewrite Hnr; change pp_env_role with 3; reflexivity. }
    set (ks1 := teach st st1 ks aa).
    set (kn_now1 := upd (kn_now ks) m (know_join (role_gives st ks c) (kn_now ks m))).
    assert (Hks1_eq : ks1 = mk_kstate (kn_all ks) (kn_lead ks) (kn_fence ks)
                              (upd kn_now1 m [])
                              (upd (kn_done ks) m (learn (FPhase m) (S ph) (know_join (role_gives st ks c) (kn_now ks m))))
                              ((env_ep, (m, S ph)) :: kn_env ks) (kn_px ks) (kn_init ks) (kn_rf ks)).
    { unfold ks1, aa; cbn [teach set_kn]; unfold close_phase, phase_of.
      rewrite Emb, Phm; unfold st1; cbn [es_mbars upd_mbar upd_role]; rewrite Nat.eqb_refl; cbn [mb_phase mb1].
      rewrite (proj2 (Nat.eqb_neq ph (S ph)) ltac:(lia)).
      unfold own_epoch, role_env; cbn [es_n_roles es_roles upd_mbar upd_role]; rewrite Hnr; change 3 with pp_env_role;
        rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; unfold vc_set; rewrite Nat.eqb_refl;
        cbn [set_kn kn_now kn_done kn_all kn_lead kn_fence kn_env kn_px kn_init kn_rf]; f_equal; try reflexivity.
      f_equal; f_equal; rewrite upd_same; reflexivity. }
    assert (Hbd1 : ks_bounded st1 ks1).
    { assert (Hoe : forall r, own_epoch st r <= own_epoch st1 r)
        by (intros r; unfold own_epoch, st1; cbn [es_roles upd_mbar upd_role]; destruct (Nat.eqb_spec r pp_env_role) as [->|]; [cbn; unfold vc_set, env_ep; cbn [Nat.eqb]; lia | lia]).
      assert (Hfnm : forall r, kn_fence ks r <= kn_fence ks1 r) by (intros r; rewrite Hks1_eq; cbn; lia).
      assert (Hphm : forall m0, phase_of st m0 <= phase_of st1 m0)
        by (intros m0; unfold phase_of, st1; cbn [es_mbars upd_mbar upd_role]; destruct (Nat.eqb_spec m0 m) as [->|]; [rewrite Emb, Phm; cbn; lia | lia]).
      destruct Hbd as (B1 & B2 & B3); split; [|split].
      - intros r; split; eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm;
          rewrite Hks1_eq; cbn [kn_all kn_lead]; [exact (proj1 (B1 r)) | exact (proj2 (B1 r))].
      - intros m0; split.
        + rewrite Hks1_eq at 2; cbn [kn_now]; unfold upd; destruct (Nat.eqb_spec m0 m) as [->|Hne];
            [apply kbound_nil | unfold kn_now1, upd; rewrite (proj2 (Nat.eqb_neq m0 m) Hne); eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (proj1 (B2 m0))].
        + rewrite Hks1_eq at 2; cbn [kn_done]; unfold upd; destruct (Nat.eqb_spec m0 m) as [->|].
          * apply kbound_learn; [|cbn [cur_bound]; unfold phase_of, st1; cbn [es_mbars upd_mbar upd_role]; rewrite Nat.eqb_refl; cbn; lia].
            apply kbound_join.
            -- unfold role_gives; apply kbound_learn; [|cbn [cur_bound]; apply Hoe].
               apply kbound_learn; [eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (proj2 (B1 c)) | cbn [cur_bound]; apply Hfnm].
            -- eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (proj1 (B2 m)).
          * eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (proj2 (B2 m0)).
      - intros x; rewrite Hks1_eq at 2; cbn [kn_rf];
          eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (B3 x). }
    exists [(aa, act_phase st aa)], st1, ks1, p1; repeat (match goal with |- _ /\ _ => split end);
      try (eapply pp_ksched_one; [exact Hrd_a | exact Hs1 | exact Hnm_a]);
      try (unfold p1, set_prog; rewrite Nat.eqb_refl; reflexivity);
      try (intros r Hr; unfold p1, set_prog; rewrite (proj2 (Nat.eqb_neq r c) Hr); reflexivity);
      try (unfold st1; cbn; assumption); try (unfold st1; cbn; reflexivity);
      try (rewrite Hks1_eq; reflexivity); try exact Hbd1.
    - intros r Hr; unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq r pp_env_role) ltac:(unfold pp_env_role; lia)); reflexivity.
    - unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; unfold vc_set, env_ep; rewrite Nat.eqb_refl; lia.
    - intros m0 Hm0; unfold st1; cbn [es_mbars upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq m0 m) Hm0); reflexivity.
    - unfold pp_lock_ping_inv; exists mb1; repeat (match goal with |- _ /\ _ => split end); try reflexivity.
      + unfold st1; cbn [es_mbars upd_mbar upd_role]; rewrite Nat.eqb_refl; reflexivity.
      + intros r Hr; unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq r pp_env_role) ltac:(unfold pp_env_role; lia)); apply Ivcm; exact Hr.
      + intros _; exists cvc1; cbn [mb_completed_vcs mb1]; replace (S ph - 1) with ph by lia; rewrite Nat.eqb_refl; reflexivity.
    - intros m0 Hm0; rewrite Hks1_eq; cbn [kn_done]; unfold upd; rewrite (proj2 (Nat.eqb_neq m0 m) Hm0); reflexivity.
    - rewrite Hks1_eq; cbn [kn_done]; unfold upd; rewrite Nat.eqb_refl, count_of_learn_same; lia.
    - intros m0 Hm0; rewrite Hks1_eq; cbn [kn_done]; unfold upd; rewrite Nat.eqb_refl.
      rewrite count_of_learn_other by (intro E; injection E; exact Hm0).
      eapply Nat.le_trans; [|apply count_of_join_ge_l].
      unfold role_gives; rewrite count_of_learn_other by discriminate; rewrite count_of_learn_other by discriminate; apply Hal_ld.
    - intros e0 m0 ph0 He0 Hf; rewrite Hks1_eq; cbn [kn_env find fst];
        rewrite (proj2 (Nat.eqb_neq env_ep e0) ltac:(unfold env_ep; lia)); exact Hf.
  Qed.

  (** *** 5f. Single consumer chunk core (pre -> try_wait m_full -> wgmma_fence -> iss -> commit -> mid) *)

  Lemma pp_ksched_cons_chunk_core : forall c t ck ch mbf cvc_f env_ep prev_q st ks p tail,
    c < 2 -> t < T -> ck < C ->
    let g := (2 * t + c) * C + ck in
    let s := g mod R in
    let q := rev_of R g s in
    es_n_roles st = 3 -> es_n_slots st = ppr_n_slots rp ->
    es_role_threads st = pp_threads -> es_unfenced st = [] ->
    forallb (if ck =? 0 then is_sc_r c else is_scx_r AR c) (ppc_c_pre ch) = true ->
    forallb (pp_is_iss_r rp c s) (ppc_c_iss ch) = true ->
    forallb (is_scx_r AR c) (ppc_c_mid ch) = true ->
    p c = ppc_c_pre ch ++
          [ActMbarTryWait c (pp_mfull s) (Nat.odd q) false; ActWgmmaFence c] ++
          ppc_c_iss ch ++ [ActWgmmaCommit c] ++ ppc_c_mid ch ++ tail ->
    rs_wgmma_queue (es_roles st c) = prev_q ->
    (ck = 0 -> prev_q = []) ->
    (forall grp, In grp prev_q -> forall rg, In rg (wg_regs grp) -> In rg AR) ->
    rs_wgmma_pending_smem (es_roles st c) = [] ->
    rs_wgmma_pending_regs (es_roles st c) = [] ->
    (forall r, r < 3 -> r <> c ->
      rs_wgmma_queue (es_roles st r) = [] /\ rs_wgmma_pending_smem (es_roles st r) = [] /\ rs_wgmma_pending_regs (es_roles st r) = []) ->
    es_mbars st (pp_mfull s) = Some mbf ->
    mb_init_arrivals mbf = 1 -> mb_init_role mbf = pp_prod -> mb_fenced_init mbf = true ->
    (forall r, r < 3 -> mb_init_vc mbf pp_prod <= rs_vc (es_roles st r) pp_prod) ->
    mb_phase mbf = S q -> mb_completed_vcs mbf q = Some cvc_f -> env_ep <= cvc_f pp_env_role ->
    (forall x, In x (ppr_stage_slots rp s) ->
      es_slots st x = mk_slot_record (Some (pp_env_role, env_ep)) [] VisBoth OwnerNone /\
      owner_eq_wgmma pcrp st x OwnerNone) ->
    find (fun e => fst e =? env_ep) (kn_env ks) = Some (env_ep, (pp_mfull s, S q)) ->
    pp_mbar_known ks (kn_all ks c) ->
    (forall r f, count_of (kn_all ks r) f <= count_of (kn_lead ks r) f) ->
    q <= count_of (kn_all ks c) (FPhase (pp_mfull s)) ->
    S q <= count_of (kn_done ks (pp_mfull s)) (FPhase (pp_mfull s)) ->
    q <= count_of (kn_done ks (pp_mfull s)) (FPhase (pp_mempty R s)) ->
    ks_bounded st ks ->
    exists tr st' ks' p' grp,
      pp_ksched st ks p tr st' ks' p' /\
      p' c = tail /\ (forall r, r <> c -> p' r = p r) /\
      es_n_roles st' = 3 /\ es_n_slots st' = ppr_n_slots rp /\
      es_role_threads st' = pp_threads /\ es_unfenced st' = [] /\
      es_mbars st' = es_mbars st /\ es_bars st' = es_bars st /\ es_syncs st' = es_syncs st /\
      (forall r, r <> c -> es_roles st' r = es_roles st r) /\
      (forall r x, r < 3 -> rs_vc (es_roles st r) x <= rs_vc (es_roles st' r) x) /\
      env_ep <= rs_vc (es_roles st' c) pp_env_role /\
      rs_wgmma_queue (es_roles st' c) = prev_q ++ [grp] /\
      rs_wgmma_pending_smem (es_roles st' c) = [] /\
      rs_wgmma_pending_regs (es_roles st' c) = [] /\
      (forall x, In x (wg_smem_slots grp) -> In x (ppr_stage_slots rp s)) /\
      (forall rg, In rg (wg_regs grp) -> In rg AR) /\
      (forall x, In x (ppr_stage_slots rp s) ->
        sl_writer (es_slots st' x) = Some (pp_env_role, env_ep) /\
        sl_readers (es_slots st' x) = [] /\
        sl_proxy (es_slots st' x) = VisBoth /\
        owner_eq_wgmma pcrp st' x (sl_owner (es_slots st' x))) /\
      (forall x, ~ In x (ppr_stage_slots rp s) -> es_slots st' x = es_slots st x) /\
      ks_bounded st' ks' /\
      (forall r, r <> c -> kn_all ks' r = kn_all ks r /\ kn_lead ks' r = kn_lead ks r) /\
      (forall f, count_of (kn_all ks c) f <= count_of (kn_all ks' c) f) /\
      (forall f, count_of (kn_lead ks c) f <= count_of (kn_lead ks' c) f) /\
      (forall r f, count_of (kn_all ks' r) f <= count_of (kn_lead ks' r) f) /\
      S q <= count_of (kn_all ks' c) (FPhase (pp_mfull s)) /\
      q <= count_of (kn_all ks' c) (FPhase (pp_mempty R s)) /\
      kn_fence ks' = kn_fence ks /\ kn_done ks' = kn_done ks /\
      kn_env ks' = kn_env ks /\ kn_px ks' = kn_px ks /\
      kn_init ks' = kn_init ks /\ kn_rf ks' = kn_rf ks.
  Proof.
    intros c t ck ch mbf cvc_f env_ep prev_q st ks p tail Hc Ht Hck g s q
      Hnr Hns Hth Huf Hpre Hiss Hmid Hpc Hqc Hq0 Hqr Hpsc Hprc Hq_oth
      Emf Iaf Irf Ifnf Ivcf Phf Hcvc Henv_cvc Hsl_s Henv Hmk Hall_ld Hkn_c Hdn_f Hdn_e Hbd.
    assert (Hs : s < R) by (unfold s; apply Nat.mod_upper_bound; lia).
    (* Step 1: ppc_c_pre *)
    assert (Hstep1 : exists tr1 st1 p1,
      pp_ksched st ks p tr1 st1 ks p1 /\
      p1 c = [ActMbarTryWait c (pp_mfull s) (Nat.odd q) false; ActWgmmaFence c] ++
             ppc_c_iss ch ++ [ActWgmmaCommit c] ++ ppc_c_mid ch ++ tail /\
      (forall r, r <> c -> p1 r = p r) /\
      es_n_roles st1 = 3 /\ es_n_slots st1 = ppr_n_slots rp /\
      es_role_threads st1 = pp_threads /\ es_slots st1 = es_slots st /\
      es_mbars st1 = es_mbars st /\ es_bars st1 = es_bars st /\ es_syncs st1 = es_syncs st /\
      es_unfenced st1 = [] /\
      (forall r, r <> c -> es_roles st1 r = es_roles st r) /\
      (forall r, rs_vc (es_roles st1 r) = rs_vc (es_roles st r) /\
                 rs_wgmma_queue (es_roles st1 r) = rs_wgmma_queue (es_roles st r) /\
                 rs_wgmma_pending_smem (es_roles st1 r) = rs_wgmma_pending_smem (es_roles st r) /\
                 rs_wgmma_pending_regs (es_roles st1 r) = rs_wgmma_pending_regs (es_roles st r))).
    { destruct (Nat.eqb_spec ck 0) as [Hck0|Hckn0].
      - destruct (pp_ksched_sc_list c (ppc_c_pre ch) st ks p _ Hnr Hth ltac:(lia) Hpre Hpc)
          as (tr1 & st1 & p1 & Hk1 & Hp1c & Hp1o & N1 & Ns1 & Th1 & Sl1 & Mb1 & _ & Br1 & Sy1 & Uf1 & Roo1 & Ro1 & _).
        { intros rg _; unfold reg_in_flight; rewrite Hqc, (Hq0 Hck0), Hprc; reflexivity. }
        exists tr1, st1, p1; repeat (match goal with |- _ /\ _ => split end); try assumption; congruence.
      - destruct (pp_ksched_scx_list c (ppc_c_pre ch) st ks p _ Hnr Hth Hc Hpre Hpc
                    ltac:(rewrite Hprc; intros ? []) ltac:(rewrite Hqc; exact Hqr))
          as (tr1 & st1 & p1 & Hk1 & Hp1c & Hp1o & N1 & Ns1 & Th1 & Sl1 & Mb1 & _ & Br1 & Sy1 & Uf1 & Roo1 & Ro1 & _).
        exists tr1, st1, p1; repeat (match goal with |- _ /\ _ => split end); try assumption; congruence. }
    destruct Hstep1 as (tr1 & st1 & p1 & Hk1 & Hp1c & Hp1o & N1 & Ns1 & Th1 & Sl1 & Mb1 & Br1 & Sy1 & Uf1 & Roo1 & Ro1).
    assert (Hbd1 : ks_bounded st1 ks).
    { apply pp_ks_bounded_vc_mono with (st := st); [| |exact Hbd].
      - intros r; unfold own_epoch; destruct (Ro1 r) as [-> _]; lia.
      - intros m; unfold phase_of; rewrite Mb1; lia. }
    (* Step 2: ActMbarTryWait c (pp_mfull s) (Nat.odd q) false *)
    set (aw := ActMbarTryWait c (pp_mfull s) (Nat.odd q) false).
    assert (Hwf_w : act_wf st1 aw = true) by (unfold aw; apply pp_act_wf_mbar_op; [exact N1 | exact Th1 | lia]).
    cbn [app] in Hp1c.
    set (p2 := set_prog p1 c (ActWgmmaFence c :: ppc_c_iss ch ++ ActWgmmaCommit c :: ppc_c_mid ch ++ tail)).
    assert (Hrd_w : bridge_ready st1 p1 aw p2) by (eapply ReadyRole; [exact Hp1c | reflexivity]).
    set (st2 := upd_role st1 c (set_role_vc (es_roles st1 c) (vc_join (rs_vc (es_roles st1 c)) cvc_f))).
    assert (Hs2 : epoch_step st1 aw = Some st2).
    { rewrite epoch_step_unfold_wf by exact Hwf_w; unfold aw; cbn [epoch_step_core].
      rewrite Mb1, Emf.
      assert (Hvis : mbar_visible_to (rs_vc (es_roles st1 c)) c mbf = true).
      { unfold mbar_visible_to; rewrite Ifnf, Irf; destruct (Nat.eqb_spec c pp_prod); [unfold pp_prod in *; lia|].
        cbn [andb]; unfold vc_happens_after; apply Nat.leb_le; destruct (Ro1 c) as [-> _]; apply Ivcf; lia. }
      rewrite Hvis, Phf, odd_succ_negb; destruct (Nat.odd q); cbn [negb Bool.eqb]; rewrite Hcvc; reflexivity. }
    assert (Hnm_w : needs_met st1 ks aw = true).
    { unfold aw; cbn [needs_met]; unfold phase_of; rewrite Mb1, Emf, Phf.
      destruct Hmk as [Hmks _]; rewrite (proj1 (Hmks s Hs)); apply Nat.leb_le; lia. }
    set (ks2 := teach st1 st2 ks aw).
    assert (Hks2_eq : ks2 = set_kn ks
      (upd (kn_all ks) c (know_join (kn_done ks (pp_mfull s)) (kn_all ks c)))
      (upd (kn_lead ks) c (know_join (kn_done ks (pp_mfull s)) (kn_lead ks c))) (kn_now ks))
      by (unfold ks2, aw; cbn [teach]; reflexivity).
    assert (Hbd2 : ks_bounded st2 ks2).
    { assert (Hoe : forall r, own_epoch st1 r <= own_epoch st2 r)
        by (intros r; unfold own_epoch, st2; cbn [es_roles upd_role]; destruct (Nat.eqb_spec r c) as [->|]; [cbn; apply vc_join_ge_l | lia]).
      assert (Hfnm : forall r, kn_fence ks r <= kn_fence ks2 r) by (intros r; rewrite Hks2_eq; cbn; lia).
      assert (Hphm : forall m0, phase_of st1 m0 <= phase_of st2 m0) by (intros m0; unfold phase_of, st2; cbn; lia).
      destruct Hbd1 as (B1 & B2 & B3); split; [|split].
      - intros r; split; rewrite Hks2_eq at 2; cbn [set_kn kn_all kn_lead]; unfold upd; destruct (Nat.eqb_spec r c) as [->|];
          try (apply kbound_join; eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm;
               [exact (proj2 (B2 (pp_mfull s))) | first [exact (proj1 (B1 c)) | exact (proj2 (B1 c))]]);
          eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; [exact (proj1 (B1 r)) | exact (proj2 (B1 r))].
      - intros m0; split; rewrite Hks2_eq at 2; cbn [set_kn kn_now kn_done];
          eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; [exact (proj1 (B2 m0)) | exact (proj2 (B2 m0))].
      - intros x; rewrite Hks2_eq at 2; cbn [set_kn kn_rf];
          eapply pp_kbound_mono_st; try exact Hoe; try exact Hfnm; try exact Hphm; exact (B3 x). }
    (* Step 3: ActWgmmaFence c *)
    set (af := ActWgmmaFence c).
    assert (Hwf_f : act_wf st2 af = true).
    { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, af;
      rewrite (pp_role_wg_ok st2 c ltac:(unfold st2; cbn; exact N1) ltac:(unfold st2; cbn; exact Th1) ltac:(lia));
      unfold st2; cbn [es_n_roles es_role_threads upd_role];
      rewrite N1, Th1, pp_layout_ok, (proj2 (Nat.ltb_lt c 3) ltac:(lia)); reflexivity. }
    set (p3 := set_prog p2 c (ppc_c_iss ch ++ ActWgmmaCommit c :: ppc_c_mid ch ++ tail)).
    assert (Hrd_f : bridge_ready st2 p2 af p3)
      by (eapply ReadyRole; [unfold p2, set_prog; rewrite Nat.eqb_refl; reflexivity | reflexivity]).
    set (rs2 := es_roles st2 c).
    set (rs3 := mk_role_state (rs_vc rs2) (rs_cp_queue rs2) (rs_cp_pending rs2)
                  (rs_wgmma_queue rs2) (rs_wgmma_pending_smem rs2) (rs_wgmma_pending_regs rs2) []
                  (rs_bulk_queue rs2) (rs_bulk_pending rs2)).
    set (st3 := upd_role st2 c rs3).
    assert (Hs3 : epoch_step st2 af = Some st3)
      by (rewrite epoch_step_unfold_wf by exact Hwf_f; unfold af; cbn [epoch_step_core]; reflexivity).
    (* Step 4: ppc_c_iss *)
    assert (Hkn2_f : S q <= count_of (kn_all ks2 c) (FPhase (pp_mfull s)))
      by (rewrite Hks2_eq; cbn [set_kn kn_all]; unfold upd; rewrite Nat.eqb_refl; eapply Nat.le_trans; [exact Hdn_f | apply count_of_join_ge_l]).
    assert (Hkn2_e : q <= count_of (kn_all ks2 c) (FPhase (pp_mempty R s)))
      by (rewrite Hks2_eq; cbn [set_kn kn_all]; unfold upd; rewrite Nat.eqb_refl; eapply Nat.le_trans; [exact Hdn_e | apply count_of_join_ge_l]).
    assert (Hvc3_env : env_ep <= rs_vc (es_roles st3 c) pp_env_role).
    { unfold st3; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; unfold rs3, rs2, st2;
        cbn [rs_vc es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc];
        eapply Nat.le_trans; [exact Henv_cvc | apply vc_join_ge_r]. }
    destruct (pp_ksched_cons_iss c s (S q) env_ep (ppc_c_iss ch) st3 ks2 p3 (ActWgmmaCommit c :: ppc_c_mid ch ++ tail) Hc Hs
                ltac:(unfold st3, st2; cbn; exact N1) ltac:(unfold st3, st2; cbn; exact Ns1)
                ltac:(unfold st3, st2; cbn; exact Th1) ltac:(unfold st3, st2; cbn; exact Uf1)
                Hiss ltac:(unfold p3, set_prog; rewrite Nat.eqb_refl; reflexivity)
                ltac:(unfold st3; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; intros ? [])
                ltac:(unfold st3, rs3, rs2, st2; cbn [es_roles upd_role]; rewrite !Nat.eqb_refl; cbn; destruct (Ro1 c) as (_ & _ & _ & ->); rewrite Hprc; intros ? [])
                ltac:(unfold st3, rs3, rs2, st2; cbn [es_roles upd_role]; rewrite !Nat.eqb_refl; cbn; destruct (Ro1 c) as (_ & -> & _); rewrite Hqc; exact Hqr)
                ltac:(unfold st3, rs3, rs2, st2; cbn [es_roles upd_role]; rewrite !Nat.eqb_refl; cbn; destruct (Ro1 c) as (_ & _ & -> & _); rewrite Hpsc; intros ? [])
                ltac:(intros x Hx; destruct (Hsl_s x Hx) as [Hslx Ow0]; unfold st3, st2; cbn [es_slots upd_role]; rewrite Sl1, Hslx;
                      repeat split; eapply owner_eq_wgmma_ext; [|exact Ow0];
                      intros q0 _; unfold wgq_of; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c) as [->|];
                      [unfold rs3, rs2, st2; cbn [rs_wgmma_queue rs_wgmma_pending_smem es_roles upd_role]; rewrite Nat.eqb_refl; cbn; destruct (Ro1 c) as (_ & -> & -> & _); reflexivity
                      |destruct (Ro1 q0) as (_ & -> & -> & _); reflexivity])
                Hvc3_env ltac:(rewrite Hks2_eq; exact Henv) Hkn2_f)
      as (tr4 & st4 & p4 & Hk4 & Hp4c & Hp4o & N4 & Ns4 & Th4 & Uf4 & Mb4 & _ & Br4 & Sy4 & Roo4 & Vc4 & Q4 & Ps4 & Pr4 & Sl4 & Sl4o).
    (* Step 5: ActWgmmaCommit c *)
    set (ac := ActWgmmaCommit c).
    assert (Hwf_c : act_wf st4 ac = true).
    { unfold act_wf, roles_layout_ok, act_shape_ok, role_ok, ac.
      rewrite N4, Th4, pp_layout_ok, (pp_role_wg_ok st4 c N4 Th4 ltac:(lia)), (proj2 (Nat.ltb_lt c 3) ltac:(lia)); reflexivity. }
    set (p5 := set_prog p4 c (ppc_c_mid ch ++ tail)).
    assert (Hrd_c : bridge_ready st4 p4 ac p5) by (eapply ReadyRole; [exact Hp4c | reflexivity]).
    set (rs4 := es_roles st4 c).
    set (grp := mk_wgmma_group (rs_wgmma_pending_smem rs4) (rs_wgmma_pending_regs rs4)).
    set (rs5 := mk_role_state (rs_vc rs4) (rs_cp_queue rs4) (rs_cp_pending rs4)
                  (rs_wgmma_queue rs4 ++ [grp]) [] [] (rs_wgmma_touched_regs rs4)
                  (rs_bulk_queue rs4) (rs_bulk_pending rs4)).
    set (st5 := upd_role st4 c rs5).
    assert (Hs5 : epoch_step st4 ac = Some st5)
      by (rewrite epoch_step_unfold_wf by exact Hwf_c; unfold ac; cbn [epoch_step_core]; reflexivity).
    assert (Hq4_eq : rs_wgmma_queue (es_roles st4 c) = prev_q).
    { rewrite Q4; unfold st3, rs3, rs2, st2; cbn [es_roles upd_role]; rewrite !Nat.eqb_refl; cbn; destruct (Ro1 c) as (_ & -> & _); exact Hqc. }
    (* Step 6: ppc_c_mid *)
    destruct (pp_ksched_scx_list c (ppc_c_mid ch) st5 ks2 p5 tail
                ltac:(unfold st5; cbn; exact N4) ltac:(unfold st5; cbn; exact Th4) Hc Hmid
                ltac:(unfold p5, set_prog; rewrite Nat.eqb_refl; reflexivity)
                ltac:(unfold st5; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; intros ? [])
                ltac:(unfold st5; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue rs5]; unfold rs4; rewrite Hq4_eq;
                      intros g0 Hg0 rg Hrg; apply in_app_or in Hg0 as [H1|[<-|[]]]; [eapply Hqr; eassumption | apply Pr4; exact Hrg]))
      as (tr6 & st6 & p6 & Hk6 & Hp6c & Hp6o & N6 & Ns6 & Th6 & Sl6 & Mb6 & _ & Br6 & Sy6 & Uf6 & Roo6 & Ro6 & _).
    assert (Hwgq_46 : forall r, wgq_of (es_roles st6 r) = wgq_of (es_roles st4 r)).
    { intros r; unfold wgq_of; destruct (Ro6 r) as (_ & -> & -> & _); unfold st5; cbn [es_roles upd_role];
        destruct (Nat.eqb_spec r c) as [->|]; [|reflexivity].
      cbn [rs_wgmma_queue rs_wgmma_pending_smem rs5]; rewrite map_app, concat_app; cbn [map concat];
        rewrite app_nil_r, app_nil_r; reflexivity. }
    assert (Hbd6 : ks_bounded st6 ks2).
    { apply pp_ks_bounded_vc_mono with (st := st2); [| |exact Hbd2].
      - intros r; unfold own_epoch; destruct (Ro6 r) as [-> _]; unfold st5; cbn [es_roles upd_role];
          destruct (Nat.eqb_spec r c) as [->|];
          [cbn [rs_vc rs5]; unfold rs4; rewrite Vc4; unfold st3, rs3; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn; lia
          |rewrite Roo4 by exact n; unfold st3; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq r c) n); lia].
      - intros m0; unfold phase_of; rewrite Mb6; unfold st5; cbn [es_mbars upd_role]; rewrite Mb4; unfold st3; cbn; lia. }
    exists (tr1 ++ [(aw, act_phase st1 aw); (af, act_phase st2 af)] ++ tr4 ++ [(ac, act_phase st4 ac)] ++ tr6),
           st6, ks2, p6, grp.
    repeat (match goal with |- _ /\ _ => split end).
    - eapply pp_ksched_trans; [exact Hk1|].
      econstructor; [exact Hrd_w | exact Hs2 | exact Hnm_w |].
      econstructor; [exact Hrd_f | exact Hs3 | reflexivity | cbn [teach]].
      eapply pp_ksched_trans; [exact Hk4|].
      econstructor; [exact Hrd_c | exact Hs5 | reflexivity | cbn [teach]; exact Hk6].
    - exact Hp6c.
    - intros r Hr; rewrite Hp6o by exact Hr; unfold p5, set_prog; rewrite (proj2 (Nat.eqb_neq r c) Hr), Hp4o by exact Hr;
        unfold p3, p2, set_prog; rewrite !(proj2 (Nat.eqb_neq r c) Hr); apply Hp1o; exact Hr.
    - exact N6.
    - rewrite Ns6; unfold st5; cbn; exact Ns4.
    - exact Th6.
    - rewrite Uf6; unfold st5; cbn; exact Uf4.
    - rewrite Mb6; unfold st5; cbn; rewrite Mb4; unfold st3, st2; cbn; exact Mb1.
    - rewrite Br6; unfold st5; cbn; rewrite Br4; unfold st3, st2; cbn; exact Br1.
    - rewrite Sy6; unfold st5; cbn; rewrite Sy4; unfold st3, st2; cbn; exact Sy1.
    - intros r Hr; rewrite Roo6 by exact Hr; unfold st5; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq r c) Hr), Roo4 by exact Hr;
        unfold st3, st2; cbn [es_roles upd_role]; rewrite !(proj2 (Nat.eqb_neq r c) Hr); apply Roo1; exact Hr.
    - intros r x Hr; destruct (Ro6 r) as [-> _]; unfold st5; cbn [es_roles upd_role]; destruct (Nat.eqb_spec r c) as [->|Hne].
      + cbn [rs_vc rs5]; unfold rs4; rewrite Vc4; unfold st3, rs3, rs2, st2; cbn [es_roles upd_role]; rewrite !Nat.eqb_refl; cbn [rs_vc set_role_vc];
          destruct (Ro1 c) as [<- _]; apply vc_join_ge_l.
      + rewrite Roo4 by exact Hne; unfold st3, st2; cbn [es_roles upd_role]; rewrite !(proj2 (Nat.eqb_neq r c) Hne);
          destruct (Ro1 r) as [-> _]; lia.
    - destruct (Ro6 c) as [-> _]; unfold st5; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc rs5]; unfold rs4; rewrite Vc4; exact Hvc3_env.
    - destruct (Ro6 c) as (_ & -> & _); unfold st5; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue rs5]; unfold rs4; rewrite Hq4_eq; reflexivity.
    - destruct (Ro6 c) as (_ & _ & -> & _); unfold st5; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity.
    - destruct (Ro6 c) as (_ & _ & _ & ->); unfold st5; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity.
    - exact Ps4.
    - exact Pr4.
    - intros x Hx; destruct (Sl4 x Hx) as (W4 & Rd4 & Pr4' & Ow4); destruct (Hsl_s x Hx) as [Hslx _].
      rewrite Sl6; unfold st5; cbn [es_slots upd_role]; repeat split; try assumption.
      + rewrite Rd4; unfold st3, st2; cbn [es_slots upd_role]; rewrite Sl1, Hslx; reflexivity.
      + eapply owner_eq_wgmma_ext; [intros q0 _; rewrite Hwgq_46; reflexivity | exact Ow4].
    - intros x Hnx; rewrite Sl6; unfold st5; cbn [es_slots upd_role]; rewrite Sl4o by exact Hnx; unfold st3, st2; cbn [es_slots upd_role]; rewrite Sl1; reflexivity.
    - exact Hbd6.
    - intros r Hr; rewrite Hks2_eq; cbn [set_kn kn_all kn_lead]; unfold upd; rewrite (proj2 (Nat.eqb_neq r c) Hr); auto.
    - intros f; rewrite Hks2_eq; cbn [set_kn kn_all]; unfold upd; rewrite Nat.eqb_refl; apply count_of_join_ge_r.
    - intros f; rewrite Hks2_eq; cbn [set_kn kn_lead]; unfold upd; rewrite Nat.eqb_refl; apply count_of_join_ge_r.
    - intros r f; rewrite Hks2_eq; cbn [set_kn kn_all kn_lead]; unfold upd; destruct (Nat.eqb_spec r c) as [->|];
        [apply pp_count_of_join_le_r; apply Hall_ld | apply Hall_ld].
    - exact Hkn2_f.
    - exact Hkn2_e.
    - rewrite Hks2_eq; reflexivity.
    - rewrite Hks2_eq; reflexivity.
    - rewrite Hks2_eq; reflexivity.
    - rewrite Hks2_eq; reflexivity.
    - rewrite Hks2_eq; reflexivity.
    - rewrite Hks2_eq; reflexivity.
  Qed.

  (** *** 5g. Invariant preservation helpers *)

  Lemma pp_mbar_known_mono_ks : forall ks1 ks2 k1 k2,
    kn_init ks2 = kn_init ks1 ->
    (forall f, count_of k1 f <= count_of k2 f) ->
    pp_mbar_known ks1 k1 -> pp_mbar_known ks2 k2.
  Proof.
    intros ks1 ks2 k1 k2 Hini Hge [Hs [Hp0 Hp1]]; split.
    - intros s Hlt; destruct (Hs s Hlt) as [H1 H2];
        split; eapply knows_mbar_mono; try exact H1; try exact H2; try exact Hge; rewrite Hini; reflexivity.
    - split; eapply knows_mbar_mono; try exact Hp0; try exact Hp1; try exact Hge; rewrite Hini; reflexivity.
  Qed.

  Lemma pp_ping_inv_preserve : forall st1 ks1 st2 ks2 m ph,
    es_mbars st2 m = es_mbars st1 m ->
    (forall r, r < 3 -> rs_vc (es_roles st1 r) pp_prod <= rs_vc (es_roles st2 r) pp_prod) ->
    pp_lock_ping_inv st1 ks1 m ph -> pp_lock_ping_inv st2 ks2 m ph.
  Proof.
    intros st1 ks1 st2 ks2 m ph Hmb Hvc (mb & Emb & I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11).
    exists mb; rewrite Hmb; repeat split; try assumption.
    intros r Hr; eapply Nat.le_trans; [apply I4; exact Hr | apply Hvc; exact Hr].
  Qed.

  Lemma pp_stage_inv_preserve : forall st1 ks1 st2 ks2 g1 g2 s,
    rev_of R g2 s = rev_of R g1 s ->
    es_mbars st2 (pp_mfull s) = es_mbars st1 (pp_mfull s) ->
    es_mbars st2 (pp_mempty R s) = es_mbars st1 (pp_mempty R s) ->
    (forall r, r < 3 -> rs_vc (es_roles st1 r) pp_prod <= rs_vc (es_roles st2 r) pp_prod) ->
    rs_vc (es_roles st1 pp_env_role) pp_env_role <= rs_vc (es_roles st2 pp_env_role) pp_env_role ->
    (forall x, In x (ppr_stage_slots rp s) -> es_slots st2 x = es_slots st1 x) ->
    count_of (kn_lead ks1 pp_prod) (FPhase (pp_mempty R s)) <= count_of (kn_lead ks2 pp_prod) (FPhase (pp_mempty R s)) ->
    kn_done ks2 (pp_mempty R s) = kn_done ks1 (pp_mempty R s) ->
    (forall x, In x (ppr_stage_slots rp s) -> kn_rf ks2 x = kn_rf ks1 x) ->
    (forall e0 m0 ph0,
      e0 <= rs_vc (es_roles st1 pp_env_role) pp_env_role ->
      find (fun e => fst e =? e0) (kn_env ks1) = Some (e0, (m0, ph0)) ->
      find (fun e => fst e =? e0) (kn_env ks2) = Some (e0, (m0, ph0))) ->
    pp_lock_stage_inv st1 ks1 g1 s -> pp_lock_stage_inv st2 ks2 g2 s.
  Proof.
    intros st1 ks1 st2 ks2 g1 g2 s Hrev Hmf Hme Hvc Henv_le Hsl Hpl Hdn Hrf Henv
      (mbf & mbe & Emf & Eme & I1 & I2 & I3 & I4 & I5 & I6 & Ivc & Phf & Phe & A1 & A2 & A3 & A4 & A5 & B1 & B2 & B3 & B4 & B5 & Hple & Hpos & Hsl0).
    unfold pp_lock_stage_inv; rewrite Hrev; exists mbf, mbe; rewrite Hmf, Hme.
    repeat (match goal with |- _ /\ _ => split end); try assumption; try lia.
    - intros r Hr; destruct (Ivc r Hr) as [H1 H2]; split; eapply Nat.le_trans; try apply (Hvc r Hr); assumption.
    - intros Hgt; destruct (Hpos Hgt) as (cvc & Hcvc & Hdf & Hde & Hsx).
      exists cvc; rewrite Hdn; repeat split; try assumption.
      intros x Hx; destruct (Hsx x Hx) as (we & Hw & Hpx & Hwc & Hwe & Hf & Hrds).
      exists we; rewrite (Hsl x Hx); repeat (match goal with |- _ /\ _ => split end); try assumption; try lia.
      apply Henv; [exact Hwe | exact Hf].
    - intros x Hx; rewrite (Hsl x Hx), (Hrf x Hx); apply Hsl0; exact Hx.
  Qed.

  Lemma pp_owner_none_when_empty : forall st x,
    (forall r, r < 2 -> rs_wgmma_queue (es_roles st r) = [] /\ rs_wgmma_pending_smem (es_roles st r) = []) ->
    owner_eq_wgmma pcrp st x OwnerNone.
  Proof.
    intros st x Hempty; unfold owner_eq_wgmma; intros r Hr; cbn [pcr_n_cons pp_as_pc_rp] in Hr.
    destruct (Hempty r Hr) as [H1 H2]; unfold wgq_of; rewrite H1, H2; reflexivity.
  Qed.

  Lemma pp_owner_none_when_other_stage : forall st c grp s_prev s x,
    c < 2 -> s_prev < R -> s < R -> s <> s_prev -> In x (ppr_stage_slots rp s) ->
    rs_wgmma_queue (es_roles st c) = [grp] ->
    rs_wgmma_pending_smem (es_roles st c) = [] ->
    (forall y, In y (wg_smem_slots grp) -> In y (ppr_stage_slots rp s_prev)) ->
    (forall r, r < 2 -> r <> c -> rs_wgmma_queue (es_roles st r) = [] /\ rs_wgmma_pending_smem (es_roles st r) = []) ->
    owner_eq_wgmma pcrp st x OwnerNone.
  Proof.
    intros st c grp s_prev s x Hc Hsp Hs Hne Hx Hqc Hpsc Hsub Hoth.
    unfold owner_eq_wgmma; intros r Hr; cbn [pcr_n_cons pp_as_pc_rp] in Hr.
    destruct (Nat.eq_dec r c) as [->|Hrne].
    - unfold wgq_of; rewrite Hqc, Hpsc; cbn [map concat app]; rewrite !app_nil_r.
      apply occ_zero_notin; intro Hin; eapply (ppr_Hslots_disj rp Hwf s s_prev x Hs Hsp Hne Hx); apply Hsub; exact Hin.
    - destruct (Hoth r Hr Hrne) as [H1 H2]; unfold wgq_of; rewrite H1, H2; reflexivity.
  Qed.

  (** *** 5h. Mid-tile invariant and chunk-loop schedule *)

  Definition pp_mid_inv (turn ck : nat) (st : epoch_state) (ks : kstate) (p : role_progs) : Prop :=
    let c := turn mod 2 in
    let prev_c := 1 - c in
    let t := turn / 2 in
    let t0 := (turn + 1) / 2 in
    let t1 := turn / 2 in
    let base_g := turn * C in
    let g := base_g + ck in
    let s_prev := (g - 1) mod R in
    let q_prev := rev_of R g s_prev in
    let m_last := pp_ping_of prev_c in
    let m_own := pp_ping_of c in
    let ph_last := if prev_c =? 0 then t0 else t1 in
    let ph_own := if c =? 0 then t0 else t1 in
    turn < 2 * T /\ 1 <= ck /\ ck <= C /\
    es_n_roles st = 3 /\ es_n_slots st = ppr_n_slots rp /\
    es_role_threads st = pp_threads /\ es_unfenced st = [] /\
    es_bars st 0 = Some (pp_all_roles, pp_total_threads) /\
    (forall r, 3 <= r -> p r = []) /\
    p pp_prod = pp_prod_from g ++ pp_role_tail rp P pp_prod /\
    p c = flat_map (fun k => pp_cons_chunk_acts rp c (base_g + k) (negb (k =? 0)) (ppt_chunks (pp_tile P c t) k)) (seq ck (C - ck)) ++
          [ActWgmmaWait c 0;
           ActMbarArrive c (pp_mempty R ((base_g + C - 1) mod R)) 1 false;
           ActMbarArrive c m_own 1 false] ++
          ppt_epi (pp_tile P c t) ++ pp_cons_tiles_from c (S t) ++ pp_role_tail rp P c /\
    p prev_c = pp_cons_tiles_from prev_c (if prev_c =? 0 then t0 else t1) ++ pp_role_tail rp P prev_c /\
    (forall r, r < 3 -> r <> c ->
      rs_wgmma_queue (es_roles st r) = [] /\ rs_wgmma_pending_smem (es_roles st r) = [] /\ rs_wgmma_pending_regs (es_roles st r) = []) /\
    (forall r, r < 3 -> pp_mbar_known ks (kn_all ks r) /\ pp_mbar_known ks (kn_lead ks r)) /\
    (forall r f, count_of (kn_all ks r) f <= count_of (kn_lead ks r) f) /\
    ks_bounded st ks /\
    pp_lock_ping_inv st ks (pp_mping0 R) t0 /\
    pp_lock_ping_inv st ks (pp_mping1 R) t1 /\
    (forall m, (forall s, s < R -> m <> pp_mfull s /\ m <> pp_mempty R s) ->
      m <> pp_mping0 R -> m <> pp_mping1 R -> es_mbars st m = None) /\
    ph_last <= count_of (kn_all ks c) (FPhase m_last) /\
    ph_own <= count_of (kn_all ks c) (FPhase m_own) /\
    ph_own <= count_of (kn_all ks prev_c) (FPhase m_own) /\
    (forall s, s < R -> rev_of R g s <= count_of (kn_all ks c) (FPhase (pp_mfull s))) /\
    q_prev - 1 <= count_of (kn_all ks c) (FPhase (pp_mempty R s_prev)) /\
    q_prev - 1 <= count_of (kn_lead ks pp_prod) (FPhase (pp_mempty R s_prev)) /\
    (forall s', s' < R -> s' <> s_prev -> pp_lock_stage_inv st ks g s') /\
    (exists grp env_ep mbf mbe,
      rs_wgmma_queue (es_roles st c) = [grp] /\
      rs_wgmma_pending_smem (es_roles st c) = [] /\
      rs_wgmma_pending_regs (es_roles st c) = [] /\
      (forall x, In x (wg_smem_slots grp) -> In x (ppr_stage_slots rp s_prev)) /\
      (forall rg, In rg (wg_regs grp) -> In rg AR) /\
      env_ep <= rs_vc (es_roles st c) pp_env_role /\
      env_ep <= rs_vc (es_roles st pp_env_role) pp_env_role /\
      find (fun e => fst e =? env_ep) (kn_env ks) = Some (env_ep, (pp_mfull s_prev, q_prev)) /\
      es_mbars st (pp_mfull s_prev) = Some mbf /\
      mb_init_arrivals mbf = 1 /\ mb_init_role mbf = pp_prod /\ mb_fenced_init mbf = true /\
      (forall r, r < 3 -> mb_init_vc mbf pp_prod <= rs_vc (es_roles st r) pp_prod) /\
      mb_phase mbf = q_prev /\ mb_arrived mbf = 0 /\ mb_pending_tx mbf = 0 /\
      mb_issued_tmas mbf = 0 /\ mb_completed_tmas mbf = 0 /\ mb_phase_slots mbf = [] /\
      es_mbars st (pp_mempty R s_prev) = Some mbe /\
      mb_init_arrivals mbe = 128 /\ mb_init_role mbe = pp_prod /\ mb_fenced_init mbe = true /\
      (forall r, r < 3 -> mb_init_vc mbe pp_prod <= rs_vc (es_roles st r) pp_prod) /\
      mb_phase mbe = q_prev - 1 /\ mb_arrived mbe = 0 /\ mb_pending_tx mbe = 0 /\
      mb_issued_tmas mbe = 0 /\ mb_completed_tmas mbe = 0 /\ mb_phase_slots mbe = [] /\
      (forall x, In x (ppr_stage_slots rp s_prev) ->
        sl_writer (es_slots st x) = Some (pp_env_role, env_ep) /\
        sl_readers (es_slots st x) = [] /\
        sl_proxy (es_slots st x) = VisBoth /\
        owner_eq_wgmma pcrp st x (sl_owner (es_slots st x)) /\
        kn_rf ks x = [])).

  Lemma pp_ksched_mid_step : forall turn ck st ks p,
    ck < C -> pp_mid_inv turn ck st ks p ->
    exists tr st' ks' p',
      pp_ksched st ks p tr st' ks' p' /\ pp_mid_inv turn (S ck) st' ks' p'.
  Proof.
    intros turn ck st ks p Hck_lt Hmid.
    unfold pp_mid_inv in Hmid; cbv zeta in Hmid.
    set (c := turn mod 2) in *; set (prev_c := 1 - c) in *; set (t := turn / 2) in *;
    set (t0 := (turn + 1) / 2) in *; set (t1 := turn / 2) in *;
    set (base_g := turn * C) in *; set (g := base_g + ck) in *;
    set (s_prev := (g - 1) mod R) in *; set (q_prev := rev_of R g s_prev) in *;
    set (m_last := pp_ping_of prev_c) in *; set (m_own := pp_ping_of c) in *;
    set (ph_last := if prev_c =? 0 then t0 else t1) in *;
    set (ph_own := if c =? 0 then t0 else t1) in *.
    destruct Hmid as (Hturn & Hck1 & Hckle & Hnr & Hns & Hth & Huf & Hbr0 & Hp_hi & Hpp & Hpc & Hp_prev &
      Hq_oth & Hmk & Hall_ld & Hbd & Hpi0 & Hpi1 & Hmb_none & Hkn_last & Hkn_own & Hkn_prev_own &
      Hkn_full & Hkn_ep & Hpl_ep & Hstgs &
      (grp_p & env_p & mbf_p & mbe_p & Hqc & Hpsc & Hprc & Hgrp_sub & Hgrp_ar & Hvc_ep & Heep_le & Henv_p &
       Emfp & Iafp & Irfp & Ifnfp & Ivcfp & Phfp & Arfp & Ptfp & Isfp & Cmfp & Slfp &
       Emep & Iaep & Irep & Ifnep & Ivcep & Phep & Arep & Ptep & Isep & Cmep & Slep & Hsl_sp)).
    assert (Hc : c < 2) by (unfold c; apply Nat.mod_upper_bound; lia).
    assert (Hprev_c : prev_c < 2 /\ prev_c <> c) by (unfold prev_c; lia).
    assert (Ht : t < T) by (unfold t; apply Nat.Div0.div_lt_upper_bound; lia).
    assert (Hturn_eq : 2 * t + c = turn) by (unfold t, c; pose proof (Nat.div_mod turn 2 ltac:(lia)); lia).
    assert (Hg_lt : g < N).
    { unfold g, base_g, N, pp_total_chunks; fold T C.
      assert (H1 : turn * C + ck < (turn + 1) * C) by nia.
      assert (H2 : (turn + 1) * C <= 2 * T * C) by nia; lia. }
    set (s := g mod R); set (q := rev_of R g s).
    assert (Hs : s < R) by (unfold s; apply Nat.mod_upper_bound; lia).
    assert (Hsp : s_prev < R) by (unfold s_prev; apply Nat.mod_upper_bound; lia).
    assert (Hs_ne : s <> s_prev).
    { unfold s, s_prev.
      assert (Hg_pos : 1 <= g) by (unfold g; lia).
      destruct g as [|g']; [lia|]; replace (S g' - 1) with g' by lia.
      intro E; pose proof (Nat.div_mod (S g') R ltac:(lia)) as D1;
      pose proof (Nat.div_mod g' R ltac:(lia)) as D2;
      rewrite E in D1.
      assert (Hdiv : (S g' / R - g' / R) * R = 1) by nia.
      destruct (S g' / R - g' / R) as [|[|k]]; nia. }
    assert (Hqp_pos : 1 <= q_prev) by (unfold q_prev, s_prev; rewrite rev_of_prev; [lia | exact HR | unfold g; lia]).
    (* Unfold producer and consumer heads *)
    rewrite (pp_prod_from_unfold g Hg_lt), <- app_assoc in Hpp.
    assert (Hseq_split : seq ck (C - ck) = ck :: seq (S ck) (C - S ck))
      by (destruct (C - ck) as [|d] eqn:Ed; [lia | replace d with (C - S ck) by lia; reflexivity]).
    rewrite Hseq_split in Hpc; cbn [flat_map] in Hpc; rewrite <- !app_assoc in Hpc.
    replace (base_g + ck) with g in Hpc by reflexivity.
    replace (negb (ck =? 0)) with true in Hpc by (destruct ck; [lia | reflexivity]).
    unfold pp_cons_chunk_acts at 1 in Hpc; cbv zeta in Hpc; fold R in Hpc; fold s in Hpc.
    rewrite <- (rev_of_at R g HR) in Hpc; fold s q in Hpc.
    rewrite <- !app_assoc in Hpc; fold s_prev in Hpc.
    (* Step 1: Producer chunk g on stage s (idle because s <> s_prev!) *)
    destruct (pp_ksched_prod_chunk g st ks p (pp_prod_from (S g) ++ pp_role_tail rp P pp_prod) Hg_lt Hnr Hns Hth Huf Hpp
                (proj1 (Hq_oth pp_prod ltac:(unfold pp_prod; lia) ltac:(unfold pp_prod; lia)))
                (proj1 (proj2 (Hq_oth pp_prod ltac:(unfold pp_prod; lia) ltac:(unfold pp_prod; lia))))
                (proj2 (proj2 (Hq_oth pp_prod ltac:(unfold pp_prod; lia) ltac:(unfold pp_prod; lia))))
                (proj2 (Hmk pp_prod ltac:(unfold pp_prod; lia))) Hbd (Hstgs s Hs Hs_ne))
      as (tr1 & st1 & ks1 & p1 & mbf1 & cvc_f1 & env_ep1 & Hk1 & Hp1p & Hp1o & N1 & Ns1 & Th1 & Uf1 & Br1 & Sy1 &
          Ro1o & Vc1 & Q1p & Ps1p & Pr1p & Heep1 & Heep1_st1 & Mb1o & Emf1 & Iaf1 & Irf1 & Ifnf1 & Ivcf1 & Phf1 &
          Arf1 & Ptf1 & Isf1 & Cmf1 & Slf1 & Mcv1 & Henv_cvc1 & Sl1in & Sl1out & Hbd1 &
          Kal1 & Kf1 & Kpx1 & Kin1 & Krf1 & Kld1o & Kld1p & Hpe1 & Kdn1o & Hdn1f & Hdn1e & Henv1 & Henv1_pres).
    assert (Hro1_c : es_roles st1 c = es_roles st c) by (apply Ro1o; unfold pp_prod; lia).
    assert (Hro1_prev : es_roles st1 prev_c = es_roles st prev_c) by (apply Ro1o; unfold pp_prod; lia).
    (* Step 2: Consumer c chunk core on stage s *)
    pose proof Hpok as (_ & _ & _ & Hct_ok & _).
    destruct (Hct_ok c t Hc Ht) as (_ & _ & Hchk_ok).
    destruct (Hchk_ok ck ltac:(lia)) as (Hpre_ok & Hiss_ok & Hmid_ok).
    rewrite Hturn_eq in Hiss_ok; fold R AR base_g g s in Hpre_ok, Hiss_ok, Hmid_ok.
    assert (Hown_s1 : forall x, In x (ppr_stage_slots rp s) ->
      es_slots st1 x = mk_slot_record (Some (pp_env_role, env_ep1)) [] VisBoth OwnerNone /\
      owner_eq_wgmma pcrp st1 x OwnerNone).
    { intros x Hx; split; [apply Sl1in; exact Hx|].
      eapply pp_owner_none_when_other_stage with (c := c) (grp := grp_p) (s_prev := s_prev) (s := s);
        try assumption; try (rewrite Hro1_c; assumption).
      intros r Hr Hne; rewrite Ro1o by (unfold pp_prod; lia); destruct (Hq_oth r ltac:(lia) Hne) as (A & B & _); auto. }
    assert (Hg_2tc : (2 * t + c) * C + ck = g) by (unfold g, base_g; rewrite Hturn_eq; reflexivity).
    destruct (pp_ksched_cons_chunk_core c t ck (ppt_chunks (pp_tile P c t) ck) mbf1 cvc_f1 env_ep1 [grp_p] st1 ks1 p1
                ([ActWgmmaWait c 1; ActMbarArrive c (pp_mempty R s_prev) 1 false] ++
                 flat_map (fun k => pp_cons_chunk_acts rp c (base_g + k) (negb (k =? 0)) (ppt_chunks (pp_tile P c t) k)) (seq (S ck) (C - S ck)) ++
                 [ActWgmmaWait c 0; ActMbarArrive c (pp_mempty R ((base_g + C - 1) mod R)) 1 false; ActMbarArrive c m_own 1 false] ++
                 ppt_epi (pp_tile P c t) ++ pp_cons_tiles_from c (S t) ++ pp_role_tail rp P c)
                Hc Ht Hck_lt N1 Ns1 Th1 Uf1 Hpre_ok
                ltac:(rewrite Hg_2tc; exact Hiss_ok) Hmid_ok
                ltac:(rewrite Hp1o by (unfold pp_prod; lia); rewrite Hg_2tc; exact Hpc)
                ltac:(rewrite Hro1_c; exact Hqc) ltac:(lia)
                ltac:(intros g0 [<-|[]]; exact Hgrp_ar)
                ltac:(rewrite Hro1_c; exact Hpsc) ltac:(rewrite Hro1_c; exact Hprc)
                ltac:(intros r Hr Hne; destruct (Nat.eq_dec r pp_prod) as [->|Hpne]; [auto | rewrite (Ro1o r Hr Hpne); apply Hq_oth; assumption])
                ltac:(rewrite Hg_2tc; exact Emf1) Iaf1 Irf1 Ifnf1 Ivcf1
                ltac:(rewrite Hg_2tc; exact Phf1) ltac:(rewrite Hg_2tc; exact Mcv1) Henv_cvc1
                ltac:(rewrite Hg_2tc; exact Hown_s1) ltac:(rewrite Hg_2tc; exact Henv1)
                ltac:(eapply pp_mbar_known_mono_ks with (ks1 := ks) (k1 := kn_all ks c); [exact Kin1 | intros f; rewrite Kal1; lia | exact (proj1 (Hmk c ltac:(lia)))])
                ltac:(intros r f; rewrite Kal1; destruct (Nat.eq_dec r pp_prod) as [->|Hpne];
                      [eapply Nat.le_trans; [apply Hall_ld | apply Kld1p] | rewrite Kld1o by exact Hpne; apply Hall_ld])
                ltac:(rewrite Kal1, Hg_2tc; apply Hkn_full; exact Hs)
                ltac:(rewrite Hg_2tc; exact Hdn1f) ltac:(rewrite Hg_2tc; exact Hdn1e) Hbd1)
      as (tr2 & st2 & ks2 & p2 & grp_cur & Hk2 & Hp2c & Hp2o & N2 & Ns2 & Th2 & Uf2 & Mb2 & Br2 & Sy2 &
          Ro2o & Vc2 & Hvc_ep1 & Hqc2 & Hpsc2 & Hprc2 & Hgrp_cur_sub & Hgrp_cur_ar & Sl2in & Sl2out &
          Hbd2 & Kal2o & Kal2c & Kld2c & Hall_ld2 & Hkn2_f & Hkn2_e & Kf2 & Kdn2 & Kev2 & Kpx2 & Kin2 & Krf2).
    rewrite Hg_2tc in Hgrp_cur_sub, Sl2in, Sl2out, Hkn2_f, Hkn2_e.
    (* Step 3: Retire previous stage s_prev (keep = 1) *)
    assert (Hsp_in_st2 : forall x, In x (ppr_stage_slots rp s_prev) ->
      sl_writer (es_slots st2 x) = Some (pp_env_role, env_p) /\
      sl_readers (es_slots st2 x) = [] /\
      sl_proxy (es_slots st2 x) = VisBoth /\
      owner_eq_wgmma pcrp st2 x (sl_owner (es_slots st2 x)) /\
      kn_rf ks2 x = []).
    { intros x Hx.
      assert (Hnx : ~ In x (ppr_stage_slots rp s))
        by (intro Hin; eapply (ppr_Hslots_disj rp Hwf s s_prev x Hs Hsp Hs_ne Hin Hx)).
      destruct (Hsl_sp x Hx) as (W0 & Rd0 & Pr0 & Ow0 & Rf0).
      rewrite Sl2out by exact Hnx; rewrite Sl1out by exact Hnx; rewrite Krf2, Krf1.
      repeat (match goal with |- _ /\ _ => split end); try assumption.
      eapply owner_eq_wgmma_ext; [|exact Ow0].
      intros r Hr; unfold pcrp in Hr; cbn [pcr_n_cons pp_as_pc_rp] in Hr.
      destruct (Nat.eq_dec r c) as [->|Hrne].
      - unfold wgq_of; rewrite Hqc2, Hpsc2, Hqc, Hpsc; cbn [map concat app]; rewrite !app_nil_r, !occ_app.
        assert (H0 : occ (wg_smem_slots grp_cur) x = 0)
          by (apply occ_zero_notin; intro Hin; apply Hnx, Hgrp_cur_sub; exact Hin); lia.
      - rewrite Ro2o by exact Hrne; rewrite (Ro1o r ltac:(lia) ltac:(unfold pp_prod; lia)); reflexivity. }
    assert (Henv_p2 : find (fun e => fst e =? env_p) (kn_env ks2) = Some (env_p, (pp_mfull s_prev, q_prev)))
      by (rewrite Kev2; apply Henv1_pres; [exact Heep_le | exact Henv_p]).
    assert (Hmk2 : forall r, r < 3 -> pp_mbar_known ks2 (kn_all ks2 r) /\ pp_mbar_known ks2 (kn_lead ks2 r)).
    { intros r Hr; destruct (Nat.eq_dec r c) as [->|Hrne].
      - split; [eapply pp_mbar_known_mono_ks with (ks1 := ks) (k1 := kn_all ks c); [rewrite Kin2, Kin1; reflexivity | intros f; rewrite <- Kal1; apply Kal2c | exact (proj1 (Hmk c ltac:(lia)))]
               |eapply pp_mbar_known_mono_ks with (ks1 := ks) (k1 := kn_lead ks c); [rewrite Kin2, Kin1; reflexivity | intros f; rewrite <- (Kld1o c ltac:(unfold pp_prod; lia)); apply Kld2c | exact (proj2 (Hmk c ltac:(lia)))]].
      - destruct (Kal2o r Hrne) as [Ea El]; rewrite Ea, El, Kal1;
          destruct (Nat.eq_dec r pp_prod) as [->|Hpne];
          [split; [eapply pp_mbar_known_mono_ks with (ks1 := ks) (k1 := kn_all ks pp_prod); [rewrite Kin2, Kin1; reflexivity | intros; lia | exact (proj1 (Hmk pp_prod Hr))]
                  |eapply pp_mbar_known_mono_ks with (ks1 := ks) (k1 := kn_lead ks pp_prod); [rewrite Kin2, Kin1; reflexivity | exact Kld1p | exact (proj2 (Hmk pp_prod Hr))]]
          |rewrite Kld1o by exact Hpne; split; [eapply pp_mbar_known_mono_ks with (ks1 := ks) (k1 := kn_all ks r); [rewrite Kin2, Kin1; reflexivity | intros; lia | exact (proj1 (Hmk r Hr))]
                                               |eapply pp_mbar_known_mono_ks with (ks1 := ks) (k1 := kn_lead ks r); [rewrite Kin2, Kin1; reflexivity | intros; lia | exact (proj2 (Hmk r Hr))]]]. }
    destruct (pp_ksched_cons_retire_stage c s_prev q_prev 1 grp_p [grp_cur] env_p st2 ks2 p2 _
                Hc Hsp Hqp_pos
                ltac:(right; split; [reflexivity | exists grp_cur; split; [reflexivity | intros x Hx Hxin; eapply (ppr_Hslots_disj rp Hwf s s_prev x Hs Hsp Hs_ne (Hgrp_cur_sub x Hx) Hxin)]])
                N2 Ns2 Th2 Uf2 Hp2c Hqc2 Hpsc2 Hprc2
                ltac:(intros r Hr Hne; rewrite Ro2o by exact Hne; destruct (Nat.eq_dec r pp_prod) as [->|Hpne]; [auto | rewrite (Ro1o r Hr Hpne); apply Hq_oth; assumption])
                Hgrp_sub Hsp_in_st2
                ltac:(eapply Nat.le_trans; [exact Hvc_ep | rewrite <- Hro1_c; apply Vc2; lia])
                ltac:(rewrite Ro2o by (unfold pp_env_role; lia); rewrite Heep1_st1, Heep1; lia)
                Henv_p2
                ltac:(intros m ->; exists mbf_p; rewrite Mb2, Mb1o by (unfold pp_mfull; fold s; lia);
                      repeat (match goal with |- _ /\ _ => split end); try assumption;
                      intros r Hr; eapply Nat.le_trans; [exact (Ivcfp r Hr) | eapply Nat.le_trans; [apply Vc1; exact Hr | apply Vc2; exact Hr]])
                ltac:(exists mbe_p; rewrite Mb2, Mb1o by (unfold pp_mfull, pp_mempty; fold s; lia);
                      repeat (match goal with |- _ /\ _ => split end); try assumption;
                      intros r Hr; eapply Nat.le_trans; [exact (Ivcep r Hr) | eapply Nat.le_trans; [apply Vc1; exact Hr | apply Vc2; exact Hr]])
                (proj1 (Hmk2 c ltac:(lia))) (Hall_ld2 c)
                ltac:(eapply Nat.le_trans; [apply Hkn_full; exact Hsp | rewrite <- Kal1; apply Kal2c])
                ltac:(eapply Nat.le_trans; [exact Hkn_ep | rewrite <- Kal1; apply Kal2c])
                ltac:(destruct (Kal2o pp_prod ltac:(unfold pp_prod; lia)) as [_ ->]; eapply Nat.le_trans; [exact Hpl_ep | apply Kld1p])
                Hbd2)
      as (tr3 & st3 & ks3 & p3 & Hk3 & Hp3c & Hp3o & N3 & Ns3 & Th3 & Uf3 & Br3 & Sy3 &
          Ro3o & Henv3_le & Vc3 & Hqc3 & Hpsc3 & Hprc3 & Mb3o & Sl3o & Hbd3 &
          Kal3 & Kld3 & Kf3 & Kpx3 & Kin3 & Krf3 & Kdn3o & Henv3_pres & Hstg_sp3).
    (* Assemble pp_mid_inv turn (S ck) st3 ks3 p3! *)
    exists (tr1 ++ tr2 ++ tr3), st3, ks3, p3.
    split; [eapply pp_ksched_trans; [exact Hk1 | eapply pp_ksched_trans; [exact Hk2 | exact Hk3]]|].
    unfold pp_mid_inv; cbv zeta; fold c prev_c t t0 t1 base_g m_last m_own ph_last ph_own.
    replace (base_g + S ck) with (S g) by (unfold g; lia).
    replace (S g - 1) with g by lia; fold s.
    assert (Hrev_s_eq : rev_of R (S g) s = S q)
      by (unfold q; rewrite rev_of_succ by assumption; fold s; rewrite Nat.eqb_refl; reflexivity).
    assert (Hvc_03 : forall r x, r < 3 -> rs_vc (es_roles st r) x <= rs_vc (es_roles st3 r) x)
      by (intros r x Hr; eapply Nat.le_trans; [apply Vc1; exact Hr | eapply Nat.le_trans; [apply Vc2; exact Hr | apply Vc3; exact Hr]]).
    assert (Henv_03 : rs_vc (es_roles st pp_env_role) pp_env_role <= rs_vc (es_roles st3 pp_env_role) pp_env_role).
    { eapply Nat.le_trans; [|exact Henv3_le]; rewrite Ro2o by (unfold pp_env_role; lia); rewrite Heep1_st1, Heep1; lia. }
    repeat (match goal with |- _ /\ _ => split end).
    - exact Hturn.
    - lia.
    - lia.
    - exact N3.
    - exact Ns3.
    - exact Th3.
    - exact Uf3.
    - congruence.
    - intros r Hr; rewrite Hp3o by lia; rewrite Hp2o by lia; rewrite Hp1o by (unfold pp_prod; lia); apply Hp_hi; exact Hr.
    - rewrite Hp3o by (unfold pp_prod; lia); rewrite Hp2o by (unfold pp_prod; lia); exact Hp1p.
    - exact Hp3c.
    - rewrite Hp3o by (destruct Hprev_c; assumption); rewrite Hp2o by (destruct Hprev_c; assumption);
        rewrite Hp1o by (unfold pp_prod; lia); exact Hp_prev.
    - intros r Hr Hne; rewrite (Ro3o r Hr Hne), Ro2o by exact Hne;
        destruct (Nat.eq_dec r pp_prod) as [->|Hpne]; [auto | rewrite (Ro1o r Hr Hpne); apply Hq_oth; assumption].
    - intros r Hr; rewrite Kal3, Kld3; split;
        [eapply pp_mbar_known_mono_ks with (ks1 := ks2) (k1 := kn_all ks2 r); [exact Kin3 | intros; lia | exact (proj1 (Hmk2 r Hr))]
        |eapply pp_mbar_known_mono_ks with (ks1 := ks2) (k1 := kn_lead ks2 r); [exact Kin3 | intros; lia | exact (proj2 (Hmk2 r Hr))]].
    - intros r f; rewrite Kal3, Kld3; apply Hall_ld2.
    - exact Hbd3.
    - eapply pp_ping_inv_preserve; [|intros r Hr; apply Hvc_03; exact Hr | exact Hpi0].
      rewrite Mb3o by (unfold pp_mping0, pp_mempty; lia); rewrite Mb2, Mb1o by (unfold pp_mping0, pp_mfull; lia); reflexivity.
    - eapply pp_ping_inv_preserve; [|intros r Hr; apply Hvc_03; exact Hr | exact Hpi1].
      rewrite Mb3o by (unfold pp_mping1, pp_mempty; lia); rewrite Mb2, Mb1o by (unfold pp_mping1, pp_mfull; lia); reflexivity.
    - intros m H1 H2 H3; rewrite Mb3o by (apply (proj2 (H1 s_prev Hsp)));
        rewrite Mb2, Mb1o by (apply (proj1 (H1 s Hs))); apply Hmb_none; assumption.
    - rewrite Kal3; eapply Nat.le_trans; [exact Hkn_last | rewrite <- Kal1; apply Kal2c].
    - rewrite Kal3; eapply Nat.le_trans; [exact Hkn_own | rewrite <- Kal1; apply Kal2c].
    - rewrite Kal3, (proj1 (Kal2o prev_c (proj2 Hprev_c))), Kal1; exact Hkn_prev_own.
    - intros s0 Hs0; rewrite Kal3, rev_of_succ by assumption; fold s; destruct (Nat.eqb_spec s0 s) as [->|Hne];
        [exact Hkn2_f | eapply Nat.le_trans; [apply Hkn_full; exact Hs0 | rewrite <- Kal1; apply Kal2c]].
    - rewrite Kal3, Hrev_s_eq; replace (S q - 1) with q by lia; exact Hkn2_e.
    - rewrite Kld3, (proj2 (Kal2o pp_prod ltac:(unfold pp_prod; lia))), Hrev_s_eq; replace (S q - 1) with q by lia; exact Hpe1.
    - intros s' Hs' Hne_s. destruct (Nat.eq_dec s' s_prev) as [->|Hne_sp].
      + apply Hstg_sp3; rewrite rev_of_succ by assumption; fold s; rewrite (proj2 (Nat.eqb_neq s_prev s) (not_eq_sym Hs_ne)); reflexivity.
      + eapply pp_stage_inv_preserve with (st1 := st) (ks1 := ks) (g1 := g); try (apply Hstgs; assumption).
        * rewrite rev_of_succ by assumption; fold s; rewrite (proj2 (Nat.eqb_neq s' s) Hne_s); reflexivity.
        * rewrite Mb3o by (unfold pp_mfull, pp_mempty; lia); rewrite Mb2, Mb1o by (unfold pp_mfull; lia); reflexivity.
        * rewrite Mb3o by (unfold pp_mempty; lia); rewrite Mb2, Mb1o by (unfold pp_mfull, pp_mempty; lia); reflexivity.
        * intros r Hr; apply Hvc_03; exact Hr.
        * exact Henv_03.
        * intros x Hx; rewrite Sl3o by (intro Hin; eapply (ppr_Hslots_disj rp Hwf s' s_prev x Hs' Hsp Hne_sp Hx Hin));
            rewrite Sl2out by (intro Hin; eapply (ppr_Hslots_disj rp Hwf s' s x Hs' Hs Hne_s Hx Hin));
            apply Sl1out; intro Hin; eapply (ppr_Hslots_disj rp Hwf s' s x Hs' Hs Hne_s Hx Hin).
        * rewrite Kld3, (proj2 (Kal2o pp_prod ltac:(unfold pp_prod; lia))); apply Kld1p.
        * rewrite Kdn3o by (unfold pp_mempty; lia); rewrite Kdn2, Kdn1o by (unfold pp_mfull, pp_mempty; lia); reflexivity.
        * intros x _; rewrite Krf3, Krf2, Krf1; reflexivity.
        * intros e0 m0 ph0 He0 Hf; apply Henv3_pres;
            [rewrite Ro2o by (unfold pp_env_role; lia); rewrite Heep1_st1, Heep1; lia
            |rewrite Kev2; apply Henv1_pres; [exact He0 | exact Hf]].
    - destruct (Hstgs s Hs Hs_ne) as (mbf_s & mbe_s & _ & Eme_s & _ & Iae_s & _ & Ire_s & _ & Ifne_s & Ivc_s & _ & Phe_s & _ & _ & _ & _ & _ & Are_s & Pte_s & Ise_s & Cme_s & Sle_s & _ & _ & Hsl0_s).
      exists grp_cur, env_ep1, mbf1, mbe_s; repeat (match goal with |- _ /\ _ => split end);
        try assumption; try reflexivity.
      + eapply Nat.le_trans; [exact Hvc_ep1 | apply Vc3; lia].
      + eapply Nat.le_trans; [|exact Henv3_le]; rewrite Ro2o by (unfold pp_env_role; lia); rewrite Heep1_st1; lia.
      + rewrite Hrev_s_eq; apply Henv3_pres; [rewrite Ro2o by (unfold pp_env_role; lia); rewrite Heep1_st1; lia | rewrite Kev2; exact Henv1].
      + rewrite Mb3o by (unfold pp_mfull, pp_mempty; lia); rewrite Mb2; exact Emf1.
      + intros r Hr; eapply Nat.le_trans; [exact (Ivcf1 r Hr) | eapply Nat.le_trans; [apply Vc2; exact Hr | apply Vc3; exact Hr]].
      + rewrite Hrev_s_eq; exact Phf1.
      + rewrite Mb3o by (unfold pp_mempty; lia); rewrite Mb2, Mb1o by (unfold pp_mfull, pp_mempty; lia); exact Eme_s.
      + intros r Hr; eapply Nat.le_trans; [exact (proj2 (Ivc_s r Hr)) | apply Hvc_03; exact Hr].
      + rewrite Hrev_s_eq; replace (S q - 1) with q by lia; exact Phe_s.
      + intros x Hx.
        assert (Hnxp : ~ In x (ppr_stage_slots rp s_prev))
          by (intro Hin; eapply (ppr_Hslots_disj rp Hwf s s_prev x Hs Hsp Hs_ne Hx Hin)).
        destruct (Sl2in x Hx) as (W2 & Rd2 & Pr2 & Ow2).
        rewrite Sl3o by exact Hnxp; rewrite Krf3, Krf2, Krf1.
        repeat (match goal with |- _ /\ _ => split end); try assumption.
        * eapply owner_eq_wgmma_ext; [|exact Ow2].
          intros r Hr; unfold pcrp in Hr; cbn [pcr_n_cons pp_as_pc_rp] in Hr.
          destruct (Nat.eq_dec r c) as [->|Hrne].
          -- unfold wgq_of; rewrite Hqc3, Hpsc3, Hqc2, Hpsc2; cbn [map concat app]; rewrite !app_nil_r, !occ_app.
             assert (H0 : occ (wg_smem_slots grp_p) x = 0)
               by (apply occ_zero_notin; intro Hin; apply Hnxp, Hgrp_sub; exact Hin); lia.
          -- rewrite (Ro3o r ltac:(lia) Hrne); reflexivity.
        * exact (proj1 (proj2 (Hsl0_s x Hx))).
  Qed.

  Lemma pp_ksched_mid_loop : forall turn ck st ks p,
    pp_mid_inv turn ck st ks p ->
    exists tr st' ks' p',
      pp_ksched st ks p tr st' ks' p' /\ pp_mid_inv turn C st' ks' p'.
  Proof.
    intros turn ck; remember (C - ck) as rem eqn:Erem; revert ck Erem.
    induction rem as [|rem IH]; intros ck Erem st ks p Hmid.
    - assert (Hck : ck = C) by (destruct Hmid as (_ & _ & Hle & _); lia); subst ck;
        exists [], st, ks, p; split; [constructor | exact Hmid].
    - assert (Hck_lt : ck < C) by lia.
      destruct (pp_ksched_mid_step turn ck st ks p Hck_lt Hmid) as (tr1 & st1 & ks1 & p1 & Hk1 & Hmid1).
      destruct (IH (S ck) ltac:(lia) st1 ks1 p1 Hmid1) as (tr2 & st2 & ks2 & p2 & Hk2 & Hmid2).
      exists (tr1 ++ tr2), st2, ks2, p2; split; [eapply pp_ksched_trans; [exact Hk1 | exact Hk2] | exact Hmid2].
  Qed.

  (** *** 5i. Turn start, turn end, full loop, tail, and [pp_program_phased] *)

  Lemma pp_ksched_turn_start : forall turn st ks p,
    turn < 2 * T -> pp_turn_inv turn st ks p ->
    exists tr st' ks' p',
      pp_ksched st ks p tr st' ks' p' /\ pp_mid_inv turn 1 st' ks' p'.
  Proof.
    intros turn st ks p Hturn Hinv.
    unfold pp_turn_inv in Hinv; cbv zeta in Hinv.
    set (t0 := (turn + 1) / 2) in *; set (t1 := turn / 2) in *;
    set (c := turn mod 2) in *; set (prev_c := 1 - c) in *;
    set (m_last := pp_ping_of prev_c) in *; set (m_own := pp_ping_of c) in *;
    set (ph_last := if prev_c =? 0 then t0 else t1) in *;
    set (ph_own := if c =? 0 then t0 else t1) in *.
    destruct Hinv as (_ & Hnr & Hns & Hth & Huf & Hbr0 & Hp_hi & Hpp & Hp0 & Hp1 & Hq0 & Hmk & Hall_ld &
      Hbd & Hpi0 & Hpi1 & Hmb_none & Hkn_ping & Hstgs).
    set (t := turn / 2).
    assert (Hc : c < 2) by (unfold c; apply Nat.mod_upper_bound; lia).
    assert (Hprev_c : prev_c < 2 /\ prev_c <> c) by (unfold prev_c; lia).
    assert (Ht : t < T) by (unfold t; apply Nat.Div0.div_lt_upper_bound; lia).
    assert (Hturn_eq : 2 * t + c = turn) by (unfold t, c; pose proof (Nat.div_mod turn 2 ltac:(lia)); lia).
    assert (Ht_c : (if c =? 0 then t0 else t1) = t).
    { unfold t, t0, t1, c; destruct (Nat.eqb_spec (turn mod 2) 0) as [H0|H1]; [|reflexivity].
      pose proof (Nat.div_mod turn 2 ltac:(lia)); symmetry; apply Nat.div_unique with (r := 1); lia. }
    assert (Hpc : p c = pp_cons_tiles_from c t ++ pp_role_tail rp P c).
    { destruct c as [|[|?]] eqn:Ec; [rewrite Hp0; replace t0 with t by (rewrite <- Ht_c; reflexivity); reflexivity | exact Hp1 | lia]. }
    assert (Hp_prev : p prev_c = pp_cons_tiles_from prev_c (if prev_c =? 0 then t0 else t1) ++ pp_role_tail rp P prev_c).
    { unfold prev_c; destruct c as [|[|?]] eqn:Ec; cbn [Nat.sub Nat.eqb]; [exact Hp1 | exact Hp0 | lia]. }
    set (base_g := turn * C).
    assert (Hbg_lt : base_g < N) by (unfold base_g, N, pp_total_chunks; fold T C; nia).
    set (s := base_g mod R); set (q := rev_of R base_g s).
    assert (Hs : s < R) by (unfold s; apply Nat.mod_upper_bound; lia).
    (* Unfold consumer tile head and producer chunk head *)
    rewrite (pp_cons_tiles_from_unfold c t Ht), <- app_assoc in Hpc.
    unfold pp_cons_tile_acts in Hpc; cbv zeta in Hpc; fold R C in Hpc.
    rewrite Hturn_eq in Hpc; fold base_g in Hpc.
    rewrite <- !app_assoc in Hpc.
    fold base_g in Hpp; rewrite (pp_prod_from_unfold base_g Hbg_lt), <- app_assoc in Hpp.
    pose proof Hpok as (_ & _ & _ & Hct_ok & _).
    destruct (Hct_ok c t Hc Ht) as (Hpre_tl & _ & Hchk_ok).
    destruct (Hchk_ok 0 ltac:(lia)) as (Hpre0 & Hiss0 & Hmid0).
    rewrite Hturn_eq in Hiss0; fold R C AR base_g in Hpre0, Hiss0, Hmid0.
    rewrite Nat.add_0_r in Hiss0; fold s in Hiss0.
    (* Step 1: ppt_pre *)
    destruct (pp_ksched_sc_list c (ppt_pre (pp_tile P c t)) st ks p _ Hnr Hth ltac:(lia) Hpre_tl Hpc)
      as (tr1 & st1 & p1 & Hk1 & Hp1c & Hp1o & N1 & Ns1 & Th1 & Sl1 & Mb1 & _ & Br1 & Sy1 & Uf1 & Roo1 & Ro1 & _).
    { intros rg _; unfold reg_in_flight; destruct (Hq0 c ltac:(lia)) as (A & _ & B); rewrite A, B; reflexivity. }
    assert (Hbd1 : ks_bounded st1 ks).
    { apply pp_ks_bounded_vc_mono with (st := st); [| |exact Hbd];
        [intros r; unfold own_epoch; destruct (Ro1 r) as [-> _]; lia | intros m; unfold phase_of; rewrite Mb1; lia]. }
    (* Step 2: optional ping wait (absent iff turn = 0) *)
    assert (Hwait_ping : exists tr2 st2 ks2 p2,
      pp_ksched st1 ks p1 tr2 st2 ks2 p2 /\
      p2 c = flat_map (fun ck => pp_cons_chunk_acts rp c (base_g + ck) (negb (ck =? 0)) (ppt_chunks (pp_tile P c t) ck)) (seq 0 C) ++
             [ActWgmmaWait c 0; ActMbarArrive c (pp_mempty R ((base_g + C - 1) mod R)) 1 false; ActMbarArrive c m_own 1 false] ++
             ppt_epi (pp_tile P c t) ++ pp_cons_tiles_from c (S t) ++ pp_role_tail rp P c /\
      (forall r, r <> c -> p2 r = p1 r) /\
      es_n_roles st2 = 3 /\ es_n_slots st2 = ppr_n_slots rp /\
      es_role_threads st2 = pp_threads /\ es_unfenced st2 = [] /\
      es_slots st2 = es_slots st /\ es_mbars st2 = es_mbars st /\
      es_bars st2 = es_bars st /\ es_syncs st2 = es_syncs st /\
      (forall r, r <> c -> es_roles st2 r = es_roles st1 r) /\
      (forall r x, r < 3 -> rs_vc (es_roles st r) x <= rs_vc (es_roles st2 r) x) /\
      (forall r, r < 3 -> rs_wgmma_queue (es_roles st2 r) = [] /\
                          rs_wgmma_pending_smem (es_roles st2 r) = [] /\
                          rs_wgmma_pending_regs (es_roles st2 r) = []) /\
      ks_bounded st2 ks2 /\
      (forall r, r <> c -> kn_all ks2 r = kn_all ks r /\ kn_lead ks2 r = kn_lead ks r) /\
      (forall f, count_of (kn_all ks c) f <= count_of (kn_all ks2 c) f) /\
      (forall f, count_of (kn_lead ks c) f <= count_of (kn_lead ks2 c) f) /\
      (forall r f, count_of (kn_all ks2 r) f <= count_of (kn_lead ks2 r) f) /\
      ph_last <= count_of (kn_all ks2 c) (FPhase m_last) /\
      ph_own <= count_of (kn_all ks2 c) (FPhase m_own) /\
      ph_own <= count_of (kn_all ks2 prev_c) (FPhase m_own) /\
      (forall s0, s0 < R -> rev_of R base_g s0 <= count_of (kn_all ks2 c) (FPhase (pp_mfull s0))) /\
      kn_fence ks2 = kn_fence ks /\ kn_done ks2 = kn_done ks /\
      kn_env ks2 = kn_env ks /\ kn_px ks2 = kn_px ks /\
      kn_init ks2 = kn_init ks /\ kn_rf ks2 = kn_rf ks).
    { destruct (Nat.eqb_spec turn 0) as [Hturn0|Hturn_pos].
      - (* turn = 0: c = 0, t = 0, no ping wait *)
        assert (Hc0 : c = 0) by (unfold c; rewrite Hturn0; reflexivity).
        assert (Ht0 : t = 0) by (unfold t; rewrite Hturn0; reflexivity).
        assert (Hbg0 : base_g = 0) by (unfold base_g; rewrite Hturn0; lia).
        assert (Hphl0 : ph_last = 0) by (unfold ph_last, prev_c, t0, t1; rewrite Hc0, Hturn0; reflexivity).
        assert (Hpho0 : ph_own = 0) by (unfold ph_own, t0, t1; rewrite Hc0, Hturn0; reflexivity).
        rewrite Hc0, Ht0 in Hp1c; cbn [Nat.eqb Nat.ltb app] in Hp1c;
          replace (0 <? 0) with false in Hp1c by reflexivity; cbn [app] in Hp1c.
        exists [], st1, ks, p1; repeat (match goal with |- _ /\ _ => split end);
          try apply PPKSNil; try assumption; try reflexivity; try congruence; try (intros; split; reflexivity); try (intros; reflexivity); try lia.
        + rewrite Hc0, Ht0; unfold m_own, pp_ping_of; rewrite Hc0; exact Hp1c.
        + intros r x Hr; destruct (Ro1 r) as [-> _]; lia.
        + intros r Hr; destruct (Ro1 r) as (_ & -> & -> & ->); apply Hq0; exact Hr.
        + intros s0 Hs0; rewrite Hbg0, rev_of_0 by exact HR; lia.
      - (* turn > 0: ping wait on m_last at phase ph_last >= 1 *)
        destruct Hkn_ping as (Hkn_l & Hkn_po & Hdn_l & Hdn_o & Hdn_f).
        assert (Hphl_pos : 1 <= ph_last).
        { unfold ph_last, prev_c, t0, t1, c; destruct (Nat.eqb_spec (turn mod 2) 0) as [Hev|Hod].
          - rewrite Hev; cbn [Nat.sub Nat.eqb]; pose proof (Nat.div_mod turn 2 ltac:(lia)); lia.
          - assert (Hm1 : turn mod 2 = 1) by (pose proof (Nat.mod_upper_bound turn 2 ltac:(lia)); lia).
            rewrite Hm1; cbn [Nat.sub Nat.eqb];
            pose proof (Nat.div_mod (turn + 1) 2 ltac:(lia)); pose proof (Nat.mod_upper_bound (turn + 1) 2 ltac:(lia)); lia. }
        assert (Hpc_wait : p1 c = ActMbarTryWait c m_last (Nat.odd (ph_last - 1)) false ::
          flat_map (fun ck => pp_cons_chunk_acts rp c (base_g + ck) (negb (ck =? 0)) (ppt_chunks (pp_tile P c t) ck)) (seq 0 C) ++
          [ActWgmmaWait c 0; ActMbarArrive c (pp_mempty R ((base_g + C - 1) mod R)) 1 false; ActMbarArrive c m_own 1 false] ++
          ppt_epi (pp_tile P c t) ++ pp_cons_tiles_from c (S t) ++ pp_role_tail rp P c).
        { unfold m_last, m_own, pp_ping_of, ph_last, prev_c, t0, t1, t.
          destruct c as [|[|?]] eqn:Ec; [| |lia]; cbn [Nat.eqb Nat.sub] in *.
          - assert (Ht_pos : 0 < turn / 2) by (pose proof (Nat.div_mod turn 2 ltac:(lia)); unfold c in Ec; lia).
            unfold t in Hp1c; rewrite (proj2 (Nat.ltb_lt 0 (turn / 2)) Ht_pos) in Hp1c; cbn [app] in Hp1c; exact Hp1c.
          - assert (Hdiv_eq : (turn + 1) / 2 = S (turn / 2)).
            { pose proof (Nat.div_mod turn 2 ltac:(lia)); unfold c in Ec; symmetry; apply Nat.div_unique with (r := 0); lia. }
            unfold t in Hp1c; rewrite Hdiv_eq; replace (S (turn / 2) - 1) with (turn / 2) by lia; cbn [app] in Hp1c; exact Hp1c. }
        assert (Hpi_last : pp_lock_ping_inv st1 ks m_last ph_last).
        { eapply pp_ping_inv_preserve with (st1 := st) (ks1 := ks); [rewrite Mb1; reflexivity | intros r Hr; destruct (Ro1 r) as [-> _]; lia|].
          unfold m_last, ph_last, pp_ping_of; destruct (prev_c =? 0); [exact Hpi0 | exact Hpi1]. }
        assert (Hml_disj : m_last = pp_mping0 R \/ m_last = pp_mping1 R)
          by (unfold m_last, pp_ping_of; destruct (prev_c =? 0); auto).
        destruct (pp_ksched_ping_wait c m_last ph_last st1 ks p1 _ Hc Hphl_pos Hml_disj N1 ltac:(congruence) Th1 ltac:(congruence)
                    Hpc_wait Hpi_last (proj1 (Hmk c ltac:(lia))) Hall_ld Hkn_l Hbd1)
          as (tr2 & st2 & ks2 & p2 & Hk2 & Hp2c & Hp2o & N2 & Ns2 & Th2 & Uf2 & Sl2 & Mb2 & Br2 & Sy2 &
              Ro2o & Vc2 & Q2c & Ps2c & Pr2c & Hbd2 & Kal2o & Kal2c & Kld2c & Hdn2c & Hall_ld2 & Kf2 & Kdn2 & Kev2 & Kpx2 & Kin2 & Krf2).
        exists tr2, st2, ks2, p2; repeat (match goal with |- _ /\ _ => split end);
          try assumption; try congruence.
        + intros r x Hr; destruct (Ro1 r) as [<- _]; apply Vc2; exact Hr.
        + intros r Hr; destruct (Nat.eq_dec r c) as [->|Hrne];
            [rewrite Q2c, Ps2c, Pr2c; destruct (Ro1 c) as (_ & -> & -> & ->); apply Hq0; exact Hr
            |rewrite Ro2o by exact Hrne; destruct (Ro1 r) as (_ & -> & -> & ->); apply Hq0; exact Hr].
        + eapply Nat.le_trans; [exact Hdn_l | apply Hdn2c].
        + eapply Nat.le_trans; [exact Hdn_o | apply Hdn2c].
        + rewrite (proj1 (Kal2o prev_c (proj2 Hprev_c))); exact Hkn_po.
        + intros s0 Hs0; eapply Nat.le_trans; [apply Hdn_f; exact Hs0 | apply Hdn2c]. }
    destruct Hwait_ping as (tr2 & st2 & ks2 & p2 & Hk2 & Hp2c & Hp2o & N2 & Ns2 & Th2 & Uf2 & Sl2 & Mb2 & Br2 & Sy2 &
      Ro2o & Vc2 & Hq2 & Hbd2 & Kal2o & Kal2c & Kld2c & Hall_ld2 & Hkn2_last & Hkn2_own & Hkn2_prev & Hkn2_full &
      Kf2 & Kdn2 & Kev2 & Kpx2 & Kin2 & Krf2).
    assert (Hmk2 : forall r, r < 3 -> pp_mbar_known ks2 (kn_all ks2 r) /\ pp_mbar_known ks2 (kn_lead ks2 r)).
    { intros r Hr; destruct (Nat.eq_dec r c) as [->|Hrne].
      - split; [eapply pp_mbar_known_mono_ks with (ks1 := ks) (k1 := kn_all ks c); [exact Kin2 | exact Kal2c | exact (proj1 (Hmk c Hr))]
               |eapply pp_mbar_known_mono_ks with (ks1 := ks) (k1 := kn_lead ks c); [exact Kin2 | exact Kld2c | exact (proj2 (Hmk c Hr))]].
      - destruct (Kal2o r Hrne) as [Ea El]; rewrite Ea, El;
          split; [eapply pp_mbar_known_mono_ks with (ks1 := ks) (k1 := kn_all ks r); [exact Kin2 | intros; lia | exact (proj1 (Hmk r Hr))]
                 |eapply pp_mbar_known_mono_ks with (ks1 := ks) (k1 := kn_lead ks r); [exact Kin2 | intros; lia | exact (proj2 (Hmk r Hr))]]. }
    assert (Henv_st2 : rs_vc (es_roles st2 pp_env_role) pp_env_role = rs_vc (es_roles st pp_env_role) pp_env_role)
      by (rewrite Ro2o by (unfold pp_env_role; lia); rewrite Roo1 by (unfold pp_env_role; lia); reflexivity).
    assert (Hstgs2 : forall s0, s0 < R -> pp_lock_stage_inv st2 ks2 base_g s0).
    { intros s0 Hs0; eapply pp_stage_inv_preserve with (st1 := st) (ks1 := ks) (g1 := base_g); try (apply Hstgs; exact Hs0);
        try reflexivity; try congruence.
      - intros r Hr; apply Vc2; exact Hr.
      - rewrite Henv_st2; lia.
      - rewrite (proj2 (Kal2o pp_prod ltac:(unfold pp_prod; lia))); lia. }
    (* Step 3: Producer chunk base_g on stage s *)
    destruct (pp_ksched_prod_chunk base_g st2 ks2 p2 (pp_prod_from (S base_g) ++ pp_role_tail rp P pp_prod) Hbg_lt N2 Ns2 Th2 Uf2
                ltac:(rewrite Hp2o by (unfold pp_prod; lia); rewrite Hp1o by (unfold pp_prod; lia); exact Hpp)
                (proj1 (Hq2 pp_prod ltac:(unfold pp_prod; lia)))
                (proj1 (proj2 (Hq2 pp_prod ltac:(unfold pp_prod; lia))))
                (proj2 (proj2 (Hq2 pp_prod ltac:(unfold pp_prod; lia))))
                (proj2 (Hmk2 pp_prod ltac:(unfold pp_prod; lia))) Hbd2 (Hstgs2 s Hs))
      as (tr3 & st3 & ks3 & p3 & mbf3 & cvc_f3 & env_ep3 & Hk3 & Hp3p & Hp3o & N3 & Ns3 & Th3 & Uf3 & Br3 & Sy3 &
          Ro3o & Vc3 & Q3p & Ps3p & Pr3p & Heep3 & Heep3_st3 & Mb3o & Emf3 & Iaf3 & Irf3 & Ifnf3 & Ivcf3 & Phf3 &
          Arf3 & Ptf3 & Isf3 & Cmf3 & Slf3 & Mcv3 & Henv_cvc3 & Sl3in & Sl3out & Hbd3 &
          Kal3 & Kf3 & Kpx3 & Kin3 & Krf3 & Kld3o & Kld3p & Hpe3 & Kdn3o & Hdn3f & Hdn3e & Henv3 & Henv3_pres).
    (* Step 4: Consumer c chunk 0 core on stage s *)
    assert (Hseq0 : seq 0 C = 0 :: seq 1 (C - 1)) by (assert (He : C = S (C - 1)) by lia; rewrite He at 1; reflexivity).
    rewrite Hseq0 in Hp2c; cbn [flat_map Nat.add Nat.eqb negb] in Hp2c; rewrite <- !app_assoc in Hp2c.
    replace (base_g + 0) with base_g in Hp2c by lia.
    unfold pp_cons_chunk_acts at 1 in Hp2c; cbv zeta in Hp2c; fold R in Hp2c; fold s in Hp2c.
    rewrite <- (rev_of_at R base_g HR) in Hp2c; fold s q in Hp2c; rewrite <- !app_assoc in Hp2c; cbn [app] in Hp2c.
    assert (Hbg_2tc : (2 * t + c) * C + 0 = base_g) by (unfold base_g; rewrite Hturn_eq; lia).
    assert (Hown_s3 : forall x, In x (ppr_stage_slots rp s) ->
      es_slots st3 x = mk_slot_record (Some (pp_env_role, env_ep3)) [] VisBoth OwnerNone /\
      owner_eq_wgmma pcrp st3 x OwnerNone).
    { intros x Hx; split; [apply Sl3in; exact Hx|].
      apply pp_owner_none_when_empty; intros r Hr; rewrite Ro3o by (unfold pp_prod; lia);
        destruct (Hq2 r ltac:(lia)) as (A & B & _); auto. }
    destruct (pp_ksched_cons_chunk_core c t 0 (ppt_chunks (pp_tile P c t) 0) mbf3 cvc_f3 env_ep3 [] st3 ks3 p3
                (flat_map (fun k => pp_cons_chunk_acts rp c (base_g + k) (negb (k =? 0)) (ppt_chunks (pp_tile P c t) k)) (seq 1 (C - 1)) ++
                 [ActWgmmaWait c 0; ActMbarArrive c (pp_mempty R ((base_g + C - 1) mod R)) 1 false; ActMbarArrive c m_own 1 false] ++
                 ppt_epi (pp_tile P c t) ++ pp_cons_tiles_from c (S t) ++ pp_role_tail rp P c)
                Hc Ht ltac:(lia) N3 Ns3 Th3 Uf3 Hpre0
                ltac:(rewrite Hbg_2tc; exact Hiss0) Hmid0
                ltac:(rewrite Hp3o by (unfold pp_prod; lia); rewrite Hbg_2tc; exact Hp2c)
                ltac:(rewrite Ro3o by (unfold pp_prod; lia); exact (proj1 (Hq2 c ltac:(lia))))
                ltac:(intros _; reflexivity) ltac:(intros ? [])
                ltac:(rewrite Ro3o by (unfold pp_prod; lia); exact (proj1 (proj2 (Hq2 c ltac:(lia)))))
                ltac:(rewrite Ro3o by (unfold pp_prod; lia); exact (proj2 (proj2 (Hq2 c ltac:(lia)))))
                ltac:(intros r Hr Hne; destruct (Nat.eq_dec r pp_prod) as [->|Hpne]; [auto | rewrite (Ro3o r Hr Hpne); apply Hq2; exact Hr])
                ltac:(rewrite Hbg_2tc; exact Emf3) Iaf3 Irf3 Ifnf3 Ivcf3
                ltac:(rewrite Hbg_2tc; exact Phf3) ltac:(rewrite Hbg_2tc; exact Mcv3) Henv_cvc3
                ltac:(rewrite Hbg_2tc; exact Hown_s3) ltac:(rewrite Hbg_2tc; exact Henv3)
                ltac:(eapply pp_mbar_known_mono_ks with (ks1 := ks2) (k1 := kn_all ks2 c); [exact Kin3 | intros f; rewrite Kal3; lia | exact (proj1 (Hmk2 c ltac:(lia)))])
                ltac:(intros r f; rewrite Kal3; destruct (Nat.eq_dec r pp_prod) as [->|Hpne];
                      [eapply Nat.le_trans; [apply Hall_ld2 | apply Kld3p] | rewrite Kld3o by exact Hpne; apply Hall_ld2])
                ltac:(rewrite Kal3, Hbg_2tc; apply Hkn2_full; exact Hs)
                ltac:(rewrite Hbg_2tc; exact Hdn3f) ltac:(rewrite Hbg_2tc; exact Hdn3e) Hbd3)
      as (tr4 & st4 & ks4 & p4 & grp0 & Hk4 & Hp4c & Hp4o & N4 & Ns4 & Th4 & Uf4 & Mb4 & Br4 & Sy4 &
          Ro4o & Vc4 & Hvc_ep3 & Hqc4 & Hpsc4 & Hprc4 & Hgrp0_sub & Hgrp0_ar & Sl4in & Sl4out &
          Hbd4 & Kal4o & Kal4c & Kld4c & Hall_ld4 & Hkn4_f & Hkn4_e & Kf4 & Kdn4 & Kev4 & Kpx4 & Kin4 & Krf4).
    rewrite Hbg_2tc in Hgrp0_sub, Sl4in, Sl4out, Hkn4_f, Hkn4_e; cbn [app] in Hqc4.
    (* Assemble pp_mid_inv turn 1 st4 ks4 p4! *)
    exists (tr1 ++ tr2 ++ tr3 ++ tr4), st4, ks4, p4.
    split; [eapply pp_ksched_trans; [exact Hk1 | eapply pp_ksched_trans; [exact Hk2 | eapply pp_ksched_trans; [exact Hk3 | exact Hk4]]]|].
    unfold pp_mid_inv; cbv zeta; fold c prev_c t t0 t1 base_g m_last m_own ph_last ph_own.
    replace (base_g + 1) with (S base_g) by lia; replace (S base_g - 1) with base_g by lia; fold s.
    assert (Hrev_s_eq : rev_of R (S base_g) s = S q)
      by (unfold q; rewrite rev_of_succ by assumption; fold s; rewrite Nat.eqb_refl; reflexivity).
    assert (Hvc_04 : forall r x, r < 3 -> rs_vc (es_roles st r) x <= rs_vc (es_roles st4 r) x)
      by (intros r x Hr; eapply Nat.le_trans; [apply Vc2; exact Hr | eapply Nat.le_trans; [apply Vc3; exact Hr | apply Vc4; exact Hr]]).
    repeat (match goal with |- _ /\ _ => split end).
    - exact Hturn.
    - lia.
    - exact HC.
    - exact N4.
    - exact Ns4.
    - exact Th4.
    - exact Uf4.
    - congruence.
    - intros r Hr; rewrite Hp4o by lia; rewrite Hp3o by (unfold pp_prod; lia); rewrite Hp2o by lia; rewrite Hp1o by lia; apply Hp_hi; exact Hr.
    - rewrite Hp4o by (unfold pp_prod; lia); exact Hp3p.
    - exact Hp4c.
    - rewrite Hp4o by (destruct Hprev_c; assumption); rewrite Hp3o by (unfold pp_prod; lia);
        rewrite Hp2o by (destruct Hprev_c; assumption); rewrite Hp1o by (destruct Hprev_c; assumption); exact Hp_prev.
    - intros r Hr Hne; rewrite Ro4o by exact Hne; destruct (Nat.eq_dec r pp_prod) as [->|Hpne]; [auto | rewrite (Ro3o r Hr Hpne); apply Hq2; exact Hr].
    - intros r Hr; destruct (Nat.eq_dec r c) as [->|Hrne].
      + split; [eapply pp_mbar_known_mono_ks with (ks1 := ks2) (k1 := kn_all ks2 c); [rewrite Kin4, Kin3; reflexivity | intros f; rewrite <- Kal3; apply Kal4c | exact (proj1 (Hmk2 c Hr))]
               |eapply pp_mbar_known_mono_ks with (ks1 := ks2) (k1 := kn_lead ks2 c); [rewrite Kin4, Kin3; reflexivity | intros f; rewrite <- (Kld3o c ltac:(unfold pp_prod; lia)); apply Kld4c | exact (proj2 (Hmk2 c Hr))]].
      + destruct (Kal4o r Hrne) as [Ea El]; rewrite Ea, El, Kal3;
          destruct (Nat.eq_dec r pp_prod) as [->|Hpne];
          [split; [eapply pp_mbar_known_mono_ks with (ks1 := ks2) (k1 := kn_all ks2 pp_prod); [rewrite Kin4, Kin3; reflexivity | intros; lia | exact (proj1 (Hmk2 pp_prod Hr))]
                  |eapply pp_mbar_known_mono_ks with (ks1 := ks2) (k1 := kn_lead ks2 pp_prod); [rewrite Kin4, Kin3; reflexivity | exact Kld3p | exact (proj2 (Hmk2 pp_prod Hr))]]
          |rewrite Kld3o by exact Hpne; split; [eapply pp_mbar_known_mono_ks with (ks1 := ks2) (k1 := kn_all ks2 r); [rewrite Kin4, Kin3; reflexivity | intros; lia | exact (proj1 (Hmk2 r Hr))]
                                               |eapply pp_mbar_known_mono_ks with (ks1 := ks2) (k1 := kn_lead ks2 r); [rewrite Kin4, Kin3; reflexivity | intros; lia | exact (proj2 (Hmk2 r Hr))]]].
    - exact Hall_ld4.
    - exact Hbd4.
    - eapply pp_ping_inv_preserve; [rewrite Mb4, Mb3o by (unfold pp_mping0, pp_mfull; lia); rewrite Mb2; reflexivity | intros r Hr; apply Hvc_04; exact Hr | exact Hpi0].
    - eapply pp_ping_inv_preserve; [rewrite Mb4, Mb3o by (unfold pp_mping1, pp_mfull; lia); rewrite Mb2; reflexivity | intros r Hr; apply Hvc_04; exact Hr | exact Hpi1].
    - intros m H1 H2 H3; rewrite Mb4, Mb3o by (apply (proj1 (H1 s Hs))); rewrite Mb2; apply Hmb_none; assumption.
    - eapply Nat.le_trans; [exact Hkn2_last | rewrite <- Kal3; apply Kal4c].
    - eapply Nat.le_trans; [exact Hkn2_own | rewrite <- Kal3; apply Kal4c].
    - rewrite (proj1 (Kal4o prev_c (proj2 Hprev_c))), Kal3; exact Hkn2_prev.
    - intros s0 Hs0; rewrite rev_of_succ by assumption; fold s; destruct (Nat.eqb_spec s0 s) as [->|Hne];
        [exact Hkn4_f | eapply Nat.le_trans; [apply Hkn2_full; exact Hs0 | rewrite <- Kal3; apply Kal4c]].
    - rewrite Hrev_s_eq; replace (S q - 1) with q by lia; exact Hkn4_e.
    - rewrite (proj2 (Kal4o pp_prod ltac:(unfold pp_prod; lia))), Hrev_s_eq; replace (S q - 1) with q by lia; exact Hpe3.
    - intros s' Hs' Hne_s; eapply pp_stage_inv_preserve with (st1 := st2) (ks1 := ks2) (g1 := base_g); try (apply Hstgs2; exact Hs').
      + rewrite rev_of_succ by assumption; fold s; rewrite (proj2 (Nat.eqb_neq s' s) Hne_s); reflexivity.
      + rewrite Mb4, Mb3o by (unfold pp_mfull; lia); reflexivity.
      + rewrite Mb4, Mb3o by (unfold pp_mfull, pp_mempty; lia); reflexivity.
      + intros r Hr; eapply Nat.le_trans; [apply Vc3; exact Hr | apply Vc4; exact Hr].
      + rewrite Ro4o by (unfold pp_env_role; lia); rewrite Heep3_st3, Heep3; lia.
      + intros x Hx; rewrite Sl4out by (intro Hin; eapply (ppr_Hslots_disj rp Hwf s' s x Hs' Hs Hne_s Hx Hin));
          apply Sl3out; intro Hin; eapply (ppr_Hslots_disj rp Hwf s' s x Hs' Hs Hne_s Hx Hin).
      + rewrite (proj2 (Kal4o pp_prod ltac:(unfold pp_prod; lia))); apply Kld3p.
      + rewrite Kdn4, Kdn3o by (unfold pp_mfull, pp_mempty; lia); reflexivity.
      + intros x _; rewrite Krf4, Krf3; reflexivity.
      + intros e0 m0 ph0 He0 Hf; rewrite Kev4; apply Henv3_pres; [exact He0 | exact Hf].
    - destruct (Hstgs2 s Hs) as (mbf_s & mbe_s & _ & Eme_s & _ & Iae_s & _ & Ire_s & _ & Ifne_s & Ivc_s & _ & Phe_s & _ & _ & _ & _ & _ & Are_s & Pte_s & Ise_s & Cme_s & Sle_s & _ & _ & Hsl0_s).
      exists grp0, env_ep3, mbf3, mbe_s; repeat (match goal with |- _ /\ _ => split end);
        try assumption; try reflexivity.
      + rewrite Ro4o by (unfold pp_env_role; lia); rewrite Heep3_st3; lia.
      + rewrite Hrev_s_eq, Kev4; exact Henv3.
      + rewrite Mb4; exact Emf3.
      + intros r Hr; eapply Nat.le_trans; [exact (Ivcf3 r Hr) | apply Vc4; exact Hr].
      + rewrite Hrev_s_eq; exact Phf3.
      + rewrite Mb4, Mb3o by (unfold pp_mfull, pp_mempty; lia); exact Eme_s.
      + intros r Hr; eapply Nat.le_trans; [exact (proj2 (Ivc_s r Hr)) | eapply Nat.le_trans; [apply Vc3; exact Hr | apply Vc4; exact Hr]].
      + rewrite Hrev_s_eq; replace (S q - 1) with q by lia; exact Phe_s.
      + intros x Hx; destruct (Sl4in x Hx) as (W4 & Rd4 & Pr4 & Ow4); rewrite Krf4, Krf3;
          repeat (match goal with |- _ /\ _ => split end); try assumption; exact (proj1 (proj2 (Hsl0_s x Hx))).
  Qed.

  Lemma pp_ksched_turn_end : forall turn st ks p,
    pp_mid_inv turn C st ks p ->
    exists tr st' ks' p',
      pp_ksched st ks p tr st' ks' p' /\ pp_turn_inv (S turn) st' ks' p'.
  Proof.
    intros turn st ks p Hmid.
    unfold pp_mid_inv in Hmid; cbv zeta in Hmid.
    set (c := turn mod 2) in *; set (prev_c := 1 - c) in *; set (t := turn / 2) in *;
    set (t0 := (turn + 1) / 2) in *; set (t1 := turn / 2) in *;
    set (base_g := turn * C) in *; set (g := base_g + C) in *;
    set (s_prev := (g - 1) mod R) in *; set (q_prev := rev_of R g s_prev) in *;
    set (m_last := pp_ping_of prev_c) in *; set (m_own := pp_ping_of c) in *;
    set (ph_last := if prev_c =? 0 then t0 else t1) in *;
    set (ph_own := if c =? 0 then t0 else t1) in *.
    destruct Hmid as (Hturn & _ & _ & Hnr & Hns & Hth & Huf & Hbr0 & Hp_hi & Hpp & Hpc & Hp_prev &
      Hq_oth & Hmk & Hall_ld & Hbd & Hpi0 & Hpi1 & Hmb_none & Hkn_last & Hkn_own & Hkn_prev_own &
      Hkn_full & Hkn_ep & Hpl_ep & Hstgs &
      (grp_p & env_p & mbf_p & mbe_p & Hqc & Hpsc & Hprc & Hgrp_sub & Hgrp_ar & Hvc_ep & Heep_le & Henv_p &
       Emfp & Iafp & Irfp & Ifnfp & Ivcfp & Phfp & Arfp & Ptfp & Isfp & Cmfp & Slfp &
       Emep & Iaep & Irep & Ifnep & Ivcep & Phep & Arep & Ptep & Isep & Cmep & Slep & Hsl_sp)).
    assert (Hc : c < 2) by (unfold c; apply Nat.mod_upper_bound; lia).
    assert (Hprev_c : prev_c < 2 /\ prev_c <> c) by (unfold prev_c; lia).
    assert (Ht : t < T) by (unfold t; apply Nat.Div0.div_lt_upper_bound; lia).
    assert (Hsp : s_prev < R) by (unfold s_prev; apply Nat.mod_upper_bound; lia).
    assert (Hqp_pos : 1 <= q_prev) by (unfold q_prev, s_prev; rewrite rev_of_prev; [lia | exact HR | unfold g; lia]).
    rewrite Nat.sub_diag in Hpc; cbn [seq flat_map app] in Hpc; fold g s_prev in Hpc.
    (* Step 1: Retire final stage s_prev (keep = 0) *)
    destruct (pp_ksched_cons_retire_stage c s_prev q_prev 0 grp_p [] env_p st ks p
                (ActMbarArrive c m_own 1 false :: ppt_epi (pp_tile P c t) ++ pp_cons_tiles_from c (S t) ++ pp_role_tail rp P c)
                Hc Hsp Hqp_pos ltac:(left; auto) Hnr Hns Hth Huf Hpc Hqc Hpsc Hprc Hq_oth Hgrp_sub Hsl_sp
                Hvc_ep Heep_le Henv_p
                ltac:(intros m ->; exists mbf_p; repeat (match goal with |- _ /\ _ => split end); assumption)
                ltac:(exists mbe_p; repeat (match goal with |- _ /\ _ => split end); assumption)
                (proj1 (Hmk c ltac:(lia))) (Hall_ld c) (Hkn_full s_prev Hsp) Hkn_ep Hpl_ep Hbd)
      as (tr1 & st1 & ks1 & p1 & Hk1 & Hp1c & Hp1o & N1 & Ns1 & Th1 & Uf1 & Br1 & Sy1 &
          Ro1o & Henv1_le & Vc1 & Hqc1 & Hpsc1 & Hprc1 & Mb1o & Sl1o & Hbd1 &
          Kal1 & Kld1 & Kf1 & Kpx1 & Kin1 & Krf1 & Kdn1o & Henv1_pres & Hstg_sp1).
    (* Step 2: ActMbarArrive c m_own 1 false *)
    assert (Hpi_own1 : pp_lock_ping_inv st1 ks1 m_own ph_own).
    { eapply pp_ping_inv_preserve with (st1 := st) (ks1 := ks);
        [apply Mb1o; unfold m_own, pp_ping_of, pp_mping0, pp_mping1, pp_mempty; destruct (c =? 0); lia
        |intros r Hr; apply Vc1; exact Hr
        |unfold m_own, ph_own, pp_ping_of; destruct (c =? 0); [exact Hpi0 | exact Hpi1]]. }
    assert (Hmk1_c : pp_mbar_known ks1 (kn_all ks1 c))
      by (eapply pp_mbar_known_mono_ks with (ks1 := ks) (k1 := kn_all ks c); [exact Kin1 | rewrite Kal1; intros; lia | exact (proj1 (Hmk c ltac:(lia)))]).
    destruct (pp_ksched_ping_arrive c ph_own st1 ks1 p1
                (ppt_epi (pp_tile P c t) ++ pp_cons_tiles_from c (S t) ++ pp_role_tail rp P c) Hc N1 Ns1 Th1 Uf1
                Hp1c Hpi_own1 Hmk1_c ltac:(rewrite Kal1, Kld1; apply Hall_ld) ltac:(rewrite Kal1; exact Hkn_own) Hbd1)
      as (tr2 & st2 & ks2 & p2 & Hk2 & Hp2c & Hp2o & N2 & Ns2 & Th2 & Uf2 & Sl2 & Br2 & Sy2 &
          Ro2 & Henv2_le & Mb2o & Hpi_own2 & Hbd2 & Kal2 & Kld2 & Kf2 & Kpx2 & Kin2 & Krf2 & Kdn2o &
          Hkn2_own & Hkn2_oth & Henv2_pres).
    (* Step 3: ppt_epi *)
    pose proof Hpok as (_ & _ & _ & Hct_ok & _).
    destruct (Hct_ok c t Hc Ht) as (_ & Hepi_ok & _).
    destruct (pp_ksched_sc_list c (ppt_epi (pp_tile P c t)) st2 ks2 p2
                (pp_cons_tiles_from c (S t) ++ pp_role_tail rp P c) N2 Th2 ltac:(lia) Hepi_ok Hp2c)
      as (tr3 & st3 & p3 & Hk3 & Hp3c & Hp3o & N3 & Ns3 & Th3 & Sl3 & Mb3 & _ & Br3 & Sy3 & Uf3 & Roo3 & Ro3 & _).
    { intros rg _; unfold reg_in_flight; rewrite Ro2 by lia; rewrite Hqc1, Hprc1; reflexivity. }
    (* Assemble pp_turn_inv (S turn) st3 ks2 p3! *)
    exists (tr1 ++ tr2 ++ tr3), st3, ks2, p3.
    split; [eapply pp_ksched_trans; [exact Hk1 | eapply pp_ksched_trans; [exact Hk2 | exact Hk3]]|].
    unfold pp_turn_inv; cbv zeta.
    assert (Hnext_mod : S turn mod 2 = prev_c).
    { unfold prev_c, c; pose proof (Nat.div_mod turn 2 ltac:(lia)); pose proof (Nat.mod_upper_bound turn 2 ltac:(lia)).
      destruct (Nat.eq_dec (turn mod 2) 0) as [Hev|Hod];
        [symmetry; apply Nat.mod_unique with (q := turn / 2); lia | symmetry; apply Nat.mod_unique with (q := S (turn / 2)); lia]. }
    assert (Hnext_prev : 1 - S turn mod 2 = c) by (rewrite Hnext_mod; unfold prev_c; lia).
    assert (Hnext_t0 : (S turn + 1) / 2 = if c =? 0 then S t0 else t0).
    { unfold t0, c; pose proof (Nat.div_mod turn 2 ltac:(lia)); pose proof (Nat.mod_upper_bound turn 2 ltac:(lia)).
      destruct (Nat.eqb_spec (turn mod 2) 0) as [Hev|Hod].
      - assert (Ht0' : (turn + 1) / 2 = turn / 2) by (symmetry; apply Nat.div_unique with (r := 1); lia).
        rewrite Ht0'; symmetry; apply Nat.div_unique with (r := 0); lia.
      - assert (Ht0' : (turn + 1) / 2 = S (turn / 2)) by (symmetry; apply Nat.div_unique with (r := 0); lia).
        rewrite Ht0'; symmetry; apply Nat.div_unique with (r := 1); lia. }
    assert (Hnext_t1 : S turn / 2 = if c =? 0 then t1 else S t1).
    { unfold t1, c; pose proof (Nat.div_mod turn 2 ltac:(lia)); pose proof (Nat.mod_upper_bound turn 2 ltac:(lia)).
      destruct (Nat.eqb_spec (turn mod 2) 0) as [Hev|Hod];
        [symmetry; apply Nat.div_unique with (r := 1); lia | symmetry; apply Nat.div_unique with (r := 0); lia]. }
    assert (Hg_next : S turn * C = g) by (unfold g, base_g; lia).
    assert (Hvc_03 : forall r x, r < 3 -> rs_vc (es_roles st r) x <= rs_vc (es_roles st3 r) x)
      by (intros r x Hr; destruct (Ro3 r) as [-> _]; rewrite Ro2 by exact Hr; apply Vc1; exact Hr).
    assert (Henv_03 : rs_vc (es_roles st pp_env_role) pp_env_role <= rs_vc (es_roles st3 pp_env_role) pp_env_role)
      by (destruct (Ro3 pp_env_role) as [-> _]; eapply Nat.le_trans; [exact Henv1_le | exact Henv2_le]).
    assert (Hbd3 : ks_bounded st3 ks2).
    { apply pp_ks_bounded_vc_mono with (st := st2); [| |exact Hbd2];
        [intros r; unfold own_epoch; destruct (Ro3 r) as [-> _]; lia | intros m; unfold phase_of; rewrite Mb3; lia]. }
    assert (Ht0_eq : c = 0 -> t0 = t) by (intros Hc0; unfold t, t0, t1, c in *; pose proof (Nat.div_mod turn 2 ltac:(lia)); symmetry; apply Nat.div_unique with (r := 1); lia).
    assert (Ht1_eq : c = 1 -> t1 = t) by (intros _; reflexivity).
    rewrite Hnext_mod; replace (1 - prev_c) with c by (unfold prev_c; lia); rewrite Hnext_t0, Hnext_t1, Hg_next.
    repeat (match goal with |- _ /\ _ => split end).
    - lia.
    - exact N3.
    - congruence.
    - exact Th3.
    - congruence.
    - congruence.
    - intros r Hr; rewrite Hp3o by lia; rewrite Hp2o by lia; rewrite Hp1o by lia; apply Hp_hi; exact Hr.
    - rewrite Hp3o by (unfold pp_prod; lia); rewrite Hp2o by (unfold pp_prod; lia); rewrite Hp1o by (unfold pp_prod; lia); exact Hpp.
    - destruct (Nat.eqb_spec c 0) as [Hc0|Hc1].
      + rewrite <- Hc0, Hp3c, (Ht0_eq Hc0); reflexivity.
      + assert (Hc_1 : c = 1) by lia; assert (Hpc0 : prev_c = 0) by (unfold prev_c; lia).
        rewrite <- Hpc0, Hp3o by lia; rewrite Hp2o by lia; rewrite Hp1o by lia; rewrite Hp_prev, Hpc0; reflexivity.
    - destruct (Nat.eqb_spec c 0) as [Hc0|Hc1].
      + assert (Hpc1 : prev_c = 1) by (unfold prev_c; lia).
        rewrite <- Hpc1, Hp3o by lia; rewrite Hp2o by lia; rewrite Hp1o by lia; rewrite Hp_prev, Hpc1; reflexivity.
      + assert (Hc_1 : c = 1) by lia; rewrite <- Hc_1, Hp3c; reflexivity.
    - intros r Hr; destruct (Ro3 r) as (_ & -> & -> & ->); rewrite Ro2 by exact Hr;
        destruct (Nat.eq_dec r c) as [->|Hrne]; [auto | rewrite (Ro1o r Hr Hrne); apply Hq_oth; assumption].
    - intros r Hr; rewrite Kal2, Kld2, Kal1, Kld1;
        split; [eapply pp_mbar_known_mono_ks with (ks1 := ks) (k1 := kn_all ks r); [rewrite Kin2, Kin1; reflexivity | intros; lia | exact (proj1 (Hmk r Hr))]
               |eapply pp_mbar_known_mono_ks with (ks1 := ks) (k1 := kn_lead ks r); [rewrite Kin2, Kin1; reflexivity | intros; lia | exact (proj2 (Hmk r Hr))]].
    - intros r f; rewrite Kal2, Kld2, Kal1, Kld1; apply Hall_ld.
    - exact Hbd3.
    - destruct (Nat.eqb_spec c 0) as [Hc0|Hc1].
      + eapply pp_ping_inv_preserve with (st1 := st2) (ks1 := ks2); [rewrite Mb3; reflexivity | intros r Hr; destruct (Ro3 r) as [-> _]; lia|].
        unfold m_own, ph_own, pp_ping_of in Hpi_own2; rewrite Hc0 in Hpi_own2; exact Hpi_own2.
      + eapply pp_ping_inv_preserve with (st1 := st) (ks1 := ks); [|intros r Hr; apply Hvc_03; exact Hr | exact Hpi0].
        rewrite Mb3, Mb2o by (unfold m_own, pp_ping_of, pp_mping0, pp_mping1; destruct (Nat.eqb_spec c 0); [lia|lia]);
        apply Mb1o; unfold pp_mping0, pp_mempty; lia.
    - destruct (Nat.eqb_spec c 0) as [Hc0|Hc1].
      + eapply pp_ping_inv_preserve with (st1 := st) (ks1 := ks); [|intros r Hr; apply Hvc_03; exact Hr | exact Hpi1].
        rewrite Mb3, Mb2o by (unfold m_own, pp_ping_of, pp_mping0, pp_mping1; rewrite Hc0; cbn [Nat.eqb]; lia);
        apply Mb1o; unfold pp_mping1, pp_mempty; lia.
      + eapply pp_ping_inv_preserve with (st1 := st2) (ks1 := ks2); [rewrite Mb3; reflexivity | intros r Hr; destruct (Ro3 r) as [-> _]; lia|].
        unfold m_own, ph_own, pp_ping_of in Hpi_own2; rewrite (proj2 (Nat.eqb_neq c 0) Hc1) in Hpi_own2; exact Hpi_own2.
    - intros m H1 H2 H3; rewrite Mb3, Mb2o by (unfold m_own, pp_ping_of; destruct (c =? 0); assumption);
        rewrite Mb1o by (apply (proj2 (H1 s_prev Hsp))); apply Hmb_none; assumption.
    - cbn [Nat.eqb]; fold m_own m_last.
      assert (Hm_ne : m_last <> m_own) by (unfold m_last, m_own, pp_ping_of, prev_c, pp_mping0, pp_mping1; destruct (Nat.eqb_spec c 0) as [Hc0|Hne]; [rewrite Hc0; cbn; lia | replace c with 1 by lia; cbn; lia]).
      assert (Hph_eq1 : (if c =? 0 then (if c =? 0 then S t0 else t0) else (if c =? 0 then t1 else S t1)) = S ph_own)
        by (unfold ph_own; destruct (c =? 0); reflexivity).
      assert (Hph_eq2 : (if prev_c =? 0 then (if c =? 0 then S t0 else t0) else (if c =? 0 then t1 else S t1)) = ph_last)
        by (unfold ph_last, prev_c; destruct (Nat.eqb_spec c 0) as [Hc0|Hc1]; [rewrite Hc0; reflexivity | replace c with 1 by lia; reflexivity]).
      rewrite Hph_eq1, Hph_eq2; repeat (match goal with |- _ /\ _ => split end).
      + rewrite Kal2, Kal1; replace (S ph_own - 1) with ph_own by lia; exact Hkn_prev_own.
      + rewrite Kal2, Kal1; exact Hkn_last.
      + exact Hkn2_own.
      + eapply Nat.le_trans; [|apply Hkn2_oth; exact Hm_ne]; rewrite Kal1; exact Hkn_last.
      + intros s0 Hs0; eapply Nat.le_trans; [|apply Hkn2_oth; unfold m_own, pp_ping_of, pp_mping0, pp_mping1, pp_mfull; destruct (c =? 0); lia];
          rewrite Kal1; apply Hkn_full; exact Hs0.
    - intros s0 Hs0. destruct (Nat.eq_dec s0 s_prev) as [->|Hne_sp].
      + eapply pp_stage_inv_preserve with (st1 := st1) (ks1 := ks1) (g1 := g); try reflexivity;
          try (apply Hstg_sp1; reflexivity).
        * rewrite Mb3, Mb2o by (unfold m_own, pp_ping_of, pp_mping0, pp_mping1, pp_mfull; destruct (c =? 0); lia); reflexivity.
        * rewrite Mb3, Mb2o by (unfold m_own, pp_ping_of, pp_mping0, pp_mping1, pp_mempty; destruct (c =? 0); lia); reflexivity.
        * intros r Hr; destruct (Ro3 r) as [-> _]; rewrite Ro2 by exact Hr; lia.
        * destruct (Ro3 pp_env_role) as [-> _]; exact Henv2_le.
        * intros x _; rewrite Sl3, Sl2; reflexivity.
        * rewrite Kld2; lia.
        * rewrite Kdn2o by (unfold m_own, pp_ping_of, pp_mping0, pp_mping1, pp_mempty; destruct (c =? 0); lia); reflexivity.
        * intros x _; rewrite Krf2; reflexivity.
        * exact Henv2_pres.
      + eapply pp_stage_inv_preserve with (st1 := st) (ks1 := ks) (g1 := g); try reflexivity; try (apply Hstgs; assumption).
        * rewrite Mb3, Mb2o by (unfold m_own, pp_ping_of, pp_mping0, pp_mping1, pp_mfull; destruct (c =? 0); lia);
            apply Mb1o; unfold pp_mfull, pp_mempty; lia.
        * rewrite Mb3, Mb2o by (unfold m_own, pp_ping_of, pp_mping0, pp_mping1, pp_mempty; destruct (c =? 0); lia);
            apply Mb1o; unfold pp_mempty; lia.
        * intros r Hr; apply Hvc_03; exact Hr.
        * exact Henv_03.
        * intros x Hx; rewrite Sl3, Sl2; apply Sl1o;
            intro Hin; eapply (ppr_Hslots_disj rp Hwf s0 s_prev x Hs0 Hsp Hne_sp Hx Hin).
        * rewrite Kld2, Kld1; lia.
        * rewrite Kdn2o by (unfold m_own, pp_ping_of, pp_mping0, pp_mping1, pp_mempty; destruct (c =? 0); lia);
            apply Kdn1o; unfold pp_mempty; lia.
        * intros x _; rewrite Krf2, Krf1; reflexivity.
        * intros e0 m0 ph0 He0 Hf; apply Henv2_pres; [eapply Nat.le_trans; [exact He0 | exact Henv1_le] | apply Henv1_pres; assumption].
  Qed.

  Lemma pp_ksched_turns : forall turn st ks p,
    pp_turn_inv turn st ks p ->
    exists tr st' ks' p',
      pp_ksched st ks p tr st' ks' p' /\ pp_turn_inv (2 * T) st' ks' p'.
  Proof.
    intros turn; remember (2 * T - turn) as rem eqn:Erem; revert turn Erem.
    induction rem as [|rem IH]; intros turn Erem st ks p Hinv.
    - assert (Heq : turn = 2 * T) by (destruct Hinv as [Hle _]; lia); subst turn;
        exists [], st, ks, p; split; [constructor | exact Hinv].
    - assert (Hlt : turn < 2 * T) by lia.
      destruct (pp_ksched_turn_start turn st ks p Hlt Hinv) as (tr1 & st1 & ks1 & p1 & Hk1 & Hmid1).
      destruct (pp_ksched_mid_loop turn 1 st1 ks1 p1 Hmid1) as (tr2 & st2 & ks2 & p2 & Hk2 & HmidC).
      destruct (pp_ksched_turn_end turn st2 ks2 p2 HmidC) as (tr3 & st3 & ks3 & p3 & Hk3 & Hinv1).
      destruct (IH (S turn) ltac:(lia) st3 ks3 p3 Hinv1) as (tr4 & st4 & ks4 & p4 & Hk4 & Hfin).
      exists (tr1 ++ tr2 ++ tr3 ++ tr4), st4, ks4, p4; split;
        [eapply pp_ksched_trans; [exact Hk1 | eapply pp_ksched_trans; [exact Hk2 | eapply pp_ksched_trans; [exact Hk3 | exact Hk4]]]
        |exact Hfin].
  Qed.

  Lemma pp_ksched_tail : forall st ks p,
    pp_turn_inv (2 * T) st ks p ->
    exists tr st' ks' p',
      pp_ksched st ks p tr st' ks' p' /\ (forall r, p' r = []) /\ quiet st' = true.
  Proof.
    intros st ks p Hinv.
    unfold pp_turn_inv in Hinv; cbv zeta in Hinv.
    destruct Hinv as (_ & Hnr & Hns & Hth & Huf & Hbr0 & Hp_hi & Hpp & Hp0 & Hp1 & Hq0 & _ & _ & _ &
      Hpi0 & Hpi1 & Hmb_none & _ & Hstgs).
    assert (Ht0_T : (2 * T + 1) / 2 = T) by (symmetry; apply Nat.div_unique with (r := 1); lia).
    assert (Ht1_T : (2 * T) / 2 = T) by (symmetry; apply Nat.div_unique with (r := 0); lia).
    rewrite Ht0_T in Hp0, Hpi0; rewrite Ht1_T in Hp1, Hpi1.
    replace (2 * T * C) with N in Hpp by (unfold N, pp_total_chunks; fold T C; lia).
    rewrite pp_prod_from_done in Hpp; rewrite !pp_cons_tiles_from_done in Hp0, Hp1; cbn [app] in Hpp, Hp0, Hp1.
    unfold pp_role_tail in Hpp, Hp0, Hp1.
    pose proof Hpok as (_ & _ & _ & _ & Htp_ok & Htpo_ok).
    (* Step 1: pp_tail_pre for roles 0, 1, 2 *)
    destruct (pp_ksched_sc_list 0 (pp_tail_pre P 0) st ks p _ Hnr Hth ltac:(lia) (Htp_ok 0 ltac:(lia)) Hp0)
      as (tr1 & st1 & p1 & Hk1 & Hp1_0 & Hp1o & N1 & _ & Th1 & _ & Mb1 & Mbi1 & Br1 & _ & _ & _ & Ro1 & _).
    { intros rg _; unfold reg_in_flight; destruct (Hq0 0 ltac:(lia)) as (A & _ & B); rewrite A, B; reflexivity. }
    destruct (pp_ksched_sc_list 1 (pp_tail_pre P 1) st1 ks p1 _ N1 Th1 ltac:(lia) (Htp_ok 1 ltac:(lia))
                ltac:(rewrite Hp1o by lia; exact Hp1))
      as (tr2 & st2 & p2 & Hk2 & Hp2_1 & Hp2o & N2 & _ & Th2 & _ & Mb2 & Mbi2 & Br2 & _ & _ & _ & Ro2 & _).
    { intros rg _; unfold reg_in_flight; destruct (Ro1 1) as (_ & -> & _ & ->); destruct (Hq0 1 ltac:(lia)) as (A & _ & B); rewrite A, B; reflexivity. }
    destruct (pp_ksched_sc_list 2 (pp_tail_pre P 2) st2 ks p2 _ N2 Th2 ltac:(lia) (Htp_ok 2 ltac:(lia))
                ltac:(rewrite Hp2o by lia; rewrite Hp1o by lia; exact Hpp))
      as (tr3 & st3 & p3 & Hk3 & Hp3_2 & Hp3o & N3 & _ & Th3 & _ & Mb3 & Mbi3 & Br3 & _ & _ & _ & Ro3 & _).
    { intros rg _; unfold reg_in_flight; destruct (Ro2 2) as (_ & -> & _ & ->); destruct (Ro1 2) as (_ & -> & _ & ->);
        destruct (Hq0 2 ltac:(lia)) as (A & _ & B); rewrite A, B; reflexivity. }
    assert (Hq3 : forall r, r < 3 -> rs_wgmma_queue (es_roles st3 r) = [] /\ rs_wgmma_pending_regs (es_roles st3 r) = []).
    { intros r Hr; destruct (Ro3 r) as (_ & -> & _ & ->); destruct (Ro2 r) as (_ & -> & _ & ->);
        destruct (Ro1 r) as (_ & -> & _ & ->); destruct (Hq0 r Hr) as (A & _ & B); auto. }
    (* Step 2: optional trailing pp_bar0 *)
    assert (Hbar_step : exists tr4 st4 ks4 p4,
      pp_ksched st3 ks p3 tr4 st4 ks4 p4 /\
      p4 0 = pp_tail_post P 0 /\ p4 1 = pp_tail_post P 1 /\ p4 2 = pp_tail_post P 2 /\
      (forall r, 3 <= r -> p4 r = []) /\
      es_n_roles st4 = 3 /\ es_role_threads st4 = pp_threads /\
      es_mbars st4 = es_mbars st /\ es_mbar_ids st4 = es_mbar_ids st /\
      (forall r, r < 3 -> rs_wgmma_queue (es_roles st4 r) = [] /\ rs_wgmma_pending_regs (es_roles st4 r) = [])).
    { destruct (ppr_trailing_bar rp) eqn:Etb.
      - cbn [app] in Hp1_0, Hp2_1, Hp3_2.
        assert (Hp3_0 : p3 0 = pp_bar0 :: pp_tail_post P 0) by (rewrite Hp3o by lia; rewrite Hp2o by lia; exact Hp1_0).
        assert (Hp3_1 : p3 1 = pp_bar0 :: pp_tail_post P 1) by (rewrite Hp3o by lia; exact Hp2_1).
        set (p4 := pass_barrier p3 pp_all_roles).
        assert (Hrd4 : bridge_ready st3 p3 pp_bar0 p4).
        { eapply ReadyBar; [discriminate|]; intros r Hr; cbn in Hr; destruct Hr as [<-|[<-|[<-|[]]]]; eexists; [exact Hp3_0 | exact Hp3_1 | exact Hp3_2]. }
        assert (Hwf4 : act_wf st3 pp_bar0 = true) by (apply pp_act_wf_bar0; [exact N3 | exact Th3]).
        set (st4 := bar_sync_apply (bar_bind st3 0 pp_all_roles pp_total_threads) pp_all_roles).
        assert (Hs4 : epoch_step st3 pp_bar0 = Some st4).
        { rewrite epoch_step_unfold_wf by exact Hwf4; unfold pp_bar0; cbn [epoch_step_core]; unfold bar_ok; rewrite Br3, Br2, Br1, Hbr0;
            unfold pp_all_roles, pp_total_threads; vm_compute; reflexivity. }
        pose proof (bar_sync_keeps_queues (bar_bind st3 0 pp_all_roles pp_total_threads) pp_all_roles) as Hbk.
        exists [(pp_bar0, act_phase st3 pp_bar0)], st4, (teach st3 st4 ks pp_bar0), p4.
        repeat (match goal with |- _ /\ _ => split end).
        + eapply pp_ksched_one; [exact Hrd4 | exact Hs4 | reflexivity].
        + unfold p4, pass_barrier, pp_all_roles; cbn [nat_in_list Nat.eqb orb]; rewrite Hp3_0; reflexivity.
        + unfold p4, pass_barrier, pp_all_roles; cbn [nat_in_list Nat.eqb orb]; rewrite Hp3_1; reflexivity.
        + unfold p4, pass_barrier, pp_all_roles; cbn [nat_in_list Nat.eqb orb]; rewrite Hp3_2; reflexivity.
        + intros r Hr; unfold p4, pass_barrier, pp_all_roles;
            replace (nat_in_list r [0; 1; 2]) with false by (destruct r as [|[|[|r']]]; [lia|lia|lia|reflexivity]);
            rewrite Hp3o by lia; rewrite Hp2o by lia; rewrite Hp1o by lia; apply Hp_hi; exact Hr.
        + destruct (Hbk 0) as (_ & _ & _ & _ & _ & _ & _ & _ & Hnr4 & _); unfold st4; rewrite Hnr4; unfold bar_bind; rewrite Br3, Br2, Br1, Hbr0; exact N3.
        + destruct (Hbk 0) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hth4); unfold st4; rewrite Hth4; unfold bar_bind; rewrite Br3, Br2, Br1, Hbr0; exact Th3.
        + destruct (Hbk 0) as (_ & _ & _ & _ & Hmb4 & _); unfold st4; rewrite Hmb4; unfold bar_bind; rewrite Br3, Br2, Br1, Hbr0; congruence.
        + destruct (Hbk 0) as (_ & _ & _ & _ & _ & Hmbi4 & _); unfold st4; rewrite Hmbi4; unfold bar_bind; rewrite Br3, Br2, Br1, Hbr0; congruence.
        + intros r Hr; destruct (Hbk r) as (Q4 & _ & Pr4 & _); unfold st4; rewrite Q4, Pr4; unfold bar_bind; rewrite Br3, Br2, Br1, Hbr0; apply Hq3; exact Hr.
      - cbn [app] in Hp1_0, Hp2_1, Hp3_2.
        exists [], st3, ks, p3; repeat (match goal with |- _ /\ _ => split end); try apply PPKSNil; try assumption; try congruence.
        + rewrite Hp3o by lia; rewrite Hp2o by lia; exact Hp1_0.
        + rewrite Hp3o by lia; exact Hp2_1.
        + intros r Hr; rewrite Hp3o by lia; rewrite Hp2o by lia; rewrite Hp1o by lia; apply Hp_hi; exact Hr. }
    destruct Hbar_step as (tr4 & st4 & ks4 & p4 & Hk4 & Hp4_0 & Hp4_1 & Hp4_2 & Hp4_hi & N4 & Th4 & Mb4 & Mbi4 & Hq4).
    (* Step 3: pp_tail_post for roles 0, 1, 2 *)
    destruct (pp_ksched_sc_list 0 (pp_tail_post P 0) st4 ks4 p4 [] N4 Th4 ltac:(lia) (Htpo_ok 0 ltac:(lia)) ltac:(rewrite app_nil_r; exact Hp4_0))
      as (tr5 & st5 & p5 & Hk5 & Hp5_0 & Hp5o & N5 & _ & Th5 & _ & Mb5 & Mbi5 & _ & _ & _ & _ & Ro5 & _).
    { intros rg _; unfold reg_in_flight; destruct (Hq4 0 ltac:(lia)) as [A B]; rewrite A, B; reflexivity. }
    destruct (pp_ksched_sc_list 1 (pp_tail_post P 1) st5 ks4 p5 [] N5 Th5 ltac:(lia) (Htpo_ok 1 ltac:(lia)) ltac:(rewrite app_nil_r, Hp5o by lia; exact Hp4_1))
      as (tr6 & st6 & p6 & Hk6 & Hp6_1 & Hp6o & N6 & _ & Th6 & _ & Mb6 & Mbi6 & _ & _ & _ & _ & Ro6 & _).
    { intros rg _; unfold reg_in_flight; destruct (Ro5 1) as (_ & -> & _ & ->); destruct (Hq4 1 ltac:(lia)) as [A B]; rewrite A, B; reflexivity. }
    destruct (pp_ksched_sc_list 2 (pp_tail_post P 2) st6 ks4 p6 [] N6 Th6 ltac:(lia) (Htpo_ok 2 ltac:(lia)) ltac:(rewrite app_nil_r, Hp6o by lia; rewrite Hp5o by lia; exact Hp4_2))
      as (tr7 & st7 & p7 & Hk7 & Hp7_2 & Hp7o & _ & _ & _ & _ & Mb7 & Mbi7 & _).
    { intros rg _; unfold reg_in_flight; destruct (Ro6 2) as (_ & -> & _ & ->); destruct (Ro5 2) as (_ & -> & _ & ->); destruct (Hq4 2 ltac:(lia)) as [A B]; rewrite A, B; reflexivity. }
    exists (tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5 ++ tr6 ++ tr7), st7, ks4, p7.
    repeat (match goal with |- _ /\ _ => split end).
    - eapply pp_ksched_trans; [exact Hk1 | eapply pp_ksched_trans; [exact Hk2 | eapply pp_ksched_trans; [exact Hk3 | eapply pp_ksched_trans; [exact Hk4 | eapply pp_ksched_trans; [exact Hk5 | eapply pp_ksched_trans; [exact Hk6 | exact Hk7]]]]]].
    - intros r; destruct r as [|[|[|r']]].
      + rewrite Hp7o by lia; rewrite Hp6o by lia; exact Hp5_0.
      + rewrite Hp7o by lia; exact Hp6_1.
      + exact Hp7_2.
      + rewrite Hp7o by lia; rewrite Hp6o by lia; rewrite Hp5o by lia; apply Hp4_hi; lia.
    - unfold quiet, tma_quiet; apply forallb_forall; intros m _.
      rewrite Mb7, Mb6, Mb5, Mb4.
      destruct (Nat.lt_ge_cases m R) as [HmR|HmR].
      + destruct (Hstgs m HmR) as (mbf & _ & Emf & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Isf & Cmf & _).
        unfold pp_mfull in Emf; rewrite Emf, Isf, Cmf; reflexivity.
      + destruct (Nat.lt_ge_cases m (2 * R)) as [Hm2R|Hm2R].
        * destruct (Hstgs (m - R) ltac:(lia)) as (_ & mbe & _ & Eme & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ise & Cme & _).
          replace (pp_mempty R (m - R)) with m in Eme by (unfold pp_mempty; lia); rewrite Eme, Ise, Cme; reflexivity.
        * destruct (Nat.eq_dec m (pp_mping0 R)) as [->|Hn0];
            [destruct Hpi0 as (mb0 & Em0 & _ & _ & _ & _ & _ & _ & _ & Is0 & Cm0 & _); rewrite Em0, Is0, Cm0; reflexivity|].
          destruct (Nat.eq_dec m (pp_mping1 R)) as [->|Hn1];
            [destruct Hpi1 as (mb1 & Em1 & _ & _ & _ & _ & _ & _ & _ & Is1 & Cm1 & _); rewrite Em1, Is1, Cm1; reflexivity|].
          rewrite Hmb_none by (first [exact Hn0 | exact Hn1 | intros s Hs; unfold pp_mfull, pp_mempty; lia]); reflexivity.
  Qed.

  Theorem pp_program_phased : thread_phased (pp_st0 rp) (pp_progs rp P).
  Proof.
    destruct pp_ksched_init as (tr1 & st1 & ks1 & p1 & Hk1 & Hli0).
    destruct (pp_ksched_turns 0 st1 ks1 p1 (pp_lock_inv_0_to_turn_0 st1 ks1 p1 Hli0))
      as (tr2 & st2 & ks2 & p2 & Hk2 & HinvT).
    destruct (pp_ksched_tail st2 ks2 p2 HinvT) as (tr3 & st3 & ks3 & p3 & Hk3 & Hemp & Hq).
    exists (tr1 ++ tr2 ++ tr3), st3, p3; repeat split; try assumption.
    apply pp_ksched_to_know with (ks1 := ks3).
    eapply pp_ksched_trans; [exact Hk1 | eapply pp_ksched_trans; [exact Hk2 | exact Hk3]].
  Qed.

  (** ** 6. Arbitrary-Interleaving Safety ([bridge_safe]) and Full Soundness ([pp_program_sound]) *)

  Lemma pp_step_outcome_of_step : forall st a st',
    epoch_step st a = Some st' -> epoch_step_outcome st a <> StepErr.
  Proof.
    intros st a st' H. rewrite epoch_step_outcome_compat in H.
    destruct (epoch_step_outcome st a); discriminate.
  Qed.

  Lemma pp_trywait_outcome_ok : forall st r m par el mb,
    act_wf st (ActMbarTryWait r m par el) = true ->
    es_mbars st m = Some mb ->
    mbar_visible_to (rs_vc (es_roles st r)) r mb = true ->
    (0 < mb_phase mb -> exists cvc, mb_completed_vcs mb (mb_phase mb - 1) = Some cvc) ->
    epoch_step_outcome st (ActMbarTryWait r m par el) <> StepErr.
  Proof.
    intros st r m par el mb Hwf_a Emb Hvis Hcvc.
    unfold epoch_step_outcome; rewrite Hwf_a; cbn [negb]; rewrite Emb, Hvis.
    destruct (Bool.eqb (Nat.odd (mb_phase mb)) par); [discriminate|].
    destruct (mb_phase mb) as [|ph'] eqn:Eph; [discriminate|].
    destruct (Hcvc ltac:(lia)) as [cvc Hc]; replace (S ph' - 1) with ph' in Hc by lia; rewrite Hc; discriminate.
  Qed.

  Lemma pp_sc_step_single : forall st r a,
    es_n_roles st = 3 -> es_role_threads st = pp_threads -> r < 3 ->
    is_sc_r r a = true ->
    (forall rg, a = ActScalarRegRead r rg \/ a = ActScalarRegWrite r rg -> reg_in_flight (es_roles st r) rg = false) ->
    exists st',
      epoch_step st a = Some st' /\
      es_n_roles st' = 3 /\ es_n_slots st' = es_n_slots st /\
      es_role_threads st' = pp_threads /\ es_slots st' = es_slots st /\
      es_mbars st' = es_mbars st /\ es_mbar_ids st' = es_mbar_ids st /\
      es_bars st' = es_bars st /\ es_syncs st' = es_syncs st /\ es_unfenced st' = es_unfenced st /\
      (forall q, q <> r -> es_roles st' q = es_roles st q) /\
      (forall q, rs_vc (es_roles st' q) = rs_vc (es_roles st q) /\
                 rs_wgmma_queue (es_roles st' q) = rs_wgmma_queue (es_roles st q) /\
                 rs_wgmma_pending_smem (es_roles st' q) = rs_wgmma_pending_smem (es_roles st q) /\
                 rs_wgmma_pending_regs (es_roles st' q) = rs_wgmma_pending_regs (es_roles st q)) /\
      (forall rg, In rg (rs_wgmma_touched_regs (es_roles st' r)) ->
        In rg (rs_wgmma_touched_regs (es_roles st r)) \/ a = ActScalarRegWrite r rg).
  Proof.
    intros st r a Hnr Hth Hr Hsc Hnif.
    assert (Hwf_a : act_wf st a = true) by (apply (pp_act_wf_sc st r a Hnr Hth Hr Hsc)).
    destruct a as [| |q rg|q rg| | | | | | | | | | | | | | | | | | | | | | |]; try discriminate;
      cbn [is_sc_r] in Hsc; apply Nat.eqb_eq in Hsc; subst q.
    - exists st; rewrite epoch_step_unfold_wf by exact Hwf_a; cbn [epoch_step_core];
        rewrite (Hnif rg (or_introl eq_refl)); repeat split; auto.
    - set (rs := es_roles st r).
      set (rs' := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs)
                    (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs) (nat_list_add rg (rs_wgmma_touched_regs rs))
                    (rs_bulk_queue rs) (rs_bulk_pending rs)).
      exists (upd_role st r rs'); rewrite epoch_step_unfold_wf by exact Hwf_a; cbn [epoch_step_core];
        rewrite (Hnif rg (or_intror eq_refl)).
      repeat (match goal with |- _ /\ _ => split end); try reflexivity; try assumption.
      + intros q Hq; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq q r) Hq); reflexivity.
      + intros q; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q r) as [->|]; repeat split; reflexivity.
      + intros rg0 Hin; cbn [es_roles upd_role] in Hin; rewrite Nat.eqb_refl in Hin; cbn [rs_wgmma_touched_regs rs'] in Hin;
          apply nat_list_add_in in Hin as [<-|H1]; [right; reflexivity | left; exact H1].
  Qed.

  (** *** 6a. Init-phase invariant (before [pp_bar0]) *)

  Inductive pp_prod_init_pc : Type :=
  | PIPre (pre : list epoch_action)
  | PIRingFull (k : nat)
  | PIRingEmpty (k : nat)
  | PIPing0
  | PIPing1
  | PIFence
  | PIBar.

  Definition pp_mbar_fresh (mb : mbar_record) (cnt : nat) (fenced : bool) (vc_prod : vclock) : Prop :=
    mb_init_arrivals mb = cnt /\ mb_init_role mb = pp_prod /\ mb_fenced_init mb = fenced /\
    (fenced = true -> mb_init_vc mb pp_prod <= vc_prod pp_prod) /\
    mb_phase mb = 0 /\ mb_arrived mb = 0 /\ mb_pending_tx mb = 0 /\
    mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\ mb_phase_slots mb = [].

  Definition pp_init_inv (st : epoch_state) (p : role_progs) : Prop :=
    es_n_roles st = 3 /\ es_n_slots st = ppr_n_slots rp /\
    es_role_threads st = pp_threads /\ es_unfenced st = [] /\
    es_bars st 0 = None /\
    (forall x, es_slots st x = mk_slot_record None [] VisNone OwnerNone) /\
    (forall r, r < 3 -> rs_wgmma_queue (es_roles st r) = [] /\
                        rs_wgmma_pending_smem (es_roles st r) = [] /\
                        rs_wgmma_pending_regs (es_roles st r) = []) /\
    (forall r, 3 <= r -> p r = []) /\
    (forall c, c < 2 -> exists pre, forallb (is_sc_r c) pre = true /\ p c = pre ++ [pp_bar0] ++ pp_role_main rp P c) /\
    exists ppc,
      match ppc with
      | PIPre pre =>
          forallb (is_sc_r pp_prod) pre = true /\
          p pp_prod = pre ++ pp_mbar_init_acts R ++ [pp_bar0] ++ pp_role_main rp P pp_prod /\
          (forall m, es_mbars st m = None)
      | PIRingFull k =>
          k < R /\
          p pp_prod = pp_mbar_inits_from k ++ [pp_bar0] ++ pp_role_main rp P pp_prod /\
          (forall s, s < k -> exists mbf mbe, es_mbars st (pp_mfull s) = Some mbf /\ es_mbars st (pp_mempty R s) = Some mbe /\
            pp_mbar_fresh mbf 1 false (rs_vc (es_roles st pp_prod)) /\ pp_mbar_fresh mbe 128 false (rs_vc (es_roles st pp_prod))) /\
          (forall m, (forall s, s < k -> m <> pp_mfull s /\ m <> pp_mempty R s) -> es_mbars st m = None)
      | PIRingEmpty k =>
          k < R /\
          p pp_prod = ActMbarInit pp_prod (pp_mempty R k) 128 :: pp_mbar_inits_from (S k) ++ [pp_bar0] ++ pp_role_main rp P pp_prod /\
          (forall s, s < k -> exists mbf mbe, es_mbars st (pp_mfull s) = Some mbf /\ es_mbars st (pp_mempty R s) = Some mbe /\
            pp_mbar_fresh mbf 1 false (rs_vc (es_roles st pp_prod)) /\ pp_mbar_fresh mbe 128 false (rs_vc (es_roles st pp_prod))) /\
          (exists mbf, es_mbars st (pp_mfull k) = Some mbf /\ pp_mbar_fresh mbf 1 false (rs_vc (es_roles st pp_prod))) /\
          (forall m, (forall s, s < k -> m <> pp_mfull s /\ m <> pp_mempty R s) -> m <> pp_mfull k -> es_mbars st m = None)
      | PIPing0 =>
          p pp_prod = [ActMbarInit pp_prod (pp_mping0 R) 128; ActMbarInit pp_prod (pp_mping1 R) 128; ActFenceMbarInit pp_prod; pp_bar0] ++ pp_role_main rp P pp_prod /\
          (forall s, s < R -> exists mbf mbe, es_mbars st (pp_mfull s) = Some mbf /\ es_mbars st (pp_mempty R s) = Some mbe /\
            pp_mbar_fresh mbf 1 false (rs_vc (es_roles st pp_prod)) /\ pp_mbar_fresh mbe 128 false (rs_vc (es_roles st pp_prod))) /\
          (forall m, (forall s, s < R -> m <> pp_mfull s /\ m <> pp_mempty R s) -> es_mbars st m = None)
      | PIPing1 =>
          p pp_prod = [ActMbarInit pp_prod (pp_mping1 R) 128; ActFenceMbarInit pp_prod; pp_bar0] ++ pp_role_main rp P pp_prod /\
          (forall s, s < R -> exists mbf mbe, es_mbars st (pp_mfull s) = Some mbf /\ es_mbars st (pp_mempty R s) = Some mbe /\
            pp_mbar_fresh mbf 1 false (rs_vc (es_roles st pp_prod)) /\ pp_mbar_fresh mbe 128 false (rs_vc (es_roles st pp_prod))) /\
          (exists mb0, es_mbars st (pp_mping0 R) = Some mb0 /\ pp_mbar_fresh mb0 128 false (rs_vc (es_roles st pp_prod))) /\
          (forall m, (forall s, s < R -> m <> pp_mfull s /\ m <> pp_mempty R s) -> m <> pp_mping0 R -> es_mbars st m = None)
      | PIFence =>
          p pp_prod = [ActFenceMbarInit pp_prod; pp_bar0] ++ pp_role_main rp P pp_prod /\
          (forall s, s < R -> exists mbf mbe, es_mbars st (pp_mfull s) = Some mbf /\ es_mbars st (pp_mempty R s) = Some mbe /\
            pp_mbar_fresh mbf 1 false (rs_vc (es_roles st pp_prod)) /\ pp_mbar_fresh mbe 128 false (rs_vc (es_roles st pp_prod))) /\
          (exists mb0, es_mbars st (pp_mping0 R) = Some mb0 /\ pp_mbar_fresh mb0 128 false (rs_vc (es_roles st pp_prod))) /\
          (exists mb1, es_mbars st (pp_mping1 R) = Some mb1 /\ pp_mbar_fresh mb1 128 false (rs_vc (es_roles st pp_prod))) /\
          (forall m, (forall s, s < R -> m <> pp_mfull s /\ m <> pp_mempty R s) -> m <> pp_mping0 R -> m <> pp_mping1 R -> es_mbars st m = None)
      | PIBar =>
          p pp_prod = pp_bar0 :: pp_role_main rp P pp_prod /\
          (forall s, s < R -> exists mbf mbe, es_mbars st (pp_mfull s) = Some mbf /\ es_mbars st (pp_mempty R s) = Some mbe /\
            pp_mbar_fresh mbf 1 true (rs_vc (es_roles st pp_prod)) /\ pp_mbar_fresh mbe 128 true (rs_vc (es_roles st pp_prod))) /\
          (exists mb0, es_mbars st (pp_mping0 R) = Some mb0 /\ pp_mbar_fresh mb0 128 true (rs_vc (es_roles st pp_prod))) /\
          (exists mb1, es_mbars st (pp_mping1 R) = Some mb1 /\ pp_mbar_fresh mb1 128 true (rs_vc (es_roles st pp_prod))) /\
          (forall m, (forall s, s < R -> m <> pp_mfull s /\ m <> pp_mempty R s) -> m <> pp_mping0 R -> m <> pp_mping1 R -> es_mbars st m = None)
      end.

  (** *** 6b. Main-phase invariant (after [pp_bar0]) *)

  Inductive pp_prod_pc : Type :=
  | PPPre (gp : nat) (pre : list epoch_action)
  | PPMid (gp : nat) (mid : list epoch_action)
  | PPTma (gp : nat) (rem : list slot_id)
  | PPPost (gp : nat) (post : list epoch_action)
  | PPTailPre (pre : list epoch_action)
  | PPTailBar
  | PPTailPost (post : list epoch_action).

  Definition pp_prod_g_end (ppc : pp_prod_pc) : nat :=
    match ppc with
    | PPPre gp _ | PPMid gp _ => gp
    | PPTma gp _ | PPPost gp _ => S gp
    | PPTailPre _ | PPTailBar | PPTailPost _ => N
    end.

  Inductive pp_idle_pc : Type :=
  | CIWait (pre : list epoch_action)
  | CITailPre (pre : list epoch_action)
  | CITailBar
  | CITailPost (post : list epoch_action).

  Inductive pp_act_pc : Type :=
  | CAWait (pre : list epoch_action)
  | CAChkPre (ck : nat) (pre : list epoch_action)
  | CAFence (ck : nat)
  | CAIss (ck : nat) (iss : list epoch_action)
  | CAMid (ck : nat) (mid : list epoch_action)
  | CAWaitPrev (ck : nat)
  | CAArrPrev (ck : nat)
  | CADrainWait
  | CADrainArrEmpty
  | CADrainArrPing.

  Definition pp_act_g_arr (base_g : nat) (apc : pp_act_pc) : nat :=
    match apc with
    | CAWait _ => base_g
    | CAChkPre ck _ | CAFence ck | CAIss ck _ | CAMid ck _ | CAWaitPrev ck | CAArrPrev ck =>
        if ck =? 0 then base_g else base_g + ck - 1
    | CADrainWait | CADrainArrEmpty => base_g + C - 1
    | CADrainArrPing => base_g + C
    end.

  Definition pp_act_ret_s (base_g : nat) (apc : pp_act_pc) : option nat :=
    match apc with
    | CAArrPrev ck => Some ((base_g + ck - 1) mod R)
    | CADrainArrEmpty => Some ((base_g + C - 1) mod R)
    | _ => None
    end.

  Definition pp_stage_writer_hb (st : epoch_state) (c s : nat) : Prop :=
    forall x, In x (ppr_stage_slots rp s) ->
      exists we, sl_writer (es_slots st x) = Some (pp_env_role, we) /\ we <= rs_vc (es_roles st c) pp_env_role.

  Definition pp_safe_ping_inv (st : epoch_state) (m ph : nat) : Prop :=
    exists mb,
      es_mbars st m = Some mb /\
      mb_init_arrivals mb = 128 /\ mb_init_role mb = pp_prod /\ mb_fenced_init mb = true /\
      (forall r, r < 3 -> mb_init_vc mb pp_prod <= rs_vc (es_roles st r) pp_prod) /\
      mb_phase mb = ph /\ mb_arrived mb = 0 /\ mb_pending_tx mb = 0 /\
      mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\ mb_phase_slots mb = [] /\
      (0 < ph -> exists cvc, mb_completed_vcs mb (ph - 1) = Some cvc).

  (** Per-stage safety invariant for stage [s < R], given producer end [g_p_end],
      consumer arrival count [g_c_arr], active TMA-issuing suffix [iss_rem], and
      optional retiring stage [ret_s]. *)
  Definition pp_safe_stage_inv (st : epoch_state) (g_p_end g_c_arr : nat)
      (iss_rem : option (list slot_id)) (ret_s : option nat) (s : nat) : Prop :=
    let qp := rev_of R g_p_end s in
    let qc := rev_of R g_c_arr s in
    let L := length (ppr_stage_slots rp s) in
    qc <= qp /\ qp <= S qc /\
    exists mbf mbe,
      es_mbars st (pp_mfull s) = Some mbf /\ es_mbars st (pp_mempty R s) = Some mbe /\
      mb_init_arrivals mbf = 1 /\ mb_init_arrivals mbe = 128 /\
      mb_init_role mbf = pp_prod /\ mb_init_role mbe = pp_prod /\
      mb_fenced_init mbf = true /\ mb_fenced_init mbe = true /\
      (forall r, r < 3 -> mb_init_vc mbf pp_prod <= rs_vc (es_roles st r) pp_prod /\
                          mb_init_vc mbe pp_prod <= rs_vc (es_roles st r) pp_prod) /\
      mb_phase mbe = qc /\ mb_arrived mbe = 0 /\ mb_pending_tx mbe = 0 /\
      mb_issued_tmas mbe = 0 /\ mb_completed_tmas mbe = 0 /\ mb_phase_slots mbe = [] /\
      (0 < qc -> exists cvc_e, mb_completed_vcs mbe (qc - 1) = Some cvc_e /\
        (qp = qc -> forall x, In x (ppr_stage_slots rp s) -> slot_writable_by cvc_e (es_slots st x) = true)) /\
      (if qp =? qc then
         iss_rem = None /\ ret_s <> Some s /\
         mb_phase mbf = qc /\ mb_arrived mbf = 0 /\ mb_pending_tx mbf = 0 /\
         mb_issued_tmas mbf = 0 /\ mb_completed_tmas mbf = 0 /\ mb_phase_slots mbf = [] /\
         (0 < qc -> exists cvc_f, mb_completed_vcs mbf (qc - 1) = Some cvc_f) /\
         (forall x, In x (ppr_stage_slots rp s) ->
           sl_owner (es_slots st x) = OwnerNone /\ sl_proxy (es_slots st x) <> VisGeneric /\
           owner_eq_wgmma pcrp st x OwnerNone /\
           (qc = 0 -> sl_writer (es_slots st x) = None /\ sl_readers (es_slots st x) = []))
       else
         (mb_phase mbf = S qc /\ iss_rem = None /\
          mb_arrived mbf = 0 /\ mb_pending_tx mbf = 0 /\
          mb_issued_tmas mbf = 0 /\ mb_completed_tmas mbf = 0 /\ mb_phase_slots mbf = [] /\
          exists cvc_f we,
            mb_completed_vcs mbf qc = Some cvc_f /\ we <= cvc_f pp_env_role /\
            we <= rs_vc (es_roles st pp_env_role) pp_env_role /\
            (forall x, In x (ppr_stage_slots rp s) ->
              sl_writer (es_slots st x) = Some (pp_env_role, we) /\
              sl_proxy (es_slots st x) = VisBoth /\
              owner_eq_wgmma pcrp st x (sl_owner (es_slots st x)) /\
              (ret_s <> Some s -> sl_readers (es_slots st x) = [])))
         \/
         (mb_phase mbf = qc /\ ret_s <> Some s /\ mb_arrived mbf = 1 /\
          1 <= mb_pending_tx mbf /\ mb_pending_tx mbf + mb_completed_tmas mbf = L /\
          mb_completed_tmas mbf <= mb_issued_tmas mbf /\
          (0 < qc -> exists cvc_f, mb_completed_vcs mbf (qc - 1) = Some cvc_f) /\
          (forall x, In x (mb_phase_slots mbf) -> In x (ppr_stage_slots rp s)) /\
          match iss_rem with
          | None =>
              mb_issued_tmas mbf = L /\
              (forall x, In x (ppr_stage_slots rp s) -> In x (mb_phase_slots mbf) /\ sl_owner (es_slots st x) = OwnerTma (pp_mfull s) qc)
          | Some rem =>
              rem <> [] /\ NoDup rem /\ Forall (fun x => In x (ppr_stage_slots rp s)) rem /\
              mb_issued_tmas mbf + length rem = L /\
              (forall x, In x (ppr_stage_slots rp s) ->
                if nat_in_list x rem then
                  sl_owner (es_slots st x) = OwnerNone /\ sl_proxy (es_slots st x) <> VisGeneric /\
                  slot_writable_by (rs_vc (es_roles st pp_prod)) (es_slots st x) = true
                else In x (mb_phase_slots mbf) /\ sl_owner (es_slots st x) = OwnerTma (pp_mfull s) qc)
          end /\
          (forall r x, r < 2 -> In x (ppr_stage_slots rp s) -> occ (wgq_of (es_roles st r)) x = 0))).

  Definition pp_prod_pc_inv (st : epoch_state) (p : role_progs) (g_c_arr : nat) (ppc : pp_prod_pc) : Prop :=
    match ppc with
    | PPPre gp pre =>
        gp < N /\ forallb (is_sc_r pp_prod) pre = true /\
        let s := gp mod R in let q := gp / R in
        p pp_prod = pre ++ [ActMbarTryWait pp_prod (pp_mempty R s) (negb (Nat.odd q)) true] ++
                    ppp_mid (pp_prod_ch P gp) ++
                    [ActMbarExpectTx pp_prod (pp_mfull s) (length (ppr_stage_slots rp s)) true] ++
                    map (fun x => ActMbarTmaIssue pp_prod (pp_mfull s) [x]) (ppr_stage_slots rp s) ++
                    ppp_post (pp_prod_ch P gp) ++ pp_prod_from (S gp) ++ pp_role_tail rp P pp_prod
    | PPMid gp mid =>
        gp < N /\ forallb (is_sc_r pp_prod) mid = true /\
        let s := gp mod R in let q := gp / R in
        rev_of R g_c_arr s = q /\
        (forall x, In x (ppr_stage_slots rp s) -> slot_writable_by (rs_vc (es_roles st pp_prod)) (es_slots st x) = true) /\
        p pp_prod = mid ++
                    [ActMbarExpectTx pp_prod (pp_mfull s) (length (ppr_stage_slots rp s)) true] ++
                    map (fun x => ActMbarTmaIssue pp_prod (pp_mfull s) [x]) (ppr_stage_slots rp s) ++
                    ppp_post (pp_prod_ch P gp) ++ pp_prod_from (S gp) ++ pp_role_tail rp P pp_prod
    | PPTma gp rem =>
        gp < N /\ rem <> [] /\
        let s := gp mod R in
        p pp_prod = map (fun x => ActMbarTmaIssue pp_prod (pp_mfull s) [x]) rem ++
                    ppp_post (pp_prod_ch P gp) ++ pp_prod_from (S gp) ++ pp_role_tail rp P pp_prod
    | PPPost gp post =>
        gp < N /\ post <> [] /\ forallb (is_sc_r pp_prod) post = true /\
        p pp_prod = post ++ pp_prod_from (S gp) ++ pp_role_tail rp P pp_prod
    | PPTailPre pre =>
        pre <> [] /\ forallb (is_sc_r pp_prod) pre = true /\
        p pp_prod = pre ++ (if ppr_trailing_bar rp then [pp_bar0] else []) ++ pp_tail_post P pp_prod
    | PPTailBar =>
        ppr_trailing_bar rp = true /\ p pp_prod = pp_bar0 :: pp_tail_post P pp_prod
    | PPTailPost post =>
        forallb (is_sc_r pp_prod) post = true /\ p pp_prod = post
    end.

  Definition pp_idle_pc_inv (st : epoch_state) (p : role_progs) (c t_next : nat) (ipc : pp_idle_pc) : Prop :=
    rs_wgmma_queue (es_roles st c) = [] /\
    rs_wgmma_pending_smem (es_roles st c) = [] /\
    rs_wgmma_pending_regs (es_roles st c) = [] /\
    match ipc with
    | CIWait pre =>
        t_next < T /\ forallb (is_sc_r c) pre = true /\
        let base_g := (2 * t_next + c) * C in
        let m_wait := pp_ping_of (1 - c) in
        let par_wait := if c =? 0 then Nat.odd (t_next - 1) else Nat.odd t_next in
        (c = 0 -> 0 < t_next) /\
        p c = pre ++ [ActMbarTryWait c m_wait par_wait false] ++
              flat_map (fun ck => pp_cons_chunk_acts rp c (base_g + ck) (negb (ck =? 0)) (ppt_chunks (pp_tile P c t_next) ck)) (seq 0 C) ++
              [ActWgmmaWait c 0; ActMbarArrive c (pp_mempty R ((base_g + C - 1) mod R)) 1 false; ActMbarArrive c (pp_ping_of c) 1 false] ++
              ppt_epi (pp_tile P c t_next) ++ pp_cons_tiles_from c (S t_next) ++ pp_role_tail rp P c
    | CITailPre pre =>
        t_next = T /\ pre <> [] /\ forallb (is_sc_r c) pre = true /\
        p c = pre ++ (if ppr_trailing_bar rp then [pp_bar0] else []) ++ pp_tail_post P c
    | CITailBar =>
        t_next = T /\ ppr_trailing_bar rp = true /\ p c = pp_bar0 :: pp_tail_post P c
    | CITailPost post =>
        t_next = T /\ forallb (is_sc_r c) post = true /\ p c = post
    end.

  Definition pp_act_pc_inv (st : epoch_state) (p : role_progs) (turn g_p_end : nat) (apc : pp_act_pc) : Prop :=
    let c := turn mod 2 in
    let t := turn / 2 in
    let base_g := turn * C in
    let tail_after_chunks :=
      [ActWgmmaWait c 0; ActMbarArrive c (pp_mempty R ((base_g + C - 1) mod R)) 1 false; ActMbarArrive c (pp_ping_of c) 1 false] ++
      ppt_epi (pp_tile P c t) ++ pp_cons_tiles_from c (S t) ++ pp_role_tail rp P c in
    let chunks_from (k : nat) :=
      flat_map (fun j => pp_cons_chunk_acts rp c (base_g + j) (negb (j =? 0)) (ppt_chunks (pp_tile P c t) j)) (seq k (C - k)) in
    (forall grp, In grp (rs_wgmma_queue (es_roles st c)) -> forall rg, In rg (wg_regs grp) -> In rg AR) /\
    (forall rg, In rg (rs_wgmma_pending_regs (es_roles st c)) -> In rg AR) /\
    match apc with
    | CAWait pre =>
        0 < turn /\ forallb (is_sc_r c) pre = true /\
        rs_wgmma_queue (es_roles st c) = [] /\ rs_wgmma_pending_smem (es_roles st c) = [] /\ rs_wgmma_pending_regs (es_roles st c) = [] /\
        let m_wait := pp_ping_of (1 - c) in
        let par_wait := if c =? 0 then Nat.odd (t - 1) else Nat.odd t in
        p c = pre ++ [ActMbarTryWait c m_wait par_wait false] ++ chunks_from 0 ++ tail_after_chunks
    | CAChkPre ck pre =>
        ck < C /\ forallb (if ck =? 0 then is_sc_r c else is_scx_r AR c) pre = true /\
        rs_wgmma_pending_smem (es_roles st c) = [] /\ rs_wgmma_pending_regs (es_roles st c) = [] /\
        let g := base_g + ck in let s := g mod R in let q := g / R in
        let sp := (g - 1) mod R in let qp_prev := (g - 1) / R in
        (if ck =? 0 then rs_wgmma_queue (es_roles st c) = []
         else rev_of R g_p_end sp = S qp_prev /\
              (exists mbf_p, es_mbars st (pp_mfull sp) = Some mbf_p /\ mb_phase mbf_p = S qp_prev) /\
              pp_stage_writer_hb st c sp /\
              exists grp_p, rs_wgmma_queue (es_roles st c) = [grp_p] /\
                (forall x, In x (wg_smem_slots grp_p) -> In x (ppr_stage_slots rp sp))) /\
        let ch := ppt_chunks (pp_tile P c t) ck in
        p c = pre ++ [ActMbarTryWait c (pp_mfull s) (Nat.odd q) false; ActWgmmaFence c] ++
              ppc_c_iss ch ++ [ActWgmmaCommit c] ++ ppc_c_mid ch ++
              (if negb (ck =? 0) then [ActWgmmaWait c 1; ActMbarArrive c (pp_mempty R sp) 1 false] else []) ++
              chunks_from (S ck) ++ tail_after_chunks
    | CAFence ck =>
        ck < C /\
        rs_wgmma_pending_smem (es_roles st c) = [] /\ rs_wgmma_pending_regs (es_roles st c) = [] /\
        let g := base_g + ck in let s := g mod R in let q := g / R in
        let sp := (g - 1) mod R in let qp_prev := (g - 1) / R in
        (if ck =? 0 then rs_wgmma_queue (es_roles st c) = []
         else rev_of R g_p_end sp = S qp_prev /\
              (exists mbf_p, es_mbars st (pp_mfull sp) = Some mbf_p /\ mb_phase mbf_p = S qp_prev) /\
              pp_stage_writer_hb st c sp /\
              exists grp_p, rs_wgmma_queue (es_roles st c) = [grp_p] /\
                (forall x, In x (wg_smem_slots grp_p) -> In x (ppr_stage_slots rp sp))) /\
        rev_of R g_p_end s = S q /\
        (exists mbf, es_mbars st (pp_mfull s) = Some mbf /\ mb_phase mbf = S q) /\
        pp_stage_writer_hb st c s /\
        let ch := ppt_chunks (pp_tile P c t) ck in
        p c = [ActWgmmaFence c] ++ ppc_c_iss ch ++ [ActWgmmaCommit c] ++ ppc_c_mid ch ++
              (if negb (ck =? 0) then [ActWgmmaWait c 1; ActMbarArrive c (pp_mempty R sp) 1 false] else []) ++
              chunks_from (S ck) ++ tail_after_chunks
    | CAIss ck iss =>
        ck < C /\
        let g := base_g + ck in let s := g mod R in let q := g / R in
        let sp := (g - 1) mod R in let qp_prev := (g - 1) / R in
        forallb (pp_is_iss_r rp c s) iss = true /\
        (forall rg, In rg (rs_wgmma_touched_regs (es_roles st c)) -> ~ In rg AR) /\
        (forall x, In x (rs_wgmma_pending_smem (es_roles st c)) -> In x (ppr_stage_slots rp s)) /\
        (if ck =? 0 then rs_wgmma_queue (es_roles st c) = []
         else rev_of R g_p_end sp = S qp_prev /\
              (exists mbf_p, es_mbars st (pp_mfull sp) = Some mbf_p /\ mb_phase mbf_p = S qp_prev) /\
              pp_stage_writer_hb st c sp /\
              exists grp_p, rs_wgmma_queue (es_roles st c) = [grp_p] /\
                (forall x, In x (wg_smem_slots grp_p) -> In x (ppr_stage_slots rp sp))) /\
        rev_of R g_p_end s = S q /\
        (exists mbf, es_mbars st (pp_mfull s) = Some mbf /\ mb_phase mbf = S q) /\
        pp_stage_writer_hb st c s /\
        let ch := ppt_chunks (pp_tile P c t) ck in
        p c = iss ++ [ActWgmmaCommit c] ++ ppc_c_mid ch ++
              (if negb (ck =? 0) then [ActWgmmaWait c 1; ActMbarArrive c (pp_mempty R sp) 1 false] else []) ++
              chunks_from (S ck) ++ tail_after_chunks
    | CAMid ck mid =>
        ck < C /\ mid <> [] /\ forallb (is_scx_r AR c) mid = true /\
        rs_wgmma_pending_smem (es_roles st c) = [] /\ rs_wgmma_pending_regs (es_roles st c) = [] /\
        let g := base_g + ck in let s := g mod R in let q := g / R in
        let sp := (g - 1) mod R in let qp_prev := (g - 1) / R in
        (if ck =? 0 then exists grp_c, rs_wgmma_queue (es_roles st c) = [grp_c] /\
              (forall x, In x (wg_smem_slots grp_c) -> In x (ppr_stage_slots rp s))
         else rev_of R g_p_end sp = S qp_prev /\
              (exists mbf_p, es_mbars st (pp_mfull sp) = Some mbf_p /\ mb_phase mbf_p = S qp_prev) /\
              pp_stage_writer_hb st c sp /\
              exists grp_p grp_c, rs_wgmma_queue (es_roles st c) = [grp_p; grp_c] /\
                (forall x, In x (wg_smem_slots grp_p) -> In x (ppr_stage_slots rp sp)) /\
                (forall x, In x (wg_smem_slots grp_c) -> In x (ppr_stage_slots rp s))) /\
        rev_of R g_p_end s = S q /\
        (exists mbf, es_mbars st (pp_mfull s) = Some mbf /\ mb_phase mbf = S q) /\
        pp_stage_writer_hb st c s /\
        p c = mid ++
              (if negb (ck =? 0) then [ActWgmmaWait c 1; ActMbarArrive c (pp_mempty R sp) 1 false] else []) ++
              chunks_from (S ck) ++ tail_after_chunks
    | CAWaitPrev ck =>
        1 <= ck /\ ck < C /\
        rs_wgmma_pending_smem (es_roles st c) = [] /\ rs_wgmma_pending_regs (es_roles st c) = [] /\
        let g := base_g + ck in let s := g mod R in let q := g / R in
        let sp := (g - 1) mod R in let qp_prev := (g - 1) / R in
        rev_of R g_p_end sp = S qp_prev /\
        (exists mbf_p, es_mbars st (pp_mfull sp) = Some mbf_p /\ mb_phase mbf_p = S qp_prev) /\
        pp_stage_writer_hb st c sp /\
        (exists grp_p grp_c, rs_wgmma_queue (es_roles st c) = [grp_p; grp_c] /\
          (forall x, In x (wg_smem_slots grp_p) -> In x (ppr_stage_slots rp sp)) /\
          (forall x, In x (wg_smem_slots grp_c) -> In x (ppr_stage_slots rp s))) /\
        rev_of R g_p_end s = S q /\
        (exists mbf, es_mbars st (pp_mfull s) = Some mbf /\ mb_phase mbf = S q) /\
        pp_stage_writer_hb st c s /\
        p c = ActWgmmaWait c 1 :: ActMbarArrive c (pp_mempty R sp) 1 false :: chunks_from (S ck) ++ tail_after_chunks
    | CAArrPrev ck =>
        1 <= ck /\ ck < C /\
        rs_wgmma_pending_smem (es_roles st c) = [] /\ rs_wgmma_pending_regs (es_roles st c) = [] /\
        let g := base_g + ck in let s := g mod R in let q := g / R in
        let sp := (g - 1) mod R in let qp_prev := (g - 1) / R in
        rev_of R g_p_end sp = S qp_prev /\
        (exists mbf_p, es_mbars st (pp_mfull sp) = Some mbf_p /\ mb_phase mbf_p = S qp_prev) /\
        (exists grp_c, rs_wgmma_queue (es_roles st c) = [grp_c] /\
          (forall x, In x (wg_smem_slots grp_c) -> In x (ppr_stage_slots rp s))) /\
        rev_of R g_p_end s = S q /\
        (exists mbf, es_mbars st (pp_mfull s) = Some mbf /\ mb_phase mbf = S q) /\
        pp_stage_writer_hb st c s /\
        (forall x, In x (ppr_stage_slots rp sp) ->
          sl_owner (es_slots st x) = OwnerNone /\
          forall rr re, In (rr, re) (sl_readers (es_slots st x)) -> rr = c /\ re <= rs_vc (es_roles st c) c) /\
        p c = ActMbarArrive c (pp_mempty R sp) 1 false :: chunks_from (S ck) ++ tail_after_chunks
    | CADrainWait =>
        rs_wgmma_pending_smem (es_roles st c) = [] /\ rs_wgmma_pending_regs (es_roles st c) = [] /\
        let glast := base_g + C - 1 in let slast := glast mod R in let qlast := glast / R in
        rev_of R g_p_end slast = S qlast /\
        (exists mbf_l, es_mbars st (pp_mfull slast) = Some mbf_l /\ mb_phase mbf_l = S qlast) /\
        pp_stage_writer_hb st c slast /\
        (exists grp_last, rs_wgmma_queue (es_roles st c) = [grp_last] /\
          (forall x, In x (wg_smem_slots grp_last) -> In x (ppr_stage_slots rp slast))) /\
        p c = tail_after_chunks
    | CADrainArrEmpty =>
        rs_wgmma_queue (es_roles st c) = [] /\ rs_wgmma_pending_smem (es_roles st c) = [] /\ rs_wgmma_pending_regs (es_roles st c) = [] /\
        let glast := base_g + C - 1 in let slast := glast mod R in let qlast := glast / R in
        rev_of R g_p_end slast = S qlast /\
        (exists mbf_l, es_mbars st (pp_mfull slast) = Some mbf_l /\ mb_phase mbf_l = S qlast) /\
        (forall x, In x (ppr_stage_slots rp slast) ->
          sl_owner (es_slots st x) = OwnerNone /\
          forall rr re, In (rr, re) (sl_readers (es_slots st x)) -> rr = c /\ re <= rs_vc (es_roles st c) c) /\
        p c = [ActMbarArrive c (pp_mempty R slast) 1 false; ActMbarArrive c (pp_ping_of c) 1 false] ++
              ppt_epi (pp_tile P c t) ++ pp_cons_tiles_from c (S t) ++ pp_role_tail rp P c
    | CADrainArrPing =>
        rs_wgmma_queue (es_roles st c) = [] /\ rs_wgmma_pending_smem (es_roles st c) = [] /\ rs_wgmma_pending_regs (es_roles st c) = [] /\
        p c = [ActMbarArrive c (pp_ping_of c) 1 false] ++
              ppt_epi (pp_tile P c t) ++ pp_cons_tiles_from c (S t) ++ pp_role_tail rp P c
    end.

  Definition pp_main_inv (st : epoch_state) (p : role_progs) : Prop :=
    es_n_roles st = 3 /\ es_n_slots st = ppr_n_slots rp /\
    es_role_threads st = pp_threads /\ es_unfenced st = [] /\
    es_bars st 0 = Some (pp_all_roles, pp_total_threads) /\
    (forall r, 3 <= r -> p r = []) /\
    rs_wgmma_queue (es_roles st pp_prod) = [] /\
    rs_wgmma_pending_smem (es_roles st pp_prod) = [] /\
    rs_wgmma_pending_regs (es_roles st pp_prod) = [] /\
    exists turn ppc g_c_arr ret_s,
      let t0 := (turn + 1) / 2 in
      let t1 := turn / 2 in
      let g_p_end := pp_prod_g_end ppc in
      turn <= 2 * T /\
      g_c_arr <= g_p_end /\ g_p_end <= g_c_arr + R /\
      pp_safe_ping_inv st (pp_mping0 R) t0 /\
      pp_safe_ping_inv st (pp_mping1 R) t1 /\
      (forall m, (forall s, s < R -> m <> pp_mfull s /\ m <> pp_mempty R s) ->
        m <> pp_mping0 R -> m <> pp_mping1 R -> es_mbars st m = None) /\
      pp_prod_pc_inv st p g_c_arr ppc /\
      (forall s, s < R ->
        pp_safe_stage_inv st g_p_end g_c_arr
          (match ppc with PPTma gp rem => if s =? gp mod R then Some rem else None | _ => None end)
          ret_s s) /\
      (if turn <? 2 * T then
         let c := turn mod 2 in let ci := 1 - c in
         let ti := if ci =? 0 then t0 else t1 in
         exists apc ipc,
           g_c_arr = pp_act_g_arr (turn * C) apc /\
           ret_s = pp_act_ret_s (turn * C) apc /\
           pp_act_pc_inv st p turn g_p_end apc /\
           pp_idle_pc_inv st p ci ti ipc
       else
         g_c_arr = N /\ ret_s = None /\
         exists ipc0 ipc1,
           pp_idle_pc_inv st p 0 T ipc0 /\
           pp_idle_pc_inv st p 1 T ipc1).

  Definition pp_safe_inv (st : epoch_state) (p : role_progs) : Prop :=
    pp_init_inv st p \/ pp_main_inv st p.

  (** *** 6c. Section 6 helpers and init-phase step preservation *)

  Let Hne_s : forall s, s < R -> ppr_stage_slots rp s <> [] :=
    fun s Hs => proj1 (ppr_Hslots_ok rp Hwf s Hs).
  Let Hnd_s : forall s, s < R -> NoDup (ppr_stage_slots rp s) :=
    fun s Hs => proj1 (proj2 (ppr_Hslots_ok rp Hwf s Hs)).
  Let Hdisj_s := ppr_Hslots_disj rp Hwf.
  Let Hbound_s : forall s x, s < R -> In x (ppr_stage_slots rp s) -> x < ppr_n_slots rp :=
    pp_stage_slots_in.
  Let Hini_ok := proj1 (proj2 Hpok).
  Let Hpch_ok := proj1 (proj2 (proj2 Hpok)).
  Let Htl_ok := proj1 (proj2 (proj2 (proj2 Hpok))).
  Let Htpre_ok := proj1 (proj2 (proj2 (proj2 (proj2 Hpok)))).
  Let Htpost_ok := proj2 (proj2 (proj2 (proj2 (proj2 Hpok)))).

  Lemma pp_mbar_fresh_false_vc : forall mb cnt vc1 vc2,
    pp_mbar_fresh mb cnt false vc1 -> pp_mbar_fresh mb cnt false vc2.
  Proof.
    intros mb cnt vc1 vc2 (A1 & A2 & A3 & _ & A5 & A6 & A7 & A8 & A9 & A10).
    unfold pp_mbar_fresh; repeat (match goal with |- _ /\ _ => split end); try assumption; discriminate.
  Qed.

  Lemma pp_slot_writable_by_mono : forall vc1 vc2 sl,
    (forall r, vc1 r <= vc2 r) ->
    slot_writable_by vc1 sl = true ->
    slot_writable_by vc2 sl = true.
  Proof.
    intros vc1 vc2 sl Hle Hw. unfold slot_writable_by in Hw |- *.
    rewrite !andb_true_iff in Hw |- *. destruct Hw as [[Ho Hwr] Hrd].
    split; [split; [exact Ho | eapply slot_writer_hb_mono; eassumption]
           |eapply slot_readers_hb_mono; eassumption].
  Qed.

  Lemma pp_stage_prev_neq : forall g, 1 <= g -> (g - 1) mod R <> g mod R.
  Proof.
    intros g Hg Heq.
    pose proof (Nat.div_mod (g - 1) R ltac:(lia)) as H1.
    pose proof (Nat.div_mod g R ltac:(lia)) as H2.
    pose proof (Nat.mod_upper_bound (g - 1) R ltac:(lia)) as Hb1.
    assert (Hd : R * (g / R) = R * ((g - 1) / R) + 1) by lia.
    assert (Hq : (g / R) = ((g - 1) / R) \/ S ((g - 1) / R) <= g / R \/ S (g / R) <= (g - 1) / R) by lia.
    destruct Hq as [Hq|[Hq|Hq]]; nia.
  Qed.

  Lemma pp_rev_of_mono : forall a b s, a <= b -> rev_of R a s <= rev_of R b s.
  Proof.
    intros a b s Hle. unfold rev_of.
    pose proof (Nat.div_mod a R ltac:(lia)). pose proof (Nat.div_mod b R ltac:(lia)).
    pose proof (Nat.mod_upper_bound a R ltac:(lia)). pose proof (Nat.mod_upper_bound b R ltac:(lia)).
    destruct (Nat.ltb_spec s (a mod R)), (Nat.ltb_spec s (b mod R)); nia.
  Qed.

  Lemma pp_rev_of_add_R : forall a s, s < R -> rev_of R (a + R) s = S (rev_of R a s).
  Proof.
    intros a s Hs. unfold rev_of.
    replace (a + R) with (a + 1 * R) by lia.
    rewrite Nat.div_add, Nat.Div0.mod_add by lia. lia.
  Qed.

  Lemma pp_rev_of_step_bounds : forall a b,
    a <= b -> b <= a + R ->
    forall s, s < R -> rev_of R a s <= rev_of R b s /\ rev_of R b s <= S (rev_of R a s).
  Proof.
    intros a b H1 H2 s Hs. split.
    - apply pp_rev_of_mono; exact H1.
    - rewrite <- (pp_rev_of_add_R a s Hs). apply pp_rev_of_mono; exact H2.
  Qed.

  Lemma pp_rev_of_eq_lt_add_R : forall a gp,
    rev_of R a (gp mod R) = gp / R -> S gp <= a + R.
  Proof.
    intros a gp Heq.
    destruct (le_lt_dec (a + R) gp) as [Hge|Hlt]; [|lia].
    pose proof (pp_rev_of_mono (a + R) gp (gp mod R) Hge) as Hm.
    rewrite pp_rev_of_add_R in Hm by (apply Nat.mod_upper_bound; lia).
    rewrite rev_of_at in Hm by lia. lia.
  Qed.

  Lemma pp_rev_of_S_le_g : forall g b,
    rev_of R b (g mod R) = S (g / R) -> S g <= b.
  Proof.
    intros g b Heq.
    destruct (le_lt_dec (S g) b) as [Hle|Hlt]; [exact Hle|].
    assert (Hbg : b <= g) by lia.
    pose proof (pp_rev_of_mono b g (g mod R) Hbg) as Hm.
    rewrite rev_of_at in Hm by lia. lia.
  Qed.

  Lemma pp_rev_of_at_other : forall g s, s < R -> s <> g mod R -> rev_of R (S g) s = rev_of R g s.
  Proof.
    intros g s Hs Hneq. rewrite rev_of_succ by lia.
    rewrite (proj2 (Nat.eqb_neq s (g mod R)) Hneq). reflexivity.
  Qed.

  Lemma pp_rev_of_at_same : forall g, rev_of R (S g) (g mod R) = S (g / R).
  Proof.
    intros g. rewrite rev_of_succ by (try lia; apply Nat.mod_upper_bound; lia).
    rewrite Nat.eqb_refl, rev_of_at by lia. reflexivity.
  Qed.

  Lemma pp_safe_ping_preserve : forall st1 st2 m ph,
    es_mbars st2 m = es_mbars st1 m ->
    (forall r, r < 3 -> rs_vc (es_roles st1 r) pp_prod <= rs_vc (es_roles st2 r) pp_prod) ->
    pp_safe_ping_inv st1 m ph ->
    pp_safe_ping_inv st2 m ph.
  Proof.
    intros st1 st2 m ph Hmb Hvc [mb (Emb & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11)].
    exists mb. rewrite Hmb, Emb. repeat split; try assumption.
    intros r Hr. specialize (H4 r Hr). specialize (Hvc r Hr). lia.
  Qed.

  Lemma pp_safe_stage_preserve : forall st1 st2 g_p g_c iss_rem ret_s s,
    es_mbars st2 (pp_mfull s) = es_mbars st1 (pp_mfull s) ->
    es_mbars st2 (pp_mempty R s) = es_mbars st1 (pp_mempty R s) ->
    (forall x, In x (ppr_stage_slots rp s) -> es_slots st2 x = es_slots st1 x) ->
    (forall r, r < 3 -> rs_vc (es_roles st1 r) pp_prod <= rs_vc (es_roles st2 r) pp_prod) ->
    (forall q, rs_vc (es_roles st1 pp_prod) q <= rs_vc (es_roles st2 pp_prod) q) ->
    rs_vc (es_roles st1 pp_env_role) pp_env_role <= rs_vc (es_roles st2 pp_env_role) pp_env_role ->
    (forall r x, r < 2 -> In x (ppr_stage_slots rp s) -> occ (wgq_of (es_roles st2 r)) x = occ (wgq_of (es_roles st1 r)) x) ->
    pp_safe_stage_inv st1 g_p g_c iss_rem ret_s s ->
    pp_safe_stage_inv st2 g_p g_c iss_rem ret_s s.
  Proof.
    intros st1 st2 g_p g_c iss_rem ret_s s Hmf Hme Hsl Hvc Hvc_p Hvc_env Hocc
      (Hle1 & Hle2 & mbf & mbe & Embf & Embe & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & Hrest).
    assert (How : forall x ow, In x (ppr_stage_slots rp s) -> owner_eq_wgmma pcrp st1 x ow -> owner_eq_wgmma pcrp st2 x ow).
    { intros x ow Hx Hown. eapply owner_eq_wgmma_ext; [|exact Hown].
      intros r Hr. apply Hocc; [unfold pcrp in Hr; cbn [pcr_n_cons pp_as_pc_rp] in Hr; lia | exact Hx]. }
    split; [exact Hle1 | split; [exact Hle2 |]].
    exists mbf, mbe. rewrite Hmf, Hme, Embf, Embe.
    repeat (match goal with |- _ /\ _ => split end); try reflexivity; try assumption.
    - intros r Hr. specialize (H7 r Hr); specialize (Hvc r Hr); lia.
    - intros Hqc. destruct (H14 Hqc) as [cvc_e [He Hwr]]. exists cvc_e. split; [exact He|].
      intros Heq x Hx. rewrite Hsl by exact Hx. exact (Hwr Heq x Hx).
    - destruct (rev_of R g_p s =? rev_of R g_c s).
      + destruct Hrest as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10).
        repeat (match goal with |- _ /\ _ => split end); try assumption.
        intros x Hx. destruct (Hr10 x Hx) as (Ho & Hp & Hw & Hz).
        rewrite !Hsl by exact Hx. split; [exact Ho | split; [exact Hp | split; [apply How; assumption | exact Hz]]].
      + destruct Hrest as [(Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & cvc_f & we & Hcf & Hwe & Hwenv & Hxall)
                         |(Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hiss & Hocc0)].
        * left. repeat (match goal with |- _ /\ _ => split end); try assumption.
          exists cvc_f, we. split; [exact Hcf | split; [exact Hwe | split; [lia|]]].
          intros x Hx. destruct (Hxall x Hx) as (Hw & Hp & Ho & Hrd).
          rewrite Hsl by exact Hx. repeat (match goal with |- _ /\ _ => split end); try assumption. apply How; assumption.
        * right. repeat (match goal with |- _ /\ _ => split end); try assumption.
          -- destruct iss_rem as [rem|].
             ++ destruct Hiss as (Hne & Hnd & Hfa & Hlen & Hxall).
                repeat (match goal with |- _ /\ _ => split end); try assumption.
                intros x Hx. specialize (Hxall x Hx). rewrite Hsl by exact Hx.
                destruct (nat_in_list x rem); [|exact Hxall].
                destruct Hxall as (Ho & Hp & Hw). repeat (match goal with |- _ /\ _ => split end); try assumption.
                eapply pp_slot_writable_by_mono; [exact Hvc_p | exact Hw].
             ++ destruct Hiss as [His Hxall]. split; [exact His|].
                intros x Hx. rewrite Hsl by exact Hx. exact (Hxall x Hx).
          -- intros r x Hr Hx. rewrite Hocc; [exact (Hocc0 r x Hr Hx) | exact Hr | exact Hx].
  Qed.

  Lemma pp_prod_after_tail_pre : forall st p g_c_arr pre,
    forallb (is_sc_r pp_prod) pre = true ->
    p pp_prod = pre ++ (if ppr_trailing_bar rp then [pp_bar0] else []) ++ pp_tail_post P pp_prod ->
    exists ppc, pp_prod_g_end ppc = N /\ pp_prod_pc_inv st p g_c_arr ppc /\
      (match ppc with PPTma _ _ => False | _ => True end).
  Proof.
    intros st p g_c_arr pre Hsc Hp.
    destruct pre as [|a rest].
    - cbn [app] in Hp. destruct (ppr_trailing_bar rp) eqn:Etb.
      + exists PPTailBar. repeat split; [exact Etb | exact Hp].
      + exists (PPTailPost (pp_tail_post P pp_prod)). repeat split.
        * apply Htpost_ok; unfold pp_prod; lia.
        * exact Hp.
    - exists (PPTailPre (a :: rest)). repeat split; [discriminate | exact Hsc | exact Hp].
  Qed.

  Lemma pp_prod_after_post : forall st p g_c_arr gp post,
    gp < N ->
    forallb (is_sc_r pp_prod) post = true ->
    p pp_prod = post ++ pp_prod_from (S gp) ++ pp_role_tail rp P pp_prod ->
    (S gp = N -> g_c_arr = N \/ True) ->
    exists ppc, pp_prod_g_end ppc = S gp /\ pp_prod_pc_inv st p g_c_arr ppc /\
      (match ppc with PPTma _ _ => False | _ => True end).
  Proof.
    intros st p g_c_arr gp post Hgp Hsc Hp _.
    destruct post as [|a rest].
    - cbn [app] in Hp. destruct (le_lt_dec N (S gp)) as [Hdone|Hmore].
      + assert (Hsgp : S gp = N) by lia. rewrite Hsgp, pp_prod_from_done in Hp. cbn [app] in Hp.
        unfold pp_role_tail in Hp.
        destruct (pp_tail_pre P pp_prod) as [|b brest] eqn:Etp.
        * cbn [app] in Hp. destruct (ppr_trailing_bar rp) eqn:Etb.
          -- exists PPTailBar. rewrite Hsgp. repeat split; [exact Etb | exact Hp].
          -- exists (PPTailPost (pp_tail_post P pp_prod)). rewrite Hsgp. repeat split.
             ++ apply Htpost_ok; unfold pp_prod; lia.
             ++ exact Hp.
        * exists (PPTailPre (b :: brest)). rewrite Hsgp. repeat split; [discriminate| |exact Hp].
          rewrite <- Etp; apply Htpre_ok; unfold pp_prod; lia.
      + rewrite pp_prod_from_unfold in Hp by exact Hmore.
        unfold pp_prod_chunk_acts in Hp. rewrite <- !app_assoc in Hp.
        exists (PPPre (S gp) (ppp_pre (pp_prod_ch P (S gp)))).
        repeat split; [exact Hmore | | exact Hp].
        destruct (Hpch_ok (S gp) Hmore) as [Hpre _]. exact Hpre.
    - exists (PPPost gp (a :: rest)). repeat split; [exact Hgp | discriminate | exact Hsc | exact Hp].
  Qed.

  Lemma pp_idle_after_tail_pre : forall st p c pre,
    rs_wgmma_queue (es_roles st c) = [] ->
    rs_wgmma_pending_smem (es_roles st c) = [] ->
    rs_wgmma_pending_regs (es_roles st c) = [] ->
    c < 2 ->
    forallb (is_sc_r c) pre = true ->
    p c = pre ++ (if ppr_trailing_bar rp then [pp_bar0] else []) ++ pp_tail_post P c ->
    exists ipc, pp_idle_pc_inv st p c T ipc.
  Proof.
    intros st p c pre Hq Hs Hr Hc Hsc Hp.
    destruct pre as [|a rest].
    - cbn [app] in Hp. destruct (ppr_trailing_bar rp) eqn:Etb.
      + exists CITailBar. repeat split; try assumption.
      + exists (CITailPost (pp_tail_post P c)). repeat split; try assumption.
        apply Htpost_ok; lia.
    - exists (CITailPre (a :: rest)). repeat split; try assumption; discriminate.
  Qed.

  Lemma pp_init_inv_0 : pp_init_inv (pp_st0 rp) (pp_progs rp P).
  Proof.
    unfold pp_init_inv, pp_st0, init_epoch_state, pp_progs, pp_role_main.
    cbn [es_n_roles es_n_slots es_role_threads es_unfenced es_bars es_slots es_roles es_mbars
         empty_role_state rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs].
    repeat (match goal with |- _ /\ _ => split end); try reflexivity.
    - intros r Hr; repeat split; reflexivity.
    - intros r Hr. destruct (Nat.ltb_spec r 3); [lia | reflexivity].
    - intros c Hc. exists (pp_init_pre P c).
      split; [apply Hini_ok; lia|].
      destruct (Nat.ltb_spec c 3); [|lia].
      destruct (Nat.eqb_spec c pp_prod); [unfold pp_prod in *; lia|].
      cbn [app]. rewrite <- ?app_assoc. reflexivity.
    - exists (PIPre (pp_init_pre P pp_prod)).
      split; [apply Hini_ok; unfold pp_prod; lia|].
      split; [|intros m; reflexivity].
      unfold pp_prod at 1. cbn [Nat.ltb Nat.eqb]. rewrite <- ?app_assoc. reflexivity.
  Qed.

  Lemma pp_init_bar0_to_main : forall st p,
    pp_init_inv st p ->
    (forall r, In r pp_all_roles -> exists rest, p r = pp_bar0 :: rest) ->
    epoch_step_outcome st pp_bar0 <> StepErr /\
    (forall st', epoch_step st pp_bar0 = Some st' -> pp_main_inv st' (pass_barrier p pp_all_roles)).
  Proof.
    intros st p
      (Hnr & Hns & Hth & Hunf & Hbar0 & Hslots & Hwg & Hge3 & Hcons & [ppc Hppc]) Hready.
    (* Every role in [0;1;2] has head [pp_bar0], so [ppc] MUST be [PIBar] and [pre = []] for c=0,1 *)
    assert (Hpre_c : forall c, c < 2 -> p c = pp_bar0 :: pp_role_main rp P c).
    { intros c Hc. destruct (Hcons c Hc) as [pre [Hsc Hpc]].
      destruct (Hready c ltac:(unfold pp_all_roles; simpl; lia)) as [rest Hrd].
      destruct pre as [|a pre']; [exact Hpc|].
      rewrite Hpc in Hrd; cbn [app] in Hrd; inversion Hrd; subst a.
      cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate Ha. }
    assert (Hppc_bar : ppc = PIBar).
    { destruct (Hready pp_prod ltac:(unfold pp_all_roles, pp_prod; simpl; lia)) as [rest Hrd].
      destruct ppc as [pre|k|k| | | |]; [| | | | | |reflexivity].
      - destruct Hppc as (Hsc & Hpp & _). destruct pre as [|a pre'].
        + rewrite <- pp_mbar_inits_from_0, pp_mbar_inits_from_unfold in Hpp by lia; rewrite Hpp in Hrd; discriminate.
        + rewrite Hpp in Hrd; inversion Hrd; subst a; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
      - destruct Hppc as (Hk & Hpp & _); rewrite pp_mbar_inits_from_unfold in Hpp by exact Hk; rewrite Hpp in Hrd; discriminate.
      - destruct Hppc as (_ & Hpp & _); rewrite Hpp in Hrd; discriminate.
      - destruct Hppc as (Hpp & _); rewrite Hpp in Hrd; discriminate.
      - destruct Hppc as (Hpp & _); rewrite Hpp in Hrd; discriminate.
      - destruct Hppc as (Hpp & _); rewrite Hpp in Hrd; discriminate. }
    subst ppc.
    (* Now [ppc = PIBar] *)
    destruct Hppc as (Hpp & Hmb_ring & [mb0 [Emb0 Hfr0]] & [mb1 [Emb1 Hfr1]] & Hmb_none).
    assert (Hwf_b : act_wf st pp_bar0 = true) by (apply (pp_act_wf_bar0 st Hnr Hth)).
    set (st1 := bar_sync_apply (bar_bind st 0 pp_all_roles pp_total_threads) pp_all_roles).
    assert (Hst1 : epoch_step st pp_bar0 = Some st1).
    { rewrite epoch_step_unfold_wf by exact Hwf_b. unfold pp_bar0; cbn [epoch_step_core].
      unfold bar_ok; rewrite Hbar0; reflexivity. }
    split; [eapply pp_step_outcome_of_step; exact Hst1|].
    intros st' Hst'. rewrite Hst1 in Hst'; inversion Hst'; subst st'; clear Hst'.
    pose proof (bar_sync_keeps_queues (bar_bind st 0 pp_all_roles pp_total_threads) pp_all_roles) as Hbk.
    assert (H1mb : es_mbars st1 = es_mbars st) by (destruct (Hbk 0) as (_&_&_&_&Hmb&_); unfold st1; rewrite Hmb; unfold bar_bind; rewrite Hbar0; reflexivity).
    assert (H1sl : es_slots st1 = es_slots st) by (destruct (Hbk 0) as (_&_&_&Hsl&_); unfold st1; rewrite Hsl; unfold bar_bind; rewrite Hbar0; reflexivity).
    assert (H1nr : es_n_roles st1 = 3) by (destruct (Hbk 0) as (_&_&_&_&_&_&_&_&Hnr'&_); unfold st1; rewrite Hnr'; unfold bar_bind; rewrite Hbar0; exact Hnr).
    assert (H1ns : es_n_slots st1 = ppr_n_slots rp) by (destruct (Hbk 0) as (_&_&_&_&_&_&_&_&_&Hns'&_); unfold st1; rewrite Hns'; unfold bar_bind; rewrite Hbar0; exact Hns).
    assert (H1th : es_role_threads st1 = pp_threads) by (destruct (Hbk 0) as (_&_&_&_&_&_&_&_&_&_&Hth'); unfold st1; rewrite Hth'; unfold bar_bind; rewrite Hbar0; exact Hth).
    assert (H1unf : es_unfenced st1 = []) by (destruct (Hbk 0) as (_&_&_&_&_&_&_&Huf'&_); unfold st1; rewrite Huf'; unfold bar_bind; rewrite Hbar0; exact Hunf).
    assert (H1bar : es_bars st1 0 = Some (pp_all_roles, pp_total_threads))
      by (destruct (Hbk 0) as (_&_&_&_&_&_&Hbr'&_); unfold st1; rewrite Hbr', bar_bind_bars; cbn; rewrite Hbar0; reflexivity).
    assert (H1wg : forall r, r < 3 ->
      rs_wgmma_queue (es_roles st1 r) = [] /\
      rs_wgmma_pending_smem (es_roles st1 r) = [] /\
      rs_wgmma_pending_regs (es_roles st1 r) = []).
    { intros r Hr. destruct (Hbk r) as (Hq & Hs & Hpr' & _). unfold st1; rewrite Hq, Hs, Hpr'; unfold bar_bind; rewrite Hbar0; cbn [es_roles upd_bar]; apply Hwg; exact Hr. }
    assert (Hvc_prod_le : forall r, r < 3 -> rs_vc (es_roles st pp_prod) pp_prod <= rs_vc (es_roles st1 r) pp_prod).
    { intros r Hr.
      assert (Hinr : In r pp_all_roles) by (unfold pp_all_roles; cbn; lia).
      assert (Hinp : In pp_prod pp_all_roles) by (unfold pp_all_roles, pp_prod; cbn; auto).
      pose proof (bar_sync_vc_ge (bar_bind st 0 pp_all_roles pp_total_threads) pp_all_roles r pp_prod Hinr Hinp) as Hv.
      unfold st1; unfold bar_bind in Hv |- *; rewrite Hbar0 in Hv |- *; cbn [es_roles upd_bar] in Hv; exact Hv. }
    assert (Hp1 : forall r, pass_barrier p pp_all_roles r =
      if r <? 3 then pp_role_main rp P r else []).
    { intros r. unfold pass_barrier, pp_all_roles.
      destruct r as [|[|[|r']]].
      - cbn [nat_in_list Nat.eqb Nat.ltb]. rewrite (Hpre_c 0 ltac:(lia)). reflexivity.
      - cbn [nat_in_list Nat.eqb Nat.ltb]. rewrite (Hpre_c 1 ltac:(lia)). reflexivity.
      - cbn [nat_in_list Nat.eqb Nat.ltb]. change 2 with pp_prod. rewrite Hpp. reflexivity.
      - cbn [nat_in_list Nat.eqb Nat.ltb]. apply Hge3; lia. }
    unfold pp_main_inv.
    repeat (match goal with |- _ /\ _ => split end); try assumption.
    - intros r Hr. rewrite Hp1. destruct (Nat.ltb_spec r 3); [lia | reflexivity].
    - apply H1wg; unfold pp_prod; lia.
    - apply H1wg; unfold pp_prod; lia.
    - apply H1wg; unfold pp_prod; lia.
    - (* Construct initial main-phase witness: turn = 0, g_c_arr = 0, ret_s = None *)
      assert (Hppc0 : exists ppc0, pp_prod_g_end ppc0 = 0 /\ pp_prod_pc_inv st1 (pass_barrier p pp_all_roles) 0 ppc0 /\
        (match ppc0 with PPTma _ _ => False | _ => True end)).
      { destruct (Nat.eqb_spec N 0) as [HN0|HNpos].
        - assert (Hpp1 : pass_barrier p pp_all_roles pp_prod =
            pp_tail_pre P pp_prod ++ (if ppr_trailing_bar rp then [pp_bar0] else []) ++ pp_tail_post P pp_prod).
          { rewrite Hp1. change (pp_prod <? 3) with true. unfold pp_role_main, pp_role_tail. change (pp_prod <? 2) with false.
            fold N. rewrite HN0. reflexivity. }
          destruct (pp_prod_after_tail_pre st1 (pass_barrier p pp_all_roles) 0 (pp_tail_pre P pp_prod)
                      ltac:(apply Htpre_ok; unfold pp_prod; lia) Hpp1) as [ppc0 [Hg [Hinv Hnt]]].
          exists ppc0. rewrite HN0 in Hg. repeat split; assumption.
        - exists (PPPre 0 (ppp_pre (pp_prod_ch P 0))). repeat split; [lia | |].
          + destruct (Hpch_ok 0 ltac:(lia)) as [Hpre _]. exact Hpre.
          + rewrite Hp1. change (pp_prod <? 3) with true. unfold pp_role_main. change (pp_prod <? 2) with false.
            replace (pp_total_chunks P) with (N - 0) by (unfold N; lia).
            fold (pp_prod_from 0). rewrite pp_prod_from_unfold by lia.
            unfold pp_prod_chunk_acts. rewrite <- !app_assoc. reflexivity. }
      destruct Hppc0 as [ppc0 [Hgp0 [Hppc0_inv Hnt0]]].
      exists 0, ppc0, 0, None.
      cbn [Nat.add]. rewrite Nat.Div0.div_0_l, (Nat.div_small 1 2 ltac:(lia)).
      rewrite Hgp0.
      repeat (match goal with |- _ /\ _ => split end); try lia.
      + exists mb0. rewrite H1mb, Emb0.
        destruct Hfr0 as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10).
        repeat (match goal with |- _ /\ _ => split end); try reflexivity; try assumption; try (intros ?; lia).
        intros r Hr. specialize (F4 eq_refl). specialize (Hvc_prod_le r Hr). lia.
      + exists mb1. rewrite H1mb, Emb1.
        destruct Hfr1 as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10).
        repeat (match goal with |- _ /\ _ => split end); try reflexivity; try assumption; try (intros ?; lia).
        intros r Hr. specialize (F4 eq_refl). specialize (Hvc_prod_le r Hr). lia.
      + intros m H1 H2 H3. rewrite H1mb. apply Hmb_none; assumption.
      + exact Hppc0_inv.
      + intros s Hs.
        assert (Hiss_none : (match ppc0 with PPTma gp rem => if s =? gp mod R then Some rem else None | _ => None end) = None).
        { destruct ppc0; try reflexivity; contradiction. }
        rewrite Hiss_none.
        unfold pp_safe_stage_inv.
        assert (Hrev0 : rev_of R 0 s = 0) by (unfold rev_of; rewrite Nat.Div0.div_0_l, Nat.Div0.mod_0_l; reflexivity).
        rewrite Hrev0; cbn [Nat.eqb].
        destruct (Hmb_ring s Hs) as [mbf [mbe (Embf & Embe & Hff & Hfe)]].
        destruct Hff as (Ff1 & Ff2 & Ff3 & Ff4 & Ff5 & Ff6 & Ff7 & Ff8 & Ff9 & Ff10).
        destruct Hfe as (Fe1 & Fe2 & Fe3 & Fe4 & Fe5 & Fe6 & Fe7 & Fe8 & Fe9 & Fe10).
        repeat (match goal with |- _ /\ _ => split end); try lia.
        exists mbf, mbe. rewrite H1mb, Embf, Embe.
        repeat (match goal with |- _ /\ _ => split end); try reflexivity; try assumption; try discriminate; try (intros ?; lia).
        * intros r Hr. specialize (Ff4 eq_refl); specialize (Fe4 eq_refl); specialize (Hvc_prod_le r Hr); lia.
        * intros x Hx. rewrite H1sl, Hslots. cbn [sl_owner sl_proxy sl_writer sl_readers].
          repeat split; try discriminate; try reflexivity.
          unfold owner_eq_wgmma. intros r Hr. unfold pcrp in Hr; cbn [pcr_n_cons pp_as_pc_rp] in Hr.
          unfold wgq_of; destruct (H1wg r ltac:(lia)) as [Hq [Hs' _]]. rewrite Hq, Hs'; reflexivity.
      + destruct (Nat.ltb_spec 0 (2 * T)) as [HTpos|HT0].
        * assert (HT1 : 0 < T) by lia.
          cbn [Nat.sub]. rewrite Nat.Div0.mod_0_l. cbn [Nat.sub Nat.eqb].
          exists (CAChkPre 0 (ppt_pre (pp_tile P 0 0) ++ ppc_c_pre (ppt_chunks (pp_tile P 0 0) 0))),
                 (CIWait (ppt_pre (pp_tile P 1 0))).
          unfold pp_act_pc_inv, pp_idle_pc_inv; cbn [pp_act_g_arr pp_act_ret_s Nat.eqb Nat.mul].
          rewrite Nat.Div0.mod_0_l, Nat.Div0.div_0_l; cbn [Nat.mul Nat.add Nat.eqb negb].
          repeat (match goal with |- _ /\ _ => split end); try reflexivity.
          -- intros grp Hin. destruct (H1wg 0 ltac:(lia)) as [Hq _]. rewrite Hq in Hin; destruct Hin.
          -- intros rg Hin. destruct (H1wg 0 ltac:(lia)) as (_ & _ & Hpr). rewrite Hpr in Hin; destruct Hin.
          -- exact HC.
          -- rewrite forallb_app, andb_true_iff.
             destruct (Htl_ok 0 0 ltac:(lia) HT1) as (Hpre & _ & Hch).
             destruct (Hch 0 ltac:(lia)) as [Hcpre _].
             split; [exact Hpre | exact Hcpre].
          -- apply H1wg; lia.
          -- apply H1wg; lia.
          -- apply H1wg; lia.
          -- rewrite Hp1. change (0 <? 3) with true. unfold pp_role_main. change (0 <? 2) with true.
             change (pp_chunks P) with C.
             replace (pp_rounds P) with (T - 0) by (unfold T; lia).
             fold (pp_cons_tiles_from 0 0). rewrite (pp_cons_tiles_from_unfold 0 0 HT1).
             unfold pp_cons_tile_acts.
             replace (2 * 0 + 0) with 0 by lia. rewrite !Nat.mul_0_l, !Nat.Div0.div_0_l. cbn [Nat.ltb Nat.add Nat.eqb negb app].
             replace C with (S (C - 1)) at 1 by lia. cbn [seq flat_map Nat.add Nat.eqb negb].
             unfold pp_cons_chunk_acts at 1. rewrite !Nat.Div0.div_0_l, <- !app_assoc.
             repeat (f_equal; try (apply flat_map_ext; intros j; rewrite !Nat.mul_0_l; cbn [Nat.add]; reflexivity)).
          -- apply H1wg; lia.
          -- apply H1wg; lia.
          -- apply H1wg; lia.
          -- exact HT1.
          -- destruct (Htl_ok 1 0 ltac:(lia) HT1) as [Hpre _]. exact Hpre.
          -- lia.
          -- rewrite Hp1. change (1 <? 3) with true. unfold pp_role_main. change (1 <? 2) with true.
             change (pp_chunks P) with C.
             replace (pp_rounds P) with (T - 0) by (unfold T; lia).
             fold (pp_cons_tiles_from 1 0). rewrite (pp_cons_tiles_from_unfold 1 0 HT1).
             unfold pp_cons_tile_acts, pp_ping_of. cbn [Nat.ltb Nat.add Nat.eqb Nat.sub app].
             rewrite <- !app_assoc; cbn [app]; rewrite <- !app_assoc. reflexivity.
        * assert (HT0' : T = 0) by lia.
          assert (HN0' : N = 0) by (unfold N, pp_total_chunks; lia).
          assert (Htail_c : forall c, c < 2 ->
            pass_barrier p pp_all_roles c =
            pp_tail_pre P c ++ (if ppr_trailing_bar rp then [pp_bar0] else []) ++ pp_tail_post P c).
          { intros c Hc. rewrite Hp1. destruct (Nat.ltb_spec c 3); [|lia].
            unfold pp_role_main, pp_role_tail. destruct (Nat.ltb_spec c 2); [|lia].
            change (pp_rounds P) with T; rewrite HT0'; reflexivity. }
          destruct (pp_idle_after_tail_pre st1 (pass_barrier p pp_all_roles) 0 (pp_tail_pre P 0)) as [ipc0 Hipc0];
            try (apply H1wg; lia);
            try lia; [apply Htpre_ok; lia | apply Htail_c; lia |].
          destruct (pp_idle_after_tail_pre st1 (pass_barrier p pp_all_roles) 1 (pp_tail_pre P 1)) as [ipc1 Hipc1];
            try (apply H1wg; lia);
            try lia; [apply Htpre_ok; lia | apply Htail_c; lia |].
          repeat split; [lia|]. exists ipc0, ipc1. split; assumption.
  Qed.

  Lemma pp_init_step : forall st p a p',
    pp_init_inv st p ->
    bridge_ready st p a p' ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> pp_safe_inv st' p').
  Proof.
    intros st p a p' Hinv Hrd.
    inversion Hrd as [r ? rest H H0|b ps nt H H0|ps nt H H0|m mb H H0]; subst.
    - (* ReadyRole *)
      destruct Hinv as (Hnr & Hns & Hth & Hunf & Hbar0 & Hslots & Hwg & Hge3 & Hcons & [ppc Hppc]).
      destruct (le_lt_dec 3 r) as [Hr3|Hrlt3].
      + rewrite (Hge3 r Hr3) in H; discriminate.
      + destruct (le_lt_dec 2 r) as [Hr2|Hrc].
        * assert (Hr : r = pp_prod) by (unfold pp_prod; lia); subst r.
          destruct ppc as [pre|k|k| | | |].
          -- (* PIPre *)
             destruct Hppc as (Hsc & Hpp & Hmbn).
             destruct pre as [|a0 pre'].
             ++ cbn [app] in Hpp.
                rewrite <- pp_mbar_inits_from_0, pp_mbar_inits_from_unfold in Hpp by lia.
                rewrite Hpp in H; inversion H; subst a rest; clear H.
                (* Wait: a0 is ActMbarInit pp_prod (pp_mfull 0) 1 *)
                assert (Hwf_a : act_wf st (ActMbarInit pp_prod (pp_mfull 0) 1) = true)
                  by (apply (pp_act_wf_mbar_op st _ Hnr Hth); unfold pp_prod; simpl; lia).
                assert (Hstep : exists st1, epoch_step st (ActMbarInit pp_prod (pp_mfull 0) 1) = Some st1).
                { eexists; rewrite epoch_step_unfold_wf by exact Hwf_a; cbn [epoch_step_core]; rewrite Hmbn; reflexivity. }
                destruct Hstep as [st1 Hst1].
                split; [eapply pp_step_outcome_of_step; exact Hst1|].
                intros st' Hst'. rewrite Hst1 in Hst'; inversion Hst'; subst st'; clear Hst'.
                rewrite epoch_step_unfold_wf in Hst1 by exact Hwf_a; cbn [epoch_step_core] in Hst1; rewrite Hmbn in Hst1; inversion Hst1; subst st1; clear Hst1.
                left; unfold pp_init_inv.
                repeat (match goal with |- _ /\ _ => split end);
                  try (cbn [es_n_roles es_n_slots es_role_threads es_unfenced es_bars es_slots es_roles upd_mbar upd_role]; assumption).
                ** intros r Hr; cbn [es_roles upd_mbar upd_role]; destruct (Nat.eqb_spec r pp_prod) as [->|];
                     [cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs set_role_vc]; apply Hwg; exact Hr | apply Hwg; exact Hr].
                ** intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r pp_prod); [unfold pp_prod in *; lia | apply Hge3; exact Hr].
                ** intros c Hc; unfold set_prog; destruct (Nat.eqb_spec c pp_prod); [unfold pp_prod in *; lia | apply Hcons; exact Hc].
                ** exists (PIRingEmpty 0). repeat (match goal with |- _ /\ _ => split end); try lia.
                   --- unfold set_prog; rewrite Nat.eqb_refl; rewrite <- ?app_assoc; reflexivity.
                   --- eexists; split; [cbn [es_mbars upd_mbar upd_role]; rewrite Nat.eqb_refl; reflexivity|].
                       unfold pp_mbar_fresh; cbn; repeat split; try discriminate.
                   --- intros m _ Hneq; cbn [es_mbars upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq m (pp_mfull 0)) Hneq); apply Hmbn.
             ++ rewrite Hpp in H; cbn [app] in H; inversion H; subst a rest; clear H.
                cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha0 Hrest].
                destruct (pp_sc_step_single st pp_prod a0 Hnr Hth ltac:(unfold pp_prod; lia) Ha0) as [st1 (Hst1 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & _)].
                { intros rg _; unfold reg_in_flight; destruct (Hwg pp_prod ltac:(unfold pp_prod; lia)) as [Hq [_ Hpr]].
                  rewrite Hq, Hpr; reflexivity. }
                split; [eapply pp_step_outcome_of_step; exact Hst1|].
                intros st' Hst'; rewrite Hst1 in Hst'; inversion Hst'; subst st'; clear Hst'.
                left; unfold pp_init_inv.
                repeat (match goal with |- _ /\ _ => split end); try congruence.
                ** intros r Hr; destruct (H11 r) as (_ & Hq & Hs & Hp); rewrite Hq, Hs, Hp; apply Hwg; exact Hr.
                ** intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r pp_prod); [unfold pp_prod in *; lia | apply Hge3; exact Hr].
                ** intros c Hc; unfold set_prog; destruct (Nat.eqb_spec c pp_prod); [unfold pp_prod in *; lia | apply Hcons; exact Hc].
                ** exists (PIPre pre'). split; [exact Hrest | split; [unfold set_prog; rewrite Nat.eqb_refl; reflexivity | intros m; rewrite H5; apply Hmbn]].
          -- (* PIRingFull k *)
             destruct Hppc as (Hk & Hpp & Hbef & Hnone).
             rewrite pp_mbar_inits_from_unfold in Hpp by exact Hk.
             rewrite Hpp in H; cbn [app] in H; inversion H; subst a rest; clear H.
             assert (Hwf_a : act_wf st (ActMbarInit pp_prod (pp_mfull k) 1) = true)
               by (apply (pp_act_wf_mbar_op st _ Hnr Hth); unfold pp_prod; simpl; lia).
             assert (Hn_k : es_mbars st (pp_mfull k) = None)
               by (apply Hnone; intros s Hs; unfold pp_mfull, pp_mempty; lia).
             assert (Hstep : exists st1, epoch_step st (ActMbarInit pp_prod (pp_mfull k) 1) = Some st1).
             { eexists; rewrite epoch_step_unfold_wf by exact Hwf_a; cbn [epoch_step_core]; rewrite Hn_k; reflexivity. }
             destruct Hstep as [st1 Hst1].
             split; [eapply pp_step_outcome_of_step; exact Hst1|].
             intros st' Hst'; rewrite Hst1 in Hst'; inversion Hst'; subst st'; clear Hst'.
             rewrite epoch_step_unfold_wf in Hst1 by exact Hwf_a; cbn [epoch_step_core] in Hst1; rewrite Hn_k in Hst1; inversion Hst1; subst st1; clear Hst1.
             left; unfold pp_init_inv.
             repeat (match goal with |- _ /\ _ => split end);
               try (cbn [es_n_roles es_n_slots es_role_threads es_unfenced es_bars es_slots es_roles upd_mbar upd_role]; assumption).
             ++ intros r Hr; cbn [es_roles upd_mbar upd_role]; destruct (Nat.eqb_spec r pp_prod) as [->|];
                  [cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs set_role_vc]; apply Hwg; exact Hr | apply Hwg; exact Hr].
             ++ intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r pp_prod); [unfold pp_prod in *; lia | apply Hge3; exact Hr].
             ++ intros c Hc; unfold set_prog; destruct (Nat.eqb_spec c pp_prod); [unfold pp_prod in *; lia | apply Hcons; exact Hc].
             ++ exists (PIRingEmpty k). repeat (match goal with |- _ /\ _ => split end); try exact Hk.
                ** unfold set_prog; rewrite Nat.eqb_refl; rewrite <- ?app_assoc; reflexivity.
                ** intros s Hs; destruct (Hbef s Hs) as [mbf [mbe (Ef & Ee & Hff & Hfe)]].
                   exists mbf, mbe; cbn [es_mbars upd_mbar upd_role].
                   rewrite (proj2 (Nat.eqb_neq (pp_mfull s) (pp_mfull k)) ltac:(unfold pp_mfull; lia)).
                   rewrite (proj2 (Nat.eqb_neq (pp_mempty R s) (pp_mfull k)) ltac:(unfold pp_mfull, pp_mempty; lia)).
                   split; [exact Ef | split; [exact Ee | split; [exact (pp_mbar_fresh_false_vc _ _ _ _ Hff) | exact (pp_mbar_fresh_false_vc _ _ _ _ Hfe)]]].
                ** eexists; split; [cbn [es_mbars upd_mbar upd_role]; rewrite Nat.eqb_refl; reflexivity|].
                   unfold pp_mbar_fresh; cbn; repeat split; try discriminate.
                ** intros m Hm Hnk; cbn [es_mbars upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq m (pp_mfull k)) Hnk); apply Hnone; exact Hm.
          -- (* PIRingEmpty k *)
             destruct Hppc as (Hk & Hpp & Hbef & [mbfk [Embfk Hfrk]] & Hnone).
             rewrite Hpp in H; inversion H; subst a rest; clear H.
             assert (Hwf_a : act_wf st (ActMbarInit pp_prod (pp_mempty R k) 128) = true)
               by (apply (pp_act_wf_mbar_op st _ Hnr Hth); unfold pp_prod; simpl; lia).
             assert (Hn_k : es_mbars st (pp_mempty R k) = None)
               by (apply Hnone; [intros s Hs; unfold pp_mfull, pp_mempty; lia | unfold pp_mfull, pp_mempty; lia]).
             assert (Hstep : exists st1, epoch_step st (ActMbarInit pp_prod (pp_mempty R k) 128) = Some st1).
             { eexists; rewrite epoch_step_unfold_wf by exact Hwf_a; cbn [epoch_step_core]; rewrite Hn_k; reflexivity. }
             destruct Hstep as [st1 Hst1].
             split; [eapply pp_step_outcome_of_step; exact Hst1|].
             intros st' Hst'; rewrite Hst1 in Hst'; inversion Hst'; subst st'; clear Hst'.
             rewrite epoch_step_unfold_wf in Hst1 by exact Hwf_a; cbn [epoch_step_core] in Hst1; rewrite Hn_k in Hst1; inversion Hst1; subst st1; clear Hst1.
             left; unfold pp_init_inv.
             repeat (match goal with |- _ /\ _ => split end);
               try (cbn [es_n_roles es_n_slots es_role_threads es_unfenced es_bars es_slots es_roles upd_mbar upd_role]; assumption).
             ++ intros r Hr; cbn [es_roles upd_mbar upd_role]; destruct (Nat.eqb_spec r pp_prod) as [->|];
                  [cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs set_role_vc]; apply Hwg; exact Hr | apply Hwg; exact Hr].
             ++ intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r pp_prod); [unfold pp_prod in *; lia | apply Hge3; exact Hr].
             ++ intros c Hc; unfold set_prog; destruct (Nat.eqb_spec c pp_prod); [unfold pp_prod in *; lia | apply Hcons; exact Hc].
             ++ assert (Hring_sk : forall s, s < S k ->
                  exists mbf mbe,
                    es_mbars (upd_mbar (upd_role st pp_prod (set_role_vc (es_roles st pp_prod) (vc_inc pp_prod (rs_vc (es_roles st pp_prod)))))
                                (pp_mempty R k) (mk_mbar_record 128 pp_prod (vc_inc pp_prod (rs_vc (es_roles st pp_prod))) false 0 0 0 0 0 vc_empty [] (fun _ => None))) (pp_mfull s) = Some mbf /\
                    es_mbars (upd_mbar (upd_role st pp_prod (set_role_vc (es_roles st pp_prod) (vc_inc pp_prod (rs_vc (es_roles st pp_prod)))))
                                (pp_mempty R k) (mk_mbar_record 128 pp_prod (vc_inc pp_prod (rs_vc (es_roles st pp_prod))) false 0 0 0 0 0 vc_empty [] (fun _ => None))) (pp_mempty R s) = Some mbe /\
                    pp_mbar_fresh mbf 1 false (rs_vc (es_roles (upd_mbar (upd_role st pp_prod (set_role_vc (es_roles st pp_prod) (vc_inc pp_prod (rs_vc (es_roles st pp_prod)))))
                                (pp_mempty R k) (mk_mbar_record 128 pp_prod (vc_inc pp_prod (rs_vc (es_roles st pp_prod))) false 0 0 0 0 0 vc_empty [] (fun _ => None))) pp_prod)) /\
                    pp_mbar_fresh mbe 128 false (rs_vc (es_roles (upd_mbar (upd_role st pp_prod (set_role_vc (es_roles st pp_prod) (vc_inc pp_prod (rs_vc (es_roles st pp_prod)))))
                                (pp_mempty R k) (mk_mbar_record 128 pp_prod (vc_inc pp_prod (rs_vc (es_roles st pp_prod))) false 0 0 0 0 0 vc_empty [] (fun _ => None))) pp_prod))).
                { intros s Hs. destruct (Nat.eqb_spec s k) as [->|Hneq].
                  - exists mbfk. eexists. cbn [es_mbars upd_mbar upd_role].
                    rewrite (proj2 (Nat.eqb_neq (pp_mfull k) (pp_mempty R k)) ltac:(unfold pp_mfull, pp_mempty; lia)), Nat.eqb_refl, Embfk.
                    split; [reflexivity | split; [reflexivity | split; [exact (pp_mbar_fresh_false_vc _ _ _ _ Hfrk) | unfold pp_mbar_fresh; cbn; repeat (match goal with |- _ /\ _ => split end); try reflexivity; discriminate]]].
                  - destruct (Hbef s ltac:(lia)) as [mbf [mbe (Ef & Ee & Hff & Hfe)]].
                    exists mbf, mbe; cbn [es_mbars upd_mbar upd_role].
                    rewrite (proj2 (Nat.eqb_neq (pp_mfull s) (pp_mempty R k)) ltac:(unfold pp_mfull, pp_mempty; lia)).
                    rewrite (proj2 (Nat.eqb_neq (pp_mempty R s) (pp_mempty R k)) ltac:(unfold pp_mempty; lia)).
                    split; [exact Ef | split; [exact Ee | split; [exact (pp_mbar_fresh_false_vc _ _ _ _ Hff) | exact (pp_mbar_fresh_false_vc _ _ _ _ Hfe)]]]. }
                assert (Hnone_sk : forall m, (forall s, s < S k -> m <> pp_mfull s /\ m <> pp_mempty R s) ->
                  es_mbars (upd_mbar (upd_role st pp_prod (set_role_vc (es_roles st pp_prod) (vc_inc pp_prod (rs_vc (es_roles st pp_prod)))))
                              (pp_mempty R k) (mk_mbar_record 128 pp_prod (vc_inc pp_prod (rs_vc (es_roles st pp_prod))) false 0 0 0 0 0 vc_empty [] (fun _ => None))) m = None).
                { intros m Hm. cbn [es_mbars upd_mbar upd_role].
                  destruct (Hm k ltac:(lia)) as [Hnf Hne].
                  rewrite (proj2 (Nat.eqb_neq m (pp_mempty R k)) Hne).
                  apply Hnone; [intros s Hs; apply Hm; lia | exact Hnf]. }
                destruct (le_lt_dec R (S k)) as [Hdone|Hmore].
                ** assert (Hsk : S k = R) by lia.
                   exists PIPing0. rewrite Hsk in Hring_sk, Hnone_sk.
                   split; [|split; [exact Hring_sk | exact Hnone_sk]].
                   unfold set_prog; rewrite Nat.eqb_refl, Hsk, pp_mbar_inits_from_done. rewrite <- ?app_assoc; reflexivity.
                ** exists (PIRingFull (S k)). split; [exact Hmore | split; [unfold set_prog; rewrite Nat.eqb_refl; reflexivity | split; [exact Hring_sk | exact Hnone_sk]]].
          -- (* PIPing0 *)
             destruct Hppc as (Hpp & Hring & Hnone).
             rewrite Hpp in H; cbn [app] in H; inversion H; subst a rest; clear H.
             assert (Hwf_a : act_wf st (ActMbarInit pp_prod (pp_mping0 R) 128) = true)
               by (apply (pp_act_wf_mbar_op st _ Hnr Hth); unfold pp_prod; simpl; lia).
             assert (Hn0 : es_mbars st (pp_mping0 R) = None)
               by (apply Hnone; intros s Hs; unfold pp_mfull, pp_mempty, pp_mping0; lia).
             assert (Hstep : exists st1, epoch_step st (ActMbarInit pp_prod (pp_mping0 R) 128) = Some st1).
             { eexists; rewrite epoch_step_unfold_wf by exact Hwf_a; cbn [epoch_step_core]; rewrite Hn0; reflexivity. }
             destruct Hstep as [st1 Hst1].
             split; [eapply pp_step_outcome_of_step; exact Hst1|].
             intros st' Hst'; rewrite Hst1 in Hst'; inversion Hst'; subst st'; clear Hst'.
             rewrite epoch_step_unfold_wf in Hst1 by exact Hwf_a; cbn [epoch_step_core] in Hst1; rewrite Hn0 in Hst1; inversion Hst1; subst st1; clear Hst1.
             left; unfold pp_init_inv.
             repeat (match goal with |- _ /\ _ => split end);
               try (cbn [es_n_roles es_n_slots es_role_threads es_unfenced es_bars es_slots es_roles upd_mbar upd_role]; assumption).
             ++ intros r Hr; cbn [es_roles upd_mbar upd_role]; destruct (Nat.eqb_spec r pp_prod) as [->|];
                  [cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs set_role_vc]; apply Hwg; exact Hr | apply Hwg; exact Hr].
             ++ intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r pp_prod); [unfold pp_prod in *; lia | apply Hge3; exact Hr].
             ++ intros c Hc; unfold set_prog; destruct (Nat.eqb_spec c pp_prod); [unfold pp_prod in *; lia | apply Hcons; exact Hc].
             ++ exists PIPing1. repeat (match goal with |- _ /\ _ => split end).
                ** unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
                ** intros s Hs; destruct (Hring s Hs) as [mbf [mbe (Ef & Ee & Hff & Hfe)]].
                   exists mbf, mbe; cbn [es_mbars upd_mbar upd_role].
                   rewrite (proj2 (Nat.eqb_neq (pp_mfull s) (pp_mping0 R)) ltac:(unfold pp_mfull, pp_mping0; lia)).
                   rewrite (proj2 (Nat.eqb_neq (pp_mempty R s) (pp_mping0 R)) ltac:(unfold pp_mempty, pp_mping0; lia)).
                   split; [exact Ef | split; [exact Ee | split; [exact (pp_mbar_fresh_false_vc _ _ _ _ Hff) | exact (pp_mbar_fresh_false_vc _ _ _ _ Hfe)]]].
                ** eexists; split; [cbn [es_mbars upd_mbar upd_role]; rewrite Nat.eqb_refl; reflexivity|].
                   unfold pp_mbar_fresh; cbn; repeat split; try discriminate.
                ** intros m Hm Hn; cbn [es_mbars upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq m (pp_mping0 R)) Hn); apply Hnone; exact Hm.
          -- (* PIPing1 *)
             destruct Hppc as (Hpp & Hring & [mb0 [Emb0 Hfr0]] & Hnone).
             rewrite Hpp in H; cbn [app] in H; inversion H; subst a rest; clear H.
             assert (Hwf_a : act_wf st (ActMbarInit pp_prod (pp_mping1 R) 128) = true)
               by (apply (pp_act_wf_mbar_op st _ Hnr Hth); unfold pp_prod; simpl; lia).
             assert (Hn1 : es_mbars st (pp_mping1 R) = None)
               by (apply Hnone; [intros s Hs; unfold pp_mfull, pp_mempty, pp_mping1; lia | unfold pp_mping0, pp_mping1; lia]).
             assert (Hstep : exists st1, epoch_step st (ActMbarInit pp_prod (pp_mping1 R) 128) = Some st1).
             { eexists; rewrite epoch_step_unfold_wf by exact Hwf_a; cbn [epoch_step_core]; rewrite Hn1; reflexivity. }
             destruct Hstep as [st1 Hst1].
             split; [eapply pp_step_outcome_of_step; exact Hst1|].
             intros st' Hst'; rewrite Hst1 in Hst'; inversion Hst'; subst st'; clear Hst'.
             rewrite epoch_step_unfold_wf in Hst1 by exact Hwf_a; cbn [epoch_step_core] in Hst1; rewrite Hn1 in Hst1; inversion Hst1; subst st1; clear Hst1.
             left; unfold pp_init_inv.
             repeat (match goal with |- _ /\ _ => split end);
               try (cbn [es_n_roles es_n_slots es_role_threads es_unfenced es_bars es_slots es_roles upd_mbar upd_role]; assumption).
             ++ intros r Hr; cbn [es_roles upd_mbar upd_role]; destruct (Nat.eqb_spec r pp_prod) as [->|];
                  [cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs set_role_vc]; apply Hwg; exact Hr | apply Hwg; exact Hr].
             ++ intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r pp_prod); [unfold pp_prod in *; lia | apply Hge3; exact Hr].
             ++ intros c Hc; unfold set_prog; destruct (Nat.eqb_spec c pp_prod); [unfold pp_prod in *; lia | apply Hcons; exact Hc].
             ++ exists PIFence. repeat (match goal with |- _ /\ _ => split end).
                ** unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
                ** intros s Hs; destruct (Hring s Hs) as [mbf [mbe (Ef & Ee & Hff & Hfe)]].
                   exists mbf, mbe; cbn [es_mbars upd_mbar upd_role].
                   rewrite (proj2 (Nat.eqb_neq (pp_mfull s) (pp_mping1 R)) ltac:(unfold pp_mfull, pp_mping1; lia)).
                   rewrite (proj2 (Nat.eqb_neq (pp_mempty R s) (pp_mping1 R)) ltac:(unfold pp_mempty, pp_mping1; lia)).
                   split; [exact Ef | split; [exact Ee | split; [exact (pp_mbar_fresh_false_vc _ _ _ _ Hff) | exact (pp_mbar_fresh_false_vc _ _ _ _ Hfe)]]].
                ** exists mb0; split; [cbn [es_mbars upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq (pp_mping0 R) (pp_mping1 R)) ltac:(unfold pp_mping0, pp_mping1; lia)); exact Emb0|].
                   exact (pp_mbar_fresh_false_vc _ _ _ _ Hfr0).
                ** eexists; split; [cbn [es_mbars upd_mbar upd_role]; rewrite Nat.eqb_refl; reflexivity|].
                   unfold pp_mbar_fresh; cbn; repeat split; try discriminate.
                ** intros m Hm Hn0' Hn1'; cbn [es_mbars upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq m (pp_mping1 R)) Hn1'); apply Hnone; assumption.
          -- (* PIFence *)
             destruct Hppc as (Hpp & Hring & [mb0 [Emb0 Hfr0]] & [mb1 [Emb1 Hfr1]] & Hnone).
             rewrite Hpp in H; cbn [app] in H; inversion H; subst a rest; clear H.
             assert (Hwf_a : act_wf st (ActFenceMbarInit pp_prod) = true)
               by (apply (pp_act_wf_mbar_op st _ Hnr Hth); unfold pp_prod; simpl; lia).
             assert (Hstep : exists st1, epoch_step st (ActFenceMbarInit pp_prod) = Some st1).
             { eexists; rewrite epoch_step_unfold_wf by exact Hwf_a; cbn [epoch_step_core]; reflexivity. }
             destruct Hstep as [st1 Hst1].
             split; [eapply pp_step_outcome_of_step; exact Hst1|].
             intros st' Hst'; rewrite Hst1 in Hst'; inversion Hst'; subst st'; clear Hst'.
             rewrite epoch_step_unfold_wf in Hst1 by exact Hwf_a; cbn [epoch_step_core] in Hst1; inversion Hst1; subst st1; clear Hst1.
             left; unfold pp_init_inv.
             repeat (match goal with |- _ /\ _ => split end);
               try (cbn [es_n_roles es_n_slots es_role_threads es_unfenced es_bars es_slots es_roles]; assumption).
             ++ intros r Hr; unfold set_prog; destruct (Nat.eqb_spec r pp_prod); [unfold pp_prod in *; lia | apply Hge3; exact Hr].
             ++ intros c Hc; unfold set_prog; destruct (Nat.eqb_spec c pp_prod); [unfold pp_prod in *; lia | apply Hcons; exact Hc].
             ++ exists PIBar. repeat (match goal with |- _ /\ _ => split end).
                ** unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
                ** intros s Hs; destruct (Hring s Hs) as [mbf [mbe (Ef & Ee & Hff & Hfe)]].
                   eexists; eexists; cbn [es_mbars]; rewrite Ef, Ee.
                   destruct Hff as (Ff1 & Ff2 & Ff3 & _ & Ff5 & Ff6 & Ff7 & Ff8 & Ff9 & Ff10).
                   destruct Hfe as (Fe1 & Fe2 & Fe3 & _ & Fe5 & Fe6 & Fe7 & Fe8 & Fe9 & Fe10).
                   rewrite Ff2, Fe2, !Nat.eqb_refl.
                   split; [reflexivity | split; [reflexivity | split; unfold pp_mbar_fresh; cbn; repeat (match goal with |- _ /\ _ => split end); try reflexivity; try assumption; intros _; lia]].
                ** eexists; cbn [es_mbars]; rewrite Emb0.
                   destruct Hfr0 as (F1 & F2 & F3 & _ & F5 & F6 & F7 & F8 & F9 & F10).
                   rewrite F2, Nat.eqb_refl.
                   split; [reflexivity | unfold pp_mbar_fresh; cbn; repeat (match goal with |- _ /\ _ => split end); try reflexivity; try assumption; intros _; lia].
                ** eexists; cbn [es_mbars]; rewrite Emb1.
                   destruct Hfr1 as (F1 & F2 & F3 & _ & F5 & F6 & F7 & F8 & F9 & F10).
                   rewrite F2, Nat.eqb_refl.
                   split; [reflexivity | unfold pp_mbar_fresh; cbn; repeat (match goal with |- _ /\ _ => split end); try reflexivity; try assumption; intros _; lia].
                ** intros m Hm Hn0' Hn1'; cbn [es_mbars]; rewrite Hnone by assumption; reflexivity.
          -- (* PIBar: head is pp_bar0, impossible for ReadyRole since act_role pp_bar0 = None *)
             destruct Hppc as [Hpp _]; rewrite Hpp in H; inversion H; subst a; discriminate H0.
        * (* Consumer r < 2 *)
          destruct (Hcons r Hrc) as [pre [Hsc Hpr]].
          destruct pre as [|a0 pre']; [rewrite Hpr in H; cbn [app] in H; inversion H; subst a; discriminate H0|].
          rewrite Hpr in H; cbn [app] in H; inversion H; subst a rest; clear H.
          cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha0 Hrest].
          destruct (pp_sc_step_single st r a0 Hnr Hth Hrlt3 Ha0) as [st1 (Hst1 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & _)].
          { intros rg _; unfold reg_in_flight; destruct (Hwg r Hrlt3) as [Hq [_ Hpr']].
            rewrite Hq, Hpr'; reflexivity. }
          split; [eapply pp_step_outcome_of_step; exact Hst1|].
          intros st' Hst'; rewrite Hst1 in Hst'; inversion Hst'; subst st'; clear Hst'.
          left; unfold pp_init_inv.
          repeat (match goal with |- _ /\ _ => split end); try congruence.
          -- intros q Hq; destruct (H11 q) as (_ & Hq' & Hs' & Hp'); rewrite Hq', Hs', Hp'; apply Hwg; exact Hq.
          -- intros q Hq; unfold set_prog; destruct (Nat.eqb_spec q r); [lia | apply Hge3; exact Hq].
          -- intros c Hc; unfold set_prog; destruct (Nat.eqb_spec c r) as [->|Hneq].
             ++ exists pre'; split; [exact Hrest | reflexivity].
             ++ apply Hcons; exact Hc.
          -- exists ppc.
             assert (Hrp_eq : set_prog p r (pre' ++ pp_bar0 :: pp_role_main rp P r) pp_prod = p pp_prod)
               by (unfold set_prog, pp_prod; destruct (Nat.eqb_spec 2 r); [lia | reflexivity]).
             assert (Hvcp_eq : rs_vc (es_roles st1 pp_prod) = rs_vc (es_roles st pp_prod))
               by (destruct (H11 pp_prod) as [Hv _]; exact Hv).
             destruct ppc; rewrite Hrp_eq, ?H5, ?Hvcp_eq; exact Hppc.
    - (* ReadyBar *)
      assert (Hbe : ActBarSync b ps nt = pp_bar0).
      { destruct Hinv as (_ & _ & _ & _ & _ & _ & _ & Hge3 & Hcons & [ppc Hppc]).
        destruct ps as [|r0 ps']; [contradiction|].
        destruct (H0 r0 (or_introl eq_refl)) as [rest0 Hr0].
        destruct (le_lt_dec 3 r0) as [H3|Hlt3]; [rewrite Hge3 in Hr0 by exact H3; discriminate|].
        destruct (le_lt_dec 2 r0) as [H2|Hrc].
        - assert (r0 = pp_prod) by (unfold pp_prod; lia); subst r0.
          destruct ppc as [pre|k|k| | | |].
          + destruct Hppc as (Hsc & Hpp & _); destruct pre as [|a0 rest].
            * rewrite <- pp_mbar_inits_from_0, pp_mbar_inits_from_unfold in Hpp by lia; rewrite Hpp in Hr0; discriminate.
            * rewrite Hpp in Hr0; inversion Hr0; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
          + destruct Hppc as (Hk & Hpp & _); rewrite pp_mbar_inits_from_unfold in Hpp by exact Hk; rewrite Hpp in Hr0; discriminate.
          + destruct Hppc as (_ & Hpp & _); rewrite Hpp in Hr0; discriminate.
          + destruct Hppc as (Hpp & _); rewrite Hpp in Hr0; discriminate.
          + destruct Hppc as (Hpp & _); rewrite Hpp in Hr0; discriminate.
          + destruct Hppc as (Hpp & _); rewrite Hpp in Hr0; discriminate.
          + destruct Hppc as (Hpp & _); rewrite Hpp in Hr0; inversion Hr0; reflexivity.
        - destruct (Hcons r0 Hrc) as [pre [Hsc Hpr]].
          destruct pre as [|a0 rest]; [rewrite Hpr in Hr0; inversion Hr0; reflexivity|].
          rewrite Hpr in Hr0; inversion Hr0; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate. }
      inversion Hbe; subst.
      destruct (pp_init_bar0_to_main st p Hinv H0) as [Hok Hnxt].
      split; [exact Hok | intros st' Hst'; right; exact (Hnxt st' Hst')].
    - (* ReadyCluster: impossible because no role ever has head ActClusterSync *)
      destruct Hinv as (_ & _ & _ & _ & _ & _ & _ & Hge3 & Hcons & [ppc Hppc]).
      destruct ps as [|r0 ps']; [contradiction|].
      destruct (H0 r0 (or_introl eq_refl)) as [rest Hr0].
      destruct (le_lt_dec 3 r0) as [H3|Hlt3]; [rewrite Hge3 in Hr0 by exact H3; discriminate|].
      destruct (le_lt_dec 2 r0) as [H2|Hrc].
      + assert (r0 = pp_prod) by (unfold pp_prod; lia); subst r0.
        destruct ppc as [pre|k|k| | | |].
        * destruct Hppc as (Hsc & Hpp & _); destruct pre as [|a0 rest0].
          -- rewrite <- pp_mbar_inits_from_0, pp_mbar_inits_from_unfold in Hpp by lia; rewrite Hpp in Hr0; discriminate.
          -- rewrite Hpp in Hr0; inversion Hr0; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
        * destruct Hppc as (Hk & Hpp & _); rewrite pp_mbar_inits_from_unfold in Hpp by exact Hk; rewrite Hpp in Hr0; discriminate.
        * destruct Hppc as (_ & Hpp & _); rewrite Hpp in Hr0; discriminate.
        * destruct Hppc as (Hpp & _); rewrite Hpp in Hr0; discriminate.
        * destruct Hppc as (Hpp & _); rewrite Hpp in Hr0; discriminate.
        * destruct Hppc as (Hpp & _); rewrite Hpp in Hr0; discriminate.
        * destruct Hppc as (Hpp & _); rewrite Hpp in Hr0; discriminate.
      + destruct (Hcons r0 Hrc) as [pre [Hsc Hp0]].
        destruct pre as [|a0 rest0]; [rewrite Hp0 in Hr0; discriminate|].
        rewrite Hp0 in Hr0; inversion Hr0; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
    - (* ReadyTma: impossible because all init mbars have issued_tmas = 0 *)
      destruct Hinv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & [ppc Hppc]).
      assert (Hiss0 : mb_issued_tmas mb = 0).
      { destruct ppc as [pre|k|k| | | |].
        - destruct Hppc as (_ & _ & Hmn); rewrite Hmn in H; discriminate.
        - destruct Hppc as (_ & _ & Hbef & Hnone).
          destruct (le_lt_dec k m) as [Hkm|Hmk].
          + destruct (le_lt_dec R m) as [HRm|HmR].
            * destruct (le_lt_dec (R + k) m) as [HRkm|HmRk].
              -- rewrite Hnone in H; [discriminate | intros s Hs; unfold pp_mfull, pp_mempty; lia].
              -- destruct (Hbef (m - R) ltac:(lia)) as [mbf [mbe (_ & Ee & _ & Hfe)]].
                 replace (pp_mempty R (m - R)) with m in Ee by (unfold pp_mempty; lia).
                 rewrite Ee in H; inversion H; subst; destruct Hfe as (_&_&_&_&_&_&_&His&_); exact His.
            * rewrite Hnone in H; [discriminate | intros s Hs; unfold pp_mfull, pp_mempty; lia].
          + destruct (Hbef m Hmk) as [mbf [mbe (Ef & _ & Hff & _)]].
            unfold pp_mfull in Ef; rewrite Ef in H; inversion H; subst; destruct Hff as (_&_&_&_&_&_&_&His&_); exact His.
        - destruct Hppc as (Hk & _ & Hbef & [mbfk [Ef Hfk]] & Hnone).
          destruct (Nat.eqb_spec m k) as [->|Hneq].
          + unfold pp_mfull in Ef; rewrite Ef in H; inversion H; subst; destruct Hfk as (_&_&_&_&_&_&_&His&_); exact His.
          + destruct (le_lt_dec k m) as [Hkm|Hmk].
            * destruct (le_lt_dec R m) as [HRm|HmR]; [destruct (le_lt_dec (R + k) m) as [HRkm|HmRk]|].
              -- rewrite Hnone in H; [discriminate | intros s Hs; unfold pp_mfull, pp_mempty; lia | unfold pp_mfull; lia].
              -- destruct (Hbef (m - R) ltac:(lia)) as [mbf [mbe (_ & Ee & _ & Hfe)]].
                 replace (pp_mempty R (m - R)) with m in Ee by (unfold pp_mempty; lia).
                 rewrite Ee in H; inversion H; subst; destruct Hfe as (_&_&_&_&_&_&_&His&_); exact His.
              -- rewrite Hnone in H; [discriminate | intros s Hs; unfold pp_mfull, pp_mempty; lia | unfold pp_mfull; lia].
            * destruct (Hbef m Hmk) as [mbf [mbe (Ef' & _ & Hff & _)]].
              unfold pp_mfull in Ef'; rewrite Ef' in H; inversion H; subst; destruct Hff as (_&_&_&_&_&_&_&His&_); exact His.
        - destruct Hppc as (_ & Hring & Hnone).
          destruct (le_lt_dec R m) as [HRm|HmR]; [destruct (le_lt_dec (2 * R) m) as [H2Rm|Hm2R]|].
          + rewrite Hnone in H; [discriminate | intros s Hs; unfold pp_mfull, pp_mempty; lia].
          + destruct (Hring (m - R) ltac:(lia)) as [mbf [mbe (_ & Ee & _ & Hfe)]].
            replace (pp_mempty R (m - R)) with m in Ee by (unfold pp_mempty; lia).
            rewrite Ee in H; inversion H; subst; destruct Hfe as (_&_&_&_&_&_&_&His&_); exact His.
          + destruct (Hring m HmR) as [mbf [mbe (Ef & _ & Hff & _)]].
            unfold pp_mfull in Ef; rewrite Ef in H; inversion H; subst; destruct Hff as (_&_&_&_&_&_&_&His&_); exact His.
        - destruct Hppc as (_ & Hring & [mb0 [Emb0 Hfr0]] & Hnone).
          destruct (Nat.eqb_spec m (pp_mping0 R)) as [->|Hn0].
          + rewrite Emb0 in H; inversion H; subst; destruct Hfr0 as (_&_&_&_&_&_&_&His&_); exact His.
          + destruct (le_lt_dec R m) as [HRm|HmR]; [destruct (le_lt_dec (2 * R) m) as [H2Rm|Hm2R]|].
            * rewrite Hnone in H; [discriminate | intros s Hs; unfold pp_mfull, pp_mempty; lia | exact Hn0].
            * destruct (Hring (m - R) ltac:(lia)) as [mbf [mbe (_ & Ee & _ & Hfe)]].
              replace (pp_mempty R (m - R)) with m in Ee by (unfold pp_mempty; lia).
              rewrite Ee in H; inversion H; subst; destruct Hfe as (_&_&_&_&_&_&_&His&_); exact His.
            * destruct (Hring m HmR) as [mbf [mbe (Ef & _ & Hff & _)]].
              unfold pp_mfull in Ef; rewrite Ef in H; inversion H; subst; destruct Hff as (_&_&_&_&_&_&_&His&_); exact His.
        - destruct Hppc as (_ & Hring & [mb0 [Emb0 Hfr0]] & [mb1 [Emb1 Hfr1]] & Hnone).
          destruct (Nat.eqb_spec m (pp_mping0 R)) as [->|Hn0];
            [rewrite Emb0 in H; inversion H; subst; destruct Hfr0 as (_&_&_&_&_&_&_&His&_); exact His|].
          destruct (Nat.eqb_spec m (pp_mping1 R)) as [->|Hn1];
            [rewrite Emb1 in H; inversion H; subst; destruct Hfr1 as (_&_&_&_&_&_&_&His&_); exact His|].
          destruct (le_lt_dec R m) as [HRm|HmR]; [destruct (le_lt_dec (2 * R) m) as [H2Rm|Hm2R]|].
          + rewrite Hnone in H; [discriminate | intros s Hs; unfold pp_mfull, pp_mempty; lia | exact Hn0 | exact Hn1].
          + destruct (Hring (m - R) ltac:(lia)) as [mbf [mbe (_ & Ee & _ & Hfe)]].
            replace (pp_mempty R (m - R)) with m in Ee by (unfold pp_mempty; lia).
            rewrite Ee in H; inversion H; subst; destruct Hfe as (_&_&_&_&_&_&_&His&_); exact His.
          + destruct (Hring m HmR) as [mbf [mbe (Ef & _ & Hff & _)]].
            unfold pp_mfull in Ef; rewrite Ef in H; inversion H; subst; destruct Hff as (_&_&_&_&_&_&_&His&_); exact His.
        - destruct Hppc as (_ & Hring & [mb0 [Emb0 Hfr0]] & [mb1 [Emb1 Hfr1]] & Hnone).
          destruct (Nat.eqb_spec m (pp_mping0 R)) as [->|Hn0];
            [rewrite Emb0 in H; inversion H; subst; destruct Hfr0 as (_&_&_&_&_&_&_&His&_); exact His|].
          destruct (Nat.eqb_spec m (pp_mping1 R)) as [->|Hn1];
            [rewrite Emb1 in H; inversion H; subst; destruct Hfr1 as (_&_&_&_&_&_&_&His&_); exact His|].
          destruct (le_lt_dec R m) as [HRm|HmR]; [destruct (le_lt_dec (2 * R) m) as [H2Rm|Hm2R]|].
          + rewrite Hnone in H; [discriminate | intros s Hs; unfold pp_mfull, pp_mempty; lia | exact Hn0 | exact Hn1].
          + destruct (Hring (m - R) ltac:(lia)) as [mbf [mbe (_ & Ee & _ & Hfe)]].
            replace (pp_mempty R (m - R)) with m in Ee by (unfold pp_mempty; lia).
            rewrite Ee in H; inversion H; subst; destruct Hfe as (_&_&_&_&_&_&_&His&_); exact His.
          + destruct (Hring m HmR) as [mbf [mbe (Ef & _ & Hff & _)]].
            unfold pp_mfull in Ef; rewrite Ef in H; inversion H; subst; destruct Hff as (_&_&_&_&_&_&_&His&_); exact His. }
      lia.
  Qed.

  (** *** 6d. Main-phase preservation helpers and step lemmas *)

  Lemma pp_idle_pc_preserve_other : forall st st' p p' c t_next ipc,
    es_roles st' c = es_roles st c ->
    p' c = p c ->
    pp_idle_pc_inv st p c t_next ipc ->
    pp_idle_pc_inv st' p' c t_next ipc.
  Proof.
    intros st st' p p' c t_next ipc Hr Hp (Hq & Hs & Hpr & Hrest).
    unfold pp_idle_pc_inv. rewrite Hr, Hp. repeat split; assumption.
  Qed.

  Lemma pp_prod_pc_preserve_other : forall st st' p p' g_c g_c' ppc,
    rs_vc (es_roles st' pp_prod) = rs_vc (es_roles st pp_prod) ->
    p' pp_prod = p pp_prod ->
    (forall gp mid, ppc = PPMid gp mid ->
      rev_of R g_c' (gp mod R) = gp / R /\
      (forall x, In x (ppr_stage_slots rp (gp mod R)) -> es_slots st' x = es_slots st x)) ->
    pp_prod_pc_inv st p g_c ppc ->
    pp_prod_pc_inv st' p' g_c' ppc.
  Proof.
    intros st st' p p' g_c g_c' ppc Hr Hp Hmid Hinv.
    destruct ppc as [gp pre|gp mid|gp rem|gp post|pre| |post];
      unfold pp_prod_pc_inv in Hinv |- *; try (rewrite Hp; exact Hinv).
    destruct (Hmid gp mid eq_refl) as [Hrev Hsl].
    destruct Hinv as (Hgp & Hsc & _ & Hwr & Hpp).
    rewrite Hp, Hr. repeat (match goal with |- _ /\ _ => split end); try assumption.
    intros x Hx. rewrite Hsl by exact Hx. apply Hwr; exact Hx.
  Qed.

  Lemma pp_act_pc_preserve_other : forall st st' p p' turn g_p g_p' apc,
    let c := turn mod 2 in
    es_roles st' c = es_roles st c ->
    p' c = p c ->
    (forall s q, s < R -> rev_of R (pp_act_g_arr (turn * C) apc) s <= q -> rev_of R g_p s = S q ->
      (exists mbf, es_mbars st (pp_mfull s) = Some mbf /\ mb_phase mbf = S q) ->
      rev_of R g_p' s = S q /\ es_mbars st' (pp_mfull s) = es_mbars st (pp_mfull s) /\
      (forall x, In x (ppr_stage_slots rp s) -> es_slots st' x = es_slots st x)) ->
    pp_act_pc_inv st p turn g_p apc ->
    pp_act_pc_inv st' p' turn g_p' apc.
  Proof.
    intros st st' p p' turn g_p g_p' apc c Hr Hp Hst_done (Hqr & Hpr & Hrest).
    assert (Hwhb : forall s q, s < R -> rev_of R (pp_act_g_arr (turn * C) apc) s <= q -> rev_of R g_p s = S q ->
      (exists mbf, es_mbars st (pp_mfull s) = Some mbf /\ mb_phase mbf = S q) ->
      pp_stage_writer_hb st c s -> pp_stage_writer_hb st' c s).
    { intros s q Hs Hgc Hrev Hmbf Hhb x Hx.
      destruct (Hst_done s q Hs Hgc Hrev Hmbf) as (_ & _ & Hsl).
      rewrite Hsl by exact Hx. rewrite Hr. exact (Hhb x Hx). }
    assert (Hle_at : forall a g, a <= g -> rev_of R a (g mod R) <= g / R).
    { intros a g Hag. rewrite <- (rev_of_at R g ltac:(lia)). apply pp_rev_of_mono; exact Hag. }
    unfold pp_act_pc_inv. fold c. rewrite Hr, Hp.
    split; [exact Hqr | split; [exact Hpr|]].
    destruct apc as [pre|ck pre|ck|ck iss|ck mid|ck|ck| | |];
      try exact Hrest.
    - (* CAChkPre *)
      destruct Hrest as (Hck & Hsc & Hps & Hpr' & Hq & Hpc).
      repeat (match goal with |- _ /\ _ => split end); try assumption.
      destruct (Nat.eqb_spec ck 0) as [->|Hcknz]; [exact Hq|].
      destruct Hq as (Hrevp & Hmbfp & Hhbp & Hgrpp).
      assert (Hsp : (turn * C + ck - 1) mod R < R) by (apply Nat.mod_upper_bound; lia).
      assert (Hle_p : rev_of R (pp_act_g_arr (turn * C) (CAChkPre ck pre)) ((turn * C + ck - 1) mod R) <= (turn * C + ck - 1) / R).
      { cbn [pp_act_g_arr]; rewrite (proj2 (Nat.eqb_neq ck 0) Hcknz); apply Hle_at; lia. }
      destruct (Hst_done _ _ Hsp Hle_p Hrevp Hmbfp) as (Hrevp' & Hmbp' & _).
      repeat (match goal with |- _ /\ _ => split end); try assumption.
      + destruct Hmbfp as [mbfp [Em Hph]]; exists mbfp; rewrite Hmbp'; split; assumption.
      + eapply Hwhb; eassumption.
    - (* CAFence *)
      destruct Hrest as (Hck & Hps & Hpr' & Hq & Hrevs & Hmbfs & Hhbs & Hpc).
      assert (Hs : (turn * C + ck) mod R < R) by (apply Nat.mod_upper_bound; lia).
      assert (Hle_s : rev_of R (pp_act_g_arr (turn * C) (CAFence ck)) ((turn * C + ck) mod R) <= (turn * C + ck) / R).
      { cbn [pp_act_g_arr]; destruct (ck =? 0); apply Hle_at; lia. }
      destruct (Hst_done _ _ Hs Hle_s Hrevs Hmbfs) as (Hrevs' & Hmbs' & _).
      repeat (match goal with |- _ /\ _ => split end); try assumption.
      + destruct (Nat.eqb_spec ck 0) as [->|Hcknz]; [exact Hq|].
        destruct Hq as (Hrevp & Hmbfp & Hhbp & Hgrpp).
        assert (Hsp : (turn * C + ck - 1) mod R < R) by (apply Nat.mod_upper_bound; lia).
        assert (Hle_p : rev_of R (pp_act_g_arr (turn * C) (CAFence ck)) ((turn * C + ck - 1) mod R) <= (turn * C + ck - 1) / R).
        { cbn [pp_act_g_arr]; rewrite (proj2 (Nat.eqb_neq ck 0) Hcknz); apply Hle_at; lia. }
        destruct (Hst_done _ _ Hsp Hle_p Hrevp Hmbfp) as (Hrevp' & Hmbp' & _).
        repeat (match goal with |- _ /\ _ => split end); try assumption.
        * destruct Hmbfp as [mbfp [Em Hph]]; exists mbfp; rewrite Hmbp'; split; assumption.
        * eapply Hwhb; eassumption.
      + destruct Hmbfs as [mbf [Em Hph]]; exists mbf; rewrite Hmbs'; split; assumption.
      + eapply Hwhb; eassumption.
    - (* CAIss *)
      destruct Hrest as (Hck & Hiss & Htr & Hps & Hq & Hrevs & Hmbfs & Hhbs & Hpc).
      assert (Hs : (turn * C + ck) mod R < R) by (apply Nat.mod_upper_bound; lia).
      assert (Hle_s : rev_of R (pp_act_g_arr (turn * C) (CAIss ck iss)) ((turn * C + ck) mod R) <= (turn * C + ck) / R).
      { cbn [pp_act_g_arr]; destruct (ck =? 0); apply Hle_at; lia. }
      destruct (Hst_done _ _ Hs Hle_s Hrevs Hmbfs) as (Hrevs' & Hmbs' & _).
      repeat (match goal with |- _ /\ _ => split end); try assumption.
      + destruct (Nat.eqb_spec ck 0) as [->|Hcknz]; [exact Hq|].
        destruct Hq as (Hrevp & Hmbfp & Hhbp & Hgrpp).
        assert (Hsp : (turn * C + ck - 1) mod R < R) by (apply Nat.mod_upper_bound; lia).
        assert (Hle_p : rev_of R (pp_act_g_arr (turn * C) (CAIss ck iss)) ((turn * C + ck - 1) mod R) <= (turn * C + ck - 1) / R).
        { cbn [pp_act_g_arr]; rewrite (proj2 (Nat.eqb_neq ck 0) Hcknz); apply Hle_at; lia. }
        destruct (Hst_done _ _ Hsp Hle_p Hrevp Hmbfp) as (Hrevp' & Hmbp' & _).
        repeat (match goal with |- _ /\ _ => split end); try assumption.
        * destruct Hmbfp as [mbfp [Em Hph]]; exists mbfp; rewrite Hmbp'; split; assumption.
        * eapply Hwhb; eassumption.
      + destruct Hmbfs as [mbf [Em Hph]]; exists mbf; rewrite Hmbs'; split; assumption.
      + eapply Hwhb; eassumption.
    - (* CAMid *)
      destruct Hrest as (Hck & Hne & Hsc & Hps & Hpr' & Hq & Hrevs & Hmbfs & Hhbs & Hpc).
      assert (Hs : (turn * C + ck) mod R < R) by (apply Nat.mod_upper_bound; lia).
      assert (Hle_s : rev_of R (pp_act_g_arr (turn * C) (CAMid ck mid)) ((turn * C + ck) mod R) <= (turn * C + ck) / R).
      { cbn [pp_act_g_arr]; destruct (ck =? 0); apply Hle_at; lia. }
      destruct (Hst_done _ _ Hs Hle_s Hrevs Hmbfs) as (Hrevs' & Hmbs' & _).
      repeat (match goal with |- _ /\ _ => split end); try assumption.
      + destruct (Nat.eqb_spec ck 0) as [->|Hcknz]; [exact Hq|].
        destruct Hq as (Hrevp & Hmbfp & Hhbp & Hgrpp).
        assert (Hsp : (turn * C + ck - 1) mod R < R) by (apply Nat.mod_upper_bound; lia).
        assert (Hle_p : rev_of R (pp_act_g_arr (turn * C) (CAMid ck mid)) ((turn * C + ck - 1) mod R) <= (turn * C + ck - 1) / R).
        { cbn [pp_act_g_arr]; rewrite (proj2 (Nat.eqb_neq ck 0) Hcknz); apply Hle_at; lia. }
        destruct (Hst_done _ _ Hsp Hle_p Hrevp Hmbfp) as (Hrevp' & Hmbp' & _).
        repeat (match goal with |- _ /\ _ => split end); try assumption.
        * destruct Hmbfp as [mbfp [Em Hph]]; exists mbfp; rewrite Hmbp'; split; assumption.
        * eapply Hwhb; eassumption.
      + destruct Hmbfs as [mbf [Em Hph]]; exists mbf; rewrite Hmbs'; split; assumption.
      + eapply Hwhb; eassumption.
    - (* CAWaitPrev *)
      destruct Hrest as (Hck1 & Hck & Hps & Hpr' & Hrevp & Hmbfp & Hhbp & Hgrpp & Hrevs & Hmbfs & Hhbs & Hpc).
      assert (Hsp : (turn * C + ck - 1) mod R < R) by (apply Nat.mod_upper_bound; lia).
      assert (Hs : (turn * C + ck) mod R < R) by (apply Nat.mod_upper_bound; lia).
      assert (Hle_p : rev_of R (pp_act_g_arr (turn * C) (CAWaitPrev ck)) ((turn * C + ck - 1) mod R) <= (turn * C + ck - 1) / R).
      { cbn [pp_act_g_arr]; rewrite (proj2 (Nat.eqb_neq ck 0) ltac:(lia)); apply Hle_at; lia. }
      assert (Hle_s : rev_of R (pp_act_g_arr (turn * C) (CAWaitPrev ck)) ((turn * C + ck) mod R) <= (turn * C + ck) / R).
      { cbn [pp_act_g_arr]; rewrite (proj2 (Nat.eqb_neq ck 0) ltac:(lia)); apply Hle_at; lia. }
      destruct (Hst_done _ _ Hsp Hle_p Hrevp Hmbfp) as (Hrevp' & Hmbp' & _).
      destruct (Hst_done _ _ Hs Hle_s Hrevs Hmbfs) as (Hrevs' & Hmbs' & _).
      repeat (match goal with |- _ /\ _ => split end); try assumption.
      + destruct Hmbfp as [mbfp [Em Hph]]; exists mbfp; rewrite Hmbp'; split; assumption.
      + eapply Hwhb; eassumption.
      + destruct Hmbfs as [mbf [Em Hph]]; exists mbf; rewrite Hmbs'; split; assumption.
      + eapply Hwhb; eassumption.
    - (* CAArrPrev *)
      destruct Hrest as (Hck1 & Hck & Hps & Hpr' & Hrevp & Hmbfp & Hgrpc & Hrevs & Hmbfs & Hhbs & Hwrp & Hpc).
      assert (Hsp : (turn * C + ck - 1) mod R < R) by (apply Nat.mod_upper_bound; lia).
      assert (Hs : (turn * C + ck) mod R < R) by (apply Nat.mod_upper_bound; lia).
      assert (Hle_p : rev_of R (pp_act_g_arr (turn * C) (CAArrPrev ck)) ((turn * C + ck - 1) mod R) <= (turn * C + ck - 1) / R).
      { cbn [pp_act_g_arr]; rewrite (proj2 (Nat.eqb_neq ck 0) ltac:(lia)); apply Hle_at; lia. }
      assert (Hle_s : rev_of R (pp_act_g_arr (turn * C) (CAArrPrev ck)) ((turn * C + ck) mod R) <= (turn * C + ck) / R).
      { cbn [pp_act_g_arr]; rewrite (proj2 (Nat.eqb_neq ck 0) ltac:(lia)); apply Hle_at; lia. }
      destruct (Hst_done _ _ Hsp Hle_p Hrevp Hmbfp) as (Hrevp' & Hmbp' & Hslp).
      destruct (Hst_done _ _ Hs Hle_s Hrevs Hmbfs) as (Hrevs' & Hmbs' & _).
      repeat (match goal with |- _ /\ _ => split end); try assumption.
      + destruct Hmbfp as [mbfp [Em Hph]]; exists mbfp; rewrite Hmbp'; split; assumption.
      + destruct Hmbfs as [mbf [Em Hph]]; exists mbf; rewrite Hmbs'; split; assumption.
      + eapply Hwhb; eassumption.
      + intros x Hx; rewrite Hslp by exact Hx; exact (Hwrp x Hx).
    - (* CADrainWait *)
      destruct Hrest as (Hps & Hpr' & Hrevl & Hmbfl & Hhbl & Hgrpl & Hpc).
      assert (Hsl : (turn * C + C - 1) mod R < R) by (apply Nat.mod_upper_bound; lia).
      assert (Hle_l : rev_of R (pp_act_g_arr (turn * C) CADrainWait) ((turn * C + C - 1) mod R) <= (turn * C + C - 1) / R).
      { cbn [pp_act_g_arr]; apply Hle_at; lia. }
      destruct (Hst_done _ _ Hsl Hle_l Hrevl Hmbfl) as (Hrevl' & Hmbl' & _).
      repeat (match goal with |- _ /\ _ => split end); try assumption.
      + destruct Hmbfl as [mbfl [Em Hph]]; exists mbfl; rewrite Hmbl'; split; assumption.
      + eapply Hwhb; eassumption.
    - (* CADrainArrEmpty *)
      destruct Hrest as (Hq & Hps & Hpr' & Hrevl & Hmbfl & Hwrl & Hpc).
      assert (Hsl : (turn * C + C - 1) mod R < R) by (apply Nat.mod_upper_bound; lia).
      assert (Hle_l : rev_of R (pp_act_g_arr (turn * C) CADrainArrEmpty) ((turn * C + C - 1) mod R) <= (turn * C + C - 1) / R).
      { cbn [pp_act_g_arr]; apply Hle_at; lia. }
      destruct (Hst_done _ _ Hsl Hle_l Hrevl Hmbfl) as (Hrevl' & Hmbl' & Hsl_eq).
      repeat (match goal with |- _ /\ _ => split end); try assumption.
      + destruct Hmbfl as [mbfl [Em Hph]]; exists mbfl; rewrite Hmbl'; split; assumption.
      + intros x Hx; rewrite Hsl_eq by exact Hx; exact (Hwrl x Hx).
  Qed.

  Lemma pp_main_step_tma : forall st p m mb,
    pp_main_inv st p ->
    es_mbars st m = Some mb ->
    mb_completed_tmas mb < mb_issued_tmas mb ->
    epoch_step_outcome st (ActMbarTmaComplete m) <> StepErr /\
    (forall st', epoch_step st (ActMbarTmaComplete m) = Some st' -> pp_main_inv st' p).
  Proof.
    intros st p m mb
      (Hnr & Hns & Hth & Hunf & Hbar0 & Hge3 & Hpq & Hps & Hpr &
       turn & ppc & g_c_arr & ret_s &
       Hturn & Hgc_le & Hgp_le & Hping0 & Hping1 & Hmb_none & Hppc & Hstages & Hcons) Emb Hlt.
    (* Deduce m = pp_mfull s for some s < R with TMA in flight! *)
    assert (Hm_full : m < R).
    { destruct (le_lt_dec R m) as [Hge|HltR]; [|exact HltR].
      destruct (le_lt_dec (2 * R) m) as [Hge2|Hlt2R].
      - destruct (Nat.eqb_spec m (pp_mping0 R)) as [->|Hn0].
        + destruct Hping0 as [mb0 (E0 & _&_&_&_&_&_&_&His0&_)]; rewrite E0 in Emb; inversion Emb; subst; lia.
        + destruct (Nat.eqb_spec m (pp_mping1 R)) as [->|Hn1].
          * destruct Hping1 as [mb1 (E1 & _&_&_&_&_&_&_&His1&_)]; rewrite E1 in Emb; inversion Emb; subst; lia.
          * rewrite Hmb_none in Emb; [discriminate | intros s Hs; unfold pp_mfull, pp_mempty; lia | exact Hn0 | exact Hn1].
      - destruct (Hstages (m - R) ltac:(lia)) as (_&_& mbf & mbe & _ & Ee & _&_&_&_&_&_&_&_&_&_&His&_).
        replace (pp_mempty R (m - R)) with m in Ee by (unfold pp_mempty; lia).
        rewrite Ee in Emb; inversion Emb; subst; lia. }
    set (s := m).
    pose proof (Hstages s Hm_full) as Hs_inv.
    unfold pp_safe_stage_inv in Hs_inv.
    set (qp := rev_of R (pp_prod_g_end ppc) s) in *.
    set (qc := rev_of R g_c_arr s) in *.
    set (L := length (ppr_stage_slots rp s)) in *.
    destruct Hs_inv as (Hle1 & Hle2 & mbf & mbe & Embf & Embe & Hiaf & Hiae & Hirf & Hire & Hfnf & Hfne &
                        Hivc & Hpe & Hae & Htxe & Hise & Hce & Hpse & Hcvce & Hcase).
    unfold pp_mfull in Embf; fold s in Embf, Emb; rewrite Embf in Emb; inversion Emb; subst mbf; clear Emb.
    destruct (Nat.eqb_spec qp qc) as [Heq|Hneq].
    { destruct Hcase as (_&_&_&_&_&His&_). lia. }
    destruct Hcase as [(_&_&_&_&His&_)|
      (Hphf & Hret_neq & Harf & Htx1 & Htxsum & Hclei & Hcvcf & Hps_in & Hiss_case & Hocc0)].
    { lia. }
    assert (Hwf_a : act_wf st (ActMbarTmaComplete s) = true)
      by (apply (act_wf_of_layout st _ 3 pp_threads Hnr Hth pp_layout_ok); reflexivity).
    destruct (mb_pending_tx mb) as [|tx'] eqn:Etx; [lia|].
    set (mb1 := mk_mbar_record (mb_init_arrivals mb) (mb_init_role mb) (mb_init_vc mb) (mb_fenced_init mb)
                  (mb_phase mb) (mb_arrived mb) tx' (mb_issued_tmas mb)
                  (S (mb_completed_tmas mb)) (mb_phase_vc mb) (mb_phase_slots mb) (mb_completed_vcs mb)).
    set (st1 := mbar_maybe_complete st s mb1).
    assert (Hst1 : epoch_step st (ActMbarTmaComplete s) = Some st1).
    { rewrite epoch_step_unfold_wf by exact Hwf_a; cbn [epoch_step_core].
      rewrite Embf, Etx, (proj2 (Nat.ltb_lt _ _) Hlt). reflexivity. }
    split; [eapply pp_step_outcome_of_step; exact Hst1|].
    intros st' Hst'; rewrite Hst1 in Hst'; inversion Hst'; subst st'; clear Hst'.
    (* Two subcases: tx' = 0 (all TMAs complete!) vs tx' >= 1 (still in flight) *)
    destruct (Nat.eqb_spec tx' 0) as [Htx_eq0|Htx_ge1].
    - (* All TMAs complete! Note iss_rem MUST be None (since pending_tx=1 -> completed = L-1 -> issued = L -> rem = []) *)
      assert (Hiss_none : (match ppc with PPTma gp rem => if s =? gp mod R then Some rem else None | _ => None end) = None).
      { destruct (match ppc with PPTma gp rem => if s =? gp mod R then Some rem else None | _ => None end) as [rem|] eqn:Erem; [|reflexivity].
        destruct Hiss_case as (Hne & _ & _ & Hlen & _).
        destruct rem; [contradiction | cbn [length] in Hlen; lia]. }
      rewrite Hiss_none in Hiss_case. destruct Hiss_case as [Hiss_L Hslots_tma].
      assert (Hcomp_cond : (mb_arrived mb1 =? mb_init_arrivals mb1) && (mb_pending_tx mb1 =? 0) &&
                           (mb_completed_tmas mb1 =? mb_issued_tmas mb1) = true).
      { unfold mb1; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas].
        rewrite Harf, Hiaf, Htx_eq0, Hiss_L. rewrite !andb_true_iff, !Nat.eqb_eq. lia. }
      unfold st1, mbar_maybe_complete. rewrite Hcomp_cond.
      set (env_r := role_env st).
      set (env_ep := S (rs_vc (es_roles st env_r) env_r)).
      set (cvc_f := vc_set env_r env_ep (mb_phase_vc mb1)).
      set (mb_done := mk_mbar_record (mb_init_arrivals mb1) (mb_init_role mb1) (mb_init_vc mb1) (mb_fenced_init mb1)
                        (S (mb_phase mb1)) 0 0 0 0 vc_empty []
                        (fun p' => if Nat.eqb p' (mb_phase mb1) then Some cvc_f else mb_completed_vcs mb1 p')).
      set (st_base := upd_mbar (upd_role st env_r (set_role_vc (es_roles st env_r) (vc_set env_r env_ep (rs_vc (es_roles st env_r))))) s mb_done).
      set (fold_step := fun (acc : epoch_state) (x : slot_id) =>
        let sl := es_slots acc x in
        match sl_owner sl with
        | OwnerTma m' p' =>
            if Nat.eqb m' s && Nat.eqb p' (mb_phase mb1)
            then upd_slot acc x (mk_slot_record (Some (env_r, env_ep)) [] VisBoth OwnerNone)
            else acc
        | _ => acc
        end).
      set (st_fin := fold_left fold_step (mb_phase_slots mb1) st_base).
      assert (Henv_eq : env_r = pp_env_role) by (unfold env_r, role_env, pp_env_role; lia).
      assert (Hfold_meta : forall ls acc,
        es_n_roles (fold_left fold_step ls acc) = es_n_roles acc /\
        es_n_slots (fold_left fold_step ls acc) = es_n_slots acc /\
        es_role_threads (fold_left fold_step ls acc) = es_role_threads acc /\
        es_unfenced (fold_left fold_step ls acc) = es_unfenced acc /\
        es_bars (fold_left fold_step ls acc) = es_bars acc /\
        es_mbars (fold_left fold_step ls acc) = es_mbars acc /\
        es_roles (fold_left fold_step ls acc) = es_roles acc).
      { induction ls as [|x ls IH]; intro acc; [repeat split; reflexivity|].
        cbn [fold_left]. destruct (IH (fold_step acc x)) as (A1&A2&A3&A4&A5&A6&A7).
        unfold fold_step in A1, A2, A3, A4, A5, A6, A7; cbv zeta in A1, A2, A3, A4, A5, A6, A7.
        cbn [fold_left]; unfold fold_step; cbv zeta.
        destruct (sl_owner (es_slots acc x)) as [| |m' p'| | |];
          try (repeat split; assumption).
        destruct (Nat.eqb m' s && Nat.eqb p' (mb_phase mb1));
          repeat split; assumption. }
      destruct (Hfold_meta (mb_phase_slots mb1) st_base) as (Fm1 & Fm2 & Fm3 & Fm4 & Fm5 & Fm6 & Fm7).
      fold st_fin in Fm1, Fm2, Fm3, Fm4, Fm5, Fm6, Fm7.
      assert (Hfold_out : forall ls acc x, ~ In x ls -> es_slots (fold_left fold_step ls acc) x = es_slots acc x).
      { induction ls as [|y ls IH]; intros acc x Hnin; [reflexivity|].
        cbn [fold_left]. rewrite IH by (intro Hin; apply Hnin; right; exact Hin).
        unfold fold_step; cbv zeta. destruct (sl_owner (es_slots acc y)) as [| |m' p'| | |]; try reflexivity.
        destruct (Nat.eqb m' s && Nat.eqb p' (mb_phase mb1)); [|reflexivity].
        cbn [es_slots upd_slot]. rewrite (proj2 (Nat.eqb_neq x y) ltac:(intro He; apply Hnin; left; congruence)); reflexivity. }
      assert (Hfold_in : forall ls acc x,
        In x ls ->
        (es_slots acc x = mk_slot_record (Some (env_r, env_ep)) [] VisBoth OwnerNone \/
         sl_owner (es_slots acc x) = OwnerTma s (mb_phase mb1)) ->
        es_slots (fold_left fold_step ls acc) x = mk_slot_record (Some (env_r, env_ep)) [] VisBoth OwnerNone).
      { induction ls as [|y ls IH]; intros acc x Hin Hacc; [destruct Hin|].
        cbn [fold_left]. destruct (in_dec Nat.eq_dec x ls) as [Hin_tl|Hnin_tl].
        - apply IH; [exact Hin_tl|].
          unfold fold_step; cbv zeta. destruct (Nat.eqb_spec x y) as [<-|Hxy].
          + destruct Hacc as [Heq|Hown]; [rewrite Heq; cbn [sl_owner]; left; exact Heq|].
            rewrite Hown, !Nat.eqb_refl. cbn [andb es_slots upd_slot]. rewrite Nat.eqb_refl. left; reflexivity.
          + destruct (sl_owner (es_slots acc y)) as [| |m' p'| | |]; try exact Hacc.
            destruct (Nat.eqb m' s && Nat.eqb p' (mb_phase mb1)); [|exact Hacc].
            cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq x y) Hxy); exact Hacc.
        - destruct Hin as [<-|Hin_tl']; [|contradiction].
          rewrite Hfold_out by exact Hnin_tl.
          unfold fold_step; cbv zeta. destruct Hacc as [Heq|Hown]; [rewrite Heq; exact Heq|].
          rewrite Hown, !Nat.eqb_refl. cbn [andb es_slots upd_slot]. rewrite Nat.eqb_refl; reflexivity. }
      assert (Hroles_user : forall r, r < 3 -> es_roles st_fin r = es_roles st r).
      { intros r Hr. rewrite Fm7. unfold st_base; cbn [es_roles upd_mbar upd_role].
        rewrite (proj2 (Nat.eqb_neq r env_r) ltac:(unfold pp_env_role in *; lia)); reflexivity. }
      assert (Hslots_other : forall s' x, s' < R -> s' <> s -> In x (ppr_stage_slots rp s') -> es_slots st_fin x = es_slots st x).
      { intros s' x Hs' Hneq' Hx. unfold st_fin. rewrite Hfold_out.
        - unfold st_base; cbn [es_slots upd_mbar upd_role]; reflexivity.
        - intro Hin. apply Hps_in in Hin.
          exact (Hdisj_s s s' x Hm_full Hs' ltac:(lia) Hin Hx). }
      assert (Hslots_s : forall x, In x (ppr_stage_slots rp s) ->
        es_slots st_fin x = mk_slot_record (Some (pp_env_role, env_ep)) [] VisBoth OwnerNone).
      { intros x Hx. destruct (Hslots_tma x Hx) as [Hin Hown].
        rewrite <- Henv_eq. unfold st_fin. apply Hfold_in; [exact Hin|].
        right. unfold st_base; cbn [es_slots upd_mbar upd_role]. unfold mb1; cbn [mb_phase]. rewrite Hphf. exact Hown. }
      unfold pp_main_inv.
      repeat (match goal with |- _ /\ _ => split end);
        try (rewrite Fm1 || rewrite Fm2 || rewrite Fm3 || rewrite Fm4 || rewrite Fm5);
        try assumption;
        try (rewrite Hroles_user by (unfold pp_prod; lia); assumption).
      exists turn, ppc, g_c_arr, ret_s.
      repeat (match goal with |- _ /\ _ => split end); try assumption.
      + eapply (pp_safe_ping_preserve st st_fin); [|intros r Hr; rewrite Hroles_user by exact Hr; lia | exact Hping0].
        rewrite Fm6; unfold st_base; cbn [es_mbars upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq (pp_mping0 R) s) ltac:(unfold pp_mping0; lia)); reflexivity.
      + eapply (pp_safe_ping_preserve st st_fin); [|intros r Hr; rewrite Hroles_user by exact Hr; lia | exact Hping1].
        rewrite Fm6; unfold st_base; cbn [es_mbars upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq (pp_mping1 R) s) ltac:(unfold pp_mping1; lia)); reflexivity.
      + intros m0 H1 H2 H3. rewrite Fm6; unfold st_base; cbn [es_mbars upd_mbar upd_role].
        destruct (H1 s Hm_full) as [Hns0 _]. unfold pp_mfull in Hns0.
        rewrite (proj2 (Nat.eqb_neq m0 s) Hns0). apply Hmb_none; assumption.
      + eapply pp_prod_pc_preserve_other; [rewrite Hroles_user by (unfold pp_prod; lia); reflexivity | reflexivity | | exact Hppc].
        intros gp mid Hpp_eq; subst ppc. cbn [pp_prod_g_end] in qp.
        assert (Hs_neq_gp : gp mod R <> s).
        { intro Heq_gp. destruct Hppc as (_&_&Hrev_gc&_). rewrite Heq_gp in Hrev_gc.
          unfold qp, qc in Hneq. rewrite <- Heq_gp, rev_of_at in Hneq by lia.
          rewrite Heq_gp in Hneq. lia. }
        split.
        * destruct Hppc as (_&_&Hrev_gc&_); exact Hrev_gc.
        * intros x Hx. apply (Hslots_other (gp mod R) x); [apply Nat.mod_upper_bound; lia | exact Hs_neq_gp | exact Hx].
      + intros s' Hs'. destruct (Nat.eqb_spec s' s) as [->|Hneq'].
        * unfold pp_safe_stage_inv. fold qp qc L.
          split; [exact Hle1 | split; [exact Hle2|]].
          exists mb_done, mbe.
          rewrite Fm6; unfold st_base; cbn [es_mbars upd_mbar upd_role].
          rewrite Nat.eqb_refl, (proj2 (Nat.eqb_neq (pp_mempty R s) s) ltac:(unfold pp_mempty; lia)), Embe.
          repeat (match goal with |- _ /\ _ => split end);
            try assumption; try reflexivity.
          -- intros r Hr. rewrite Hroles_user by exact Hr. apply Hivc; exact Hr.
          -- intros Hqc. destruct (Hcvce Hqc) as [cvc_e [He Hwr]]. exists cvc_e; split; [exact He|].
             intros Heq_c; lia.
          -- rewrite (proj2 (Nat.eqb_neq qp qc) Hneq). left.
             unfold mb_done, mb1; cbn [mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_slots mb_completed_vcs].
             rewrite Hphf. repeat (match goal with |- _ /\ _ => split end); try reflexivity; try exact Hiss_none.
             exists cvc_f, env_ep. rewrite Nat.eqb_refl. split; [reflexivity|].
             split; [unfold cvc_f, vc_set; rewrite Henv_eq, Nat.eqb_refl; lia|].
             split; [rewrite Fm7; unfold st_base; cbn [es_roles upd_mbar upd_role]; rewrite <- Henv_eq, Nat.eqb_refl; cbn [rs_vc set_role_vc]; unfold vc_set; rewrite Nat.eqb_refl; lia|].
             intros x Hx. rewrite Hslots_s by exact Hx; cbn [sl_writer sl_proxy sl_owner sl_readers].
             repeat split; try reflexivity.
             unfold owner_eq_wgmma; intros r Hr; unfold pcrp in Hr; cbn [pcr_n_cons pp_as_pc_rp] in Hr.
             rewrite Hroles_user by lia; apply Hocc0; [lia | exact Hx].
        * eapply pp_safe_stage_preserve; [ | | | | | | | exact (Hstages s' Hs')].
          -- rewrite Fm6; unfold st_base; cbn [es_mbars upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq (pp_mfull s') s) ltac:(unfold pp_mfull; lia)); reflexivity.
          -- rewrite Fm6; unfold st_base; cbn [es_mbars upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq (pp_mempty R s') s) ltac:(unfold pp_mempty; lia)); reflexivity.
          -- intros x Hx; apply (Hslots_other s' x Hs' Hneq' Hx).
          -- intros r Hr; rewrite Hroles_user by exact Hr; lia.
          -- intros q; rewrite Hroles_user by (unfold pp_prod; lia); lia.
          -- rewrite Fm7; unfold st_base; cbn [es_roles upd_mbar upd_role]; rewrite <- Henv_eq, Nat.eqb_refl; cbn [rs_vc set_role_vc]; unfold vc_set; rewrite Nat.eqb_refl; unfold env_ep; lia.
          -- intros r x Hr Hx; rewrite Hroles_user by lia; reflexivity.
      + destruct (turn <? 2 * T).
        * destruct Hcons as (apc & ipc & Hgca & Hrets & Hapc & Hipc).
          exists apc, ipc. repeat (match goal with |- _ /\ _ => split end); [exact Hgca | exact Hrets | |].
          -- eapply pp_act_pc_preserve_other; [apply Hroles_user; pose proof (Nat.mod_upper_bound turn 2 ltac:(lia)); lia | reflexivity | | exact Hapc].
             intros s' q Hs' Hle_gc Hrev [mbf' [Em' Hph']].
             assert (Hs_neq' : s' <> s).
             { intro Heq'; subst s'. unfold pp_mfull in Em'. rewrite Embf in Em'; inversion Em'; subst mbf'.
               rewrite <- Hgca in Hle_gc; fold qc in Hle_gc; lia. }
             repeat split; [exact Hrev| |].
             ++ rewrite Fm6; unfold st_base; cbn [es_mbars upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq (pp_mfull s') s) ltac:(unfold pp_mfull; lia)); reflexivity.
             ++ intros x Hx; apply (Hslots_other s' x Hs' Hs_neq' Hx).
          -- eapply pp_idle_pc_preserve_other; [apply Hroles_user; destruct (turn mod 2); lia | reflexivity | exact Hipc].
        * destruct Hcons as (Hgca & Hrets & ipc0 & ipc1 & Hipc0 & Hipc1).
          repeat (match goal with |- _ /\ _ => split end); [exact Hgca | exact Hrets|].
          exists ipc0, ipc1; split;
            [eapply pp_idle_pc_preserve_other; [apply Hroles_user; lia | reflexivity | exact Hipc0]
            |eapply pp_idle_pc_preserve_other; [apply Hroles_user; lia | reflexivity | exact Hipc1]].
    - (* Still pending_tx >= 2: TMA still in flight *)
      assert (Hcomp_false : (mb_arrived mb1 =? mb_init_arrivals mb1) && (mb_pending_tx mb1 =? 0) &&
                            (mb_completed_tmas mb1 =? mb_issued_tmas mb1) = false).
      { unfold mb1; cbn [mb_pending_tx].
        assert (Hnz : (tx' =? 0) = false) by (apply Nat.eqb_neq; lia).
        rewrite Hnz, andb_false_r; reflexivity. }
      unfold st1, mbar_maybe_complete. rewrite Hcomp_false.
      unfold pp_main_inv.
      repeat (match goal with |- _ /\ _ => split end);
        try (cbn [es_n_roles es_n_slots es_role_threads es_unfenced es_bars es_roles upd_mbar]; assumption).
      exists turn, ppc, g_c_arr, ret_s.
      repeat (match goal with |- _ /\ _ => split end); try assumption.
      + eapply pp_safe_ping_preserve; [cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq (pp_mping0 R) s) ltac:(unfold pp_mping0; lia)); reflexivity | intros r Hr; reflexivity | exact Hping0].
      + eapply pp_safe_ping_preserve; [cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq (pp_mping1 R) s) ltac:(unfold pp_mping1; lia)); reflexivity | intros r Hr; reflexivity | exact Hping1].
      + intros m0 H1 H2 H3. cbn [es_mbars upd_mbar]. destruct (H1 s Hm_full) as [Hns0 _].
        unfold pp_mfull in Hns0; rewrite (proj2 (Nat.eqb_neq m0 s) Hns0); apply Hmb_none; assumption.
      + intros s' Hs'. destruct (Nat.eqb_spec s' s) as [->|Hneq'].
        * unfold pp_safe_stage_inv; fold qp qc L.
          split; [exact Hle1 | split; [exact Hle2|]].
          exists mb1, mbe. cbn [es_mbars upd_mbar].
          rewrite Nat.eqb_refl, (proj2 (Nat.eqb_neq (pp_mempty R s) s) ltac:(unfold pp_mempty; lia)), Embe.
          repeat (match goal with |- _ /\ _ => split end); try assumption; try reflexivity.
          rewrite (proj2 (Nat.eqb_neq qp qc) Hneq). right.
          unfold mb1; cbn [mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_slots mb_completed_vcs].
          repeat (match goal with |- _ /\ _ => split end); try assumption; try lia.
        * eapply (pp_safe_stage_preserve st); [ | | | | | | | exact (Hstages s' Hs')].
          -- cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq (pp_mfull s') s) ltac:(unfold pp_mfull; lia)); reflexivity.
          -- cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq (pp_mempty R s') s) ltac:(unfold pp_mempty; lia)); reflexivity.
          -- intros x _; reflexivity.
          -- intros r _; apply Nat.le_refl.
          -- intros q; apply Nat.le_refl.
          -- apply Nat.le_refl.
          -- intros r x _ _; reflexivity.
      + destruct (turn <? 2 * T).
        * destruct Hcons as (apc & ipc & Hgca & Hrets & Hapc & Hipc).
          exists apc, ipc. repeat (match goal with |- _ /\ _ => split end); [exact Hgca | exact Hrets | | exact Hipc].
          eapply (pp_act_pc_preserve_other st); [reflexivity | reflexivity | | exact Hapc].
          intros s' q Hs' Hle_gc Hrev [mbf' [Em' Hph']].
          assert (Hs_neq' : s' <> s).
          { intro Heq'; subst s'. unfold pp_mfull in Em'. rewrite Embf in Em'; inversion Em'; subst mbf'.
            rewrite <- Hgca in Hle_gc; fold qc in Hle_gc; lia. }
          split; [exact Hrev | split; [cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq (pp_mfull s') s) ltac:(unfold pp_mfull; lia)); reflexivity | intros x _; reflexivity]].
        * destruct Hcons as (Hgca & Hrets & ipc0 & ipc1 & Hipc0 & Hipc1).
          repeat (match goal with |- _ /\ _ => split end); [exact Hgca | exact Hrets|].
          exists ipc0, ipc1; split; [exact Hipc0 | exact Hipc1].
  Qed.

  Lemma pp_main_bar_head_check : forall st p b ps nt,
    pp_main_inv st p ->
    ps <> [] ->
    (forall r, In r ps -> exists rest, p r = ActBarSync b ps nt :: rest) ->
    ActBarSync b ps nt = pp_bar0.
  Proof.
    intros st p b ps nt
      (_ & _ & _ & _ & _ & Hge3 & _ & _ & _ &
       turn & ppc & g_c_arr & ret_s &
       Hturn & _ & _ & _ & _ & _ & Hppc & _ & Hcons) Hne Hrd.
    destruct ps as [|r0 ps']; [contradiction|].
    destruct (Hrd r0 (or_introl eq_refl)) as [rest0 Hr0].
    destruct (le_lt_dec 3 r0) as [H3|Hlt3]; [rewrite Hge3 in Hr0 by exact H3; discriminate|].
    destruct (le_lt_dec 2 r0) as [H2|Hrc].
    - assert (r0 = pp_prod) by (unfold pp_prod; lia); subst r0.
      destruct ppc as [gp pre|gp mid|gp rem|gp post|pre| |post];
        unfold pp_prod_pc_inv in Hppc.
      + destruct Hppc as (_ & Hsc & Hpp). destruct pre as [|a0 r']; [rewrite Hpp in Hr0; discriminate|].
        rewrite Hpp in Hr0; inversion Hr0; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
      + destruct Hppc as (_ & Hsc & _ & _ & Hpp). destruct mid as [|a0 r']; [rewrite Hpp in Hr0; discriminate|].
        rewrite Hpp in Hr0; inversion Hr0; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
      + destruct Hppc as (_ & Hne' & Hpp). destruct rem; [contradiction | rewrite Hpp in Hr0; discriminate].
      + destruct Hppc as (_ & Hne' & Hsc & Hpp). destruct post as [|a0 r']; [contradiction|].
        rewrite Hpp in Hr0; inversion Hr0; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
      + destruct Hppc as (Hne' & Hsc & Hpp). destruct pre as [|a0 r']; [contradiction|].
        rewrite Hpp in Hr0; inversion Hr0; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
      + destruct Hppc as (_ & Hpp). rewrite Hpp in Hr0; inversion Hr0; reflexivity.
      + destruct Hppc as (Hsc & Hpp). destruct post as [|a0 r']; [rewrite Hpp in Hr0; discriminate|].
        rewrite Hpp in Hr0; inversion Hr0; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
    - assert (Hidle_bar : forall c ti ipc, pp_idle_pc_inv st p c ti ipc ->
        p c = ActBarSync b (r0 :: ps') nt :: rest0 -> ActBarSync b (r0 :: ps') nt = pp_bar0).
      { intros c ti ipc (_&_&_&Hi) Hpc. destruct ipc as [pre|pre| |post].
        - destruct Hi as (_ & Hsc & _ & Hp). destruct pre as [|a0 r']; [rewrite Hp in Hpc; discriminate|].
          rewrite Hp in Hpc; inversion Hpc; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
        - destruct Hi as (_ & Hne' & Hsc & Hp). destruct pre as [|a0 r']; [contradiction|].
          rewrite Hp in Hpc; inversion Hpc; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
        - destruct Hi as (_ & _ & Hp). rewrite Hp in Hpc; inversion Hpc; reflexivity.
        - destruct Hi as (_ & Hsc & Hp). destruct post as [|a0 r']; [rewrite Hp in Hpc; discriminate|].
          rewrite Hp in Hpc; inversion Hpc; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate. }
      destruct (turn <? 2 * T).
      + destruct Hcons as (apc & ipc & _ & _ & (_&_&Hapc) & Hipc).
        destruct (Nat.eqb_spec r0 (turn mod 2)) as [Heqc|Hneqc].
        * rewrite <- Heqc in Hapc. destruct apc as [pre|ck pre|ck|ck iss|ck mid|ck|ck| | |].
          -- destruct Hapc as (_ & Hsc & _ & _ & _ & Hp). destruct pre as [|a0 r']; [rewrite Hp in Hr0; discriminate|].
             rewrite Hp in Hr0; inversion Hr0; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
          -- destruct Hapc as (_ & Hsc & _ & _ & _ & Hp). destruct pre as [|a0 r']; [rewrite Hp in Hr0; discriminate|].
             rewrite Hp in Hr0; inversion Hr0; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _].
             destruct (ck =? 0); discriminate Ha.
          -- destruct Hapc as (_&_&_&_&_&_&_&Hp); rewrite Hp in Hr0; discriminate.
          -- destruct Hapc as (_ & Hiss & _&_&_&_&_&_&Hp). destruct iss as [|a0 r']; [rewrite Hp in Hr0; discriminate|].
             rewrite Hp in Hr0; inversion Hr0; subst a0; cbn [forallb] in Hiss; apply andb_prop in Hiss as [Ha _]; discriminate Ha.
          -- destruct Hapc as (_ & Hne' & Hsc & _&_&_&_&_&_&Hp). destruct mid as [|a0 r']; [contradiction|].
             rewrite Hp in Hr0; inversion Hr0; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate Ha.
          -- destruct Hapc as (_&_&_&_&_&_&_&_&_&_&_&Hp); rewrite Hp in Hr0; discriminate.
          -- destruct Hapc as (_&_&_&_&_&_&_&_&_&_&_&Hp); rewrite Hp in Hr0; discriminate.
          -- destruct Hapc as (_&_&_&_&_&_&Hp); rewrite Hp in Hr0; discriminate.
          -- destruct Hapc as (_&_&_&_&_&_&Hp); rewrite Hp in Hr0; discriminate.
          -- destruct Hapc as (_&_&_&Hp); rewrite Hp in Hr0; discriminate.
        * assert (Hr0_ci : r0 = 1 - turn mod 2) by (pose proof (Nat.mod_upper_bound turn 2 ltac:(lia)); lia).
          rewrite <- Hr0_ci in Hipc. exact (Hidle_bar _ _ _ Hipc Hr0).
      + destruct Hcons as (_ & _ & ipc0 & ipc1 & Hipc0 & Hipc1).
        destruct r0 as [|[|r0']]; [exact (Hidle_bar _ _ _ Hipc0 Hr0) | exact (Hidle_bar _ _ _ Hipc1 Hr0) | lia].
  Qed.

  Lemma pp_main_step_bar : forall st p b ps nt,
    pp_main_inv st p ->
    ps <> [] ->
    (forall r, In r ps -> exists rest, p r = ActBarSync b ps nt :: rest) ->
    epoch_step_outcome st (ActBarSync b ps nt) <> StepErr /\
    (forall st', epoch_step st (ActBarSync b ps nt) = Some st' -> pp_main_inv st' (pass_barrier p ps)).
  Proof.
    intros st p b ps nt Hinv Hne Hrd.
    pose proof (pp_main_bar_head_check st p b ps nt Hinv Hne Hrd) as Hbe.
    inversion Hbe; subst b ps nt; clear Hbe.
    destruct Hinv as (Hnr & Hns & Hth & Hunf & Hbar0 & Hge3 & Hpq & Hps & Hpr &
       turn & ppc & g_c_arr & ret_s &
       Hturn & Hgc_le & Hgp_le & Hping0 & Hping1 & Hmb_none & Hppc & Hstages & Hcons).
    (* All 3 roles have head pp_bar0, so ppc = PPTailBar, turn = 2*T, ipc0 = CITailBar, ipc1 = CITailBar *)
    assert (Hppc_bar : ppc = PPTailBar).
    { destruct (Hrd pp_prod ltac:(unfold pp_all_roles, pp_prod; simpl; lia)) as [rest Hr].
      destruct ppc as [gp pre|gp mid|gp rem|gp post|pre| |post]; [| | | | |reflexivity|];
        unfold pp_prod_pc_inv in Hppc.
      - destruct Hppc as (_ & Hsc & Hpp). destruct pre as [|a0 r']; [rewrite Hpp in Hr; discriminate|].
        rewrite Hpp in Hr; inversion Hr; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
      - destruct Hppc as (_ & Hsc & _ & _ & Hpp). destruct mid as [|a0 r']; [rewrite Hpp in Hr; discriminate|].
        rewrite Hpp in Hr; inversion Hr; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
      - destruct Hppc as (_ & Hne' & Hpp). destruct rem; [contradiction | rewrite Hpp in Hr; discriminate].
      - destruct Hppc as (_ & Hne' & Hsc & Hpp). destruct post as [|a0 r']; [contradiction|].
        rewrite Hpp in Hr; inversion Hr; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
      - destruct Hppc as (Hne' & Hsc & Hpp). destruct pre as [|a0 r']; [contradiction|].
        rewrite Hpp in Hr; inversion Hr; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
      - destruct Hppc as (Hsc & Hpp). destruct post as [|a0 r']; [rewrite Hpp in Hr; discriminate|].
        rewrite Hpp in Hr; inversion Hr; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate. }
    subst ppc. destruct Hppc as [Htb Hpp].
    destruct (Nat.ltb_spec turn (2 * T)) as [HltT|HdoneT].
    { (* Impossible: active consumer cannot have head pp_bar0 *)
      destruct Hcons as (apc & _ & _ & _ & (_&_&Hapc) & _).
      destruct (Hrd (turn mod 2) ltac:(pose proof (Nat.mod_upper_bound turn 2 ltac:(lia)); unfold pp_all_roles; simpl; destruct (turn mod 2) as [|[|?]] eqn:E; auto; lia)) as [rest Hr].
      destruct apc as [pre|ck pre|ck|ck iss|ck mid|ck|ck| | |].
      - destruct Hapc as (_ & Hsc & _ & _ & _ & Hp). destruct pre as [|a0 r']; [rewrite Hp in Hr; discriminate|].
        rewrite Hp in Hr; inversion Hr; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
      - destruct Hapc as (_ & Hsc & _ & _ & _ & Hp). destruct pre as [|a0 r']; [rewrite Hp in Hr; discriminate|].
        rewrite Hp in Hr; inversion Hr; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; destruct (ck =? 0); discriminate.
      - destruct Hapc as (_&_&_&_&_&_&_&Hp); rewrite Hp in Hr; discriminate.
      - destruct Hapc as (_ & Hiss & _&_&_&_&_&_&Hp). destruct iss as [|a0 r']; [rewrite Hp in Hr; discriminate|].
        rewrite Hp in Hr; inversion Hr; subst a0; cbn [forallb] in Hiss; apply andb_prop in Hiss as [Ha _]; discriminate.
      - destruct Hapc as (_ & Hne' & Hsc & _&_&_&_&_&_&Hp). destruct mid as [|a0 r']; [contradiction|].
        rewrite Hp in Hr; inversion Hr; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
      - destruct Hapc as (_&_&_&_&_&_&_&_&_&_&_&Hp); rewrite Hp in Hr; discriminate.
      - destruct Hapc as (_&_&_&_&_&_&_&_&_&_&_&Hp); rewrite Hp in Hr; discriminate.
      - destruct Hapc as (_&_&_&_&_&_&Hp); rewrite Hp in Hr; discriminate.
      - destruct Hapc as (_&_&_&_&_&_&Hp); rewrite Hp in Hr; discriminate.
      - destruct Hapc as (_&_&_&Hp); rewrite Hp in Hr; discriminate. }
    destruct Hcons as (Hgca & Hrets & ipc0 & ipc1 & Hipc0 & Hipc1).
    assert (Hidle_must_bar : forall c ipc, c < 2 -> pp_idle_pc_inv st p c T ipc -> ipc = CITailBar).
    { intros c ipc Hc (_&_&_&Hi).
      destruct (Hrd c ltac:(unfold pp_all_roles; simpl; destruct c as [|[|?]]; auto; lia)) as [rest Hr].
      destruct ipc as [pre|pre| |post]; [| |reflexivity|].
      - destruct Hi as (_ & Hsc & _ & Hp); destruct pre as [|a0 r']; [rewrite Hp in Hr; discriminate|].
        rewrite Hp in Hr; inversion Hr; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
      - destruct Hi as (_ & Hne' & Hsc & Hp); destruct pre as [|a0 r']; [contradiction|].
        rewrite Hp in Hr; inversion Hr; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
      - destruct Hi as (_ & Hsc & Hp); destruct post as [|a0 r']; [rewrite Hp in Hr; discriminate|].
        rewrite Hp in Hr; inversion Hr; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate. }
    pose proof (Hidle_must_bar 0 ipc0 ltac:(lia) Hipc0) as E0; subst ipc0.
    pose proof (Hidle_must_bar 1 ipc1 ltac:(lia) Hipc1) as E1; subst ipc1.
    destruct Hipc0 as (H0q & H0s & H0r & _ & _ & Hp0).
    destruct Hipc1 as (H1q & H1s & H1r & _ & _ & Hp1).
    assert (Hwf_b : act_wf st pp_bar0 = true) by (apply (pp_act_wf_bar0 st Hnr Hth)).
    set (st1 := bar_sync_apply (bar_bind st 0 pp_all_roles pp_total_threads) pp_all_roles).
    assert (Hst1 : epoch_step st pp_bar0 = Some st1).
    { rewrite epoch_step_unfold_wf by exact Hwf_b; unfold pp_bar0; cbn [epoch_step_core].
      unfold bar_ok; rewrite Hbar0; reflexivity. }
    split; [eapply pp_step_outcome_of_step; exact Hst1|].
    intros st' Hst'; unfold pp_bar0 in Hst1; rewrite Hst1 in Hst'; inversion Hst'; subst st'; clear Hst'.
    pose proof (bar_sync_keeps_queues (bar_bind st 0 pp_all_roles pp_total_threads) pp_all_roles) as Hbk.
    assert (H1mb : es_mbars st1 = es_mbars st) by (destruct (Hbk 0) as (_&_&_&_&Hmb&_); unfold st1; rewrite Hmb; unfold bar_bind; rewrite Hbar0; reflexivity).
    assert (H1sl : es_slots st1 = es_slots st) by (destruct (Hbk 0) as (_&_&_&Hsl&_); unfold st1; rewrite Hsl; unfold bar_bind; rewrite Hbar0; reflexivity).
    assert (H1nr : es_n_roles st1 = 3) by (destruct (Hbk 0) as (_&_&_&_&_&_&_&_&Hnr'&_); unfold st1; rewrite Hnr'; unfold bar_bind; rewrite Hbar0; exact Hnr).
    assert (H1ns : es_n_slots st1 = ppr_n_slots rp) by (destruct (Hbk 0) as (_&_&_&_&_&_&_&_&_&Hns'&_); unfold st1; rewrite Hns'; unfold bar_bind; rewrite Hbar0; exact Hns).
    assert (H1th : es_role_threads st1 = pp_threads) by (destruct (Hbk 0) as (_&_&_&_&_&_&_&_&_&_&Hth'); unfold st1; rewrite Hth'; unfold bar_bind; rewrite Hbar0; exact Hth).
    assert (H1unf : es_unfenced st1 = []) by (destruct (Hbk 0) as (_&_&_&_&_&_&_&Huf'&_); unfold st1; rewrite Huf'; unfold bar_bind; rewrite Hbar0; exact Hunf).
    assert (H1bar : es_bars st1 0 = Some (pp_all_roles, pp_total_threads))
      by (destruct (Hbk 0) as (_&_&_&_&_&_&Hbr'&_); unfold st1; rewrite Hbr', bar_bind_bars; cbn; rewrite Hbar0; reflexivity).
    assert (H1q_eq : forall r,
      rs_wgmma_queue (es_roles st1 r) = rs_wgmma_queue (es_roles st r) /\
      rs_wgmma_pending_smem (es_roles st1 r) = rs_wgmma_pending_smem (es_roles st r) /\
      rs_wgmma_pending_regs (es_roles st1 r) = rs_wgmma_pending_regs (es_roles st r)).
    { intros r; destruct (Hbk r) as (Hq & Hs & Hpr' & _); unfold st1; rewrite Hq, Hs, Hpr'; unfold bar_bind; rewrite Hbar0; repeat split; reflexivity. }
    assert (Hvc_mono : forall r q, r < 3 -> rs_vc (es_roles st r) q <= rs_vc (es_roles st1 r) q).
    { intros r q Hr.
      assert (Hinr : In r pp_all_roles) by (unfold pp_all_roles; simpl; destruct r as [|[|[|?]]]; auto; lia).
      pose proof (bar_sync_vc_mono (bar_bind st 0 pp_all_roles pp_total_threads) pp_all_roles r q Hinr) as Hv.
      unfold st1; unfold bar_bind in Hv |- *; rewrite Hbar0 in Hv |- *; exact Hv. }
    unfold pp_main_inv.
    repeat (match goal with |- _ /\ _ => split end); try assumption.
    - intros r Hr. unfold pass_barrier, pp_all_roles; destruct r as [|[|[|r']]]; try lia.
      cbn [nat_in_list Nat.eqb]. apply Hge3; lia.
    - destruct (H1q_eq pp_prod) as [Hq _]; rewrite Hq; exact Hpq.
    - destruct (H1q_eq pp_prod) as (_ & Hs & _); rewrite Hs; exact Hps.
    - destruct (H1q_eq pp_prod) as (_ & _ & Hp); rewrite Hp; exact Hpr.
    - exists turn, (PPTailPost (pp_tail_post P pp_prod)), N, None.
      cbn [pp_prod_g_end]; repeat (match goal with |- _ /\ _ => split end); try assumption; try lia.
      + eapply pp_safe_ping_preserve; [rewrite H1mb; reflexivity | intros r Hr; apply Hvc_mono; exact Hr | exact Hping0].
      + eapply pp_safe_ping_preserve; [rewrite H1mb; reflexivity | intros r Hr; apply Hvc_mono; exact Hr | exact Hping1].
      + intros m0 H1 H2 H3; rewrite H1mb; apply Hmb_none; assumption.
      + split; [apply Htpost_ok; unfold pp_prod; lia|].
        unfold pass_barrier, pp_all_roles; change pp_prod with 2; cbn [nat_in_list Nat.eqb]; change 2 with pp_prod; rewrite Hpp; reflexivity.
      + intros s Hs. subst g_c_arr ret_s.
        eapply pp_safe_stage_preserve; [rewrite H1mb; reflexivity | rewrite H1mb; reflexivity | rewrite H1sl; intros; reflexivity
          | intros r Hr; apply Hvc_mono; exact Hr | intros q; apply Hvc_mono; unfold pp_prod; lia
          | unfold st1, bar_bind; rewrite Hbar0; unfold bar_sync_apply, pp_all_roles, pp_env_role; cbn [fold_left es_roles upd_role Nat.eqb]; apply Nat.le_refl
          | intros r x Hr _; destruct (H1q_eq r) as (Hq & Hs' & _); unfold wgq_of; rewrite Hq, Hs'; reflexivity | exact (Hstages s Hs)].
      + rewrite (proj2 (Nat.ltb_ge turn (2 * T)) HdoneT).
        repeat (match goal with |- _ /\ _ => split end); try reflexivity.
        exists (CITailPost (pp_tail_post P 0)), (CITailPost (pp_tail_post P 1)).
        split.
        * unfold pp_idle_pc_inv; repeat (match goal with |- _ /\ _ => split end); try (destruct (H1q_eq 0) as (Hq & Hs' & Hp'); congruence);
            [apply Htpost_ok; lia
            |unfold pass_barrier, pp_all_roles; cbn [nat_in_list Nat.eqb]; rewrite Hp0; reflexivity].
        * unfold pp_idle_pc_inv; repeat (match goal with |- _ /\ _ => split end); try (destruct (H1q_eq 1) as (Hq & Hs' & Hp'); congruence);
            [apply Htpost_ok; lia
            |unfold pass_barrier, pp_all_roles; cbn [nat_in_list Nat.eqb]; rewrite Hp1; reflexivity].
  Qed.

  Lemma pp_main_step_idle : forall st p r a rest,
    pp_main_inv st p ->
    r < 2 ->
    p r = a :: rest ->
    act_role a = Some r ->
    (* Specifically: r is an idle consumer (either turn = 2*T, or r = 1 - turn mod 2) *)
    (exists turn ppc g_c_arr ret_s,
      turn <= 2 * T /\ g_c_arr <= pp_prod_g_end ppc /\ pp_prod_g_end ppc <= g_c_arr + R /\
      pp_safe_ping_inv st (pp_mping0 R) ((turn + 1) / 2) /\
      pp_safe_ping_inv st (pp_mping1 R) (turn / 2) /\
      (forall m, (forall s, s < R -> m <> pp_mfull s /\ m <> pp_mempty R s) -> m <> pp_mping0 R -> m <> pp_mping1 R -> es_mbars st m = None) /\
      pp_prod_pc_inv st p g_c_arr ppc /\
      (forall s, s < R -> pp_safe_stage_inv st (pp_prod_g_end ppc) g_c_arr
         (match ppc with PPTma gp rem => if s =? gp mod R then Some rem else None | _ => None end) ret_s s) /\
      (if turn <? 2 * T then
         r = 1 - turn mod 2 /\
         exists apc ipc, g_c_arr = pp_act_g_arr (turn * C) apc /\ ret_s = pp_act_ret_s (turn * C) apc /\
           pp_act_pc_inv st p turn (pp_prod_g_end ppc) apc /\
           pp_idle_pc_inv st p r (if r =? 0 then (turn + 1) / 2 else turn / 2) ipc
       else
         g_c_arr = N /\ ret_s = None /\
         exists ipc0 ipc1, pp_idle_pc_inv st p 0 T ipc0 /\ pp_idle_pc_inv st p 1 T ipc1)) ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> pp_main_inv st' (set_prog p r rest)).
  Proof.
    intros st p r a rest
      (Hnr & Hns & Hth & Hunf & Hbar0 & Hge3 & Hpq & Hps & Hpr & _) Hr Hpr_eq Hact_r
      (turn & ppc & g_c_arr & ret_s & Hturn & Hgc_le & Hgp_le & Hping0 & Hping1 & Hmb_none & Hppc & Hstages & Hbranch).
    (* Helper to step one idle consumer given pp_idle_pc_inv *)
    assert (Hidle_step : forall t_next ipc,
      pp_idle_pc_inv st p r t_next ipc ->
      (forall pre, ipc = CIWait pre ->
        (r = 1 -> t_next = (turn + 1) / 2) /\ (r = 0 -> t_next = S (turn / 2))) ->
      epoch_step_outcome st a <> StepErr /\
      (forall st', epoch_step st a = Some st' ->
        es_n_roles st' = 3 /\ es_n_slots st' = ppr_n_slots rp /\
        es_role_threads st' = pp_threads /\ es_unfenced st' = [] /\
        es_bars st' 0 = Some (pp_all_roles, pp_total_threads) /\
        es_slots st' = es_slots st /\ es_mbars st' = es_mbars st /\
        (forall q, q <> r -> es_roles st' q = es_roles st q) /\
        (forall q, rs_vc (es_roles st' q) = rs_vc (es_roles st q) /\
                   rs_wgmma_queue (es_roles st' q) = rs_wgmma_queue (es_roles st q) /\
                   rs_wgmma_pending_smem (es_roles st' q) = rs_wgmma_pending_smem (es_roles st q) /\
                   rs_wgmma_pending_regs (es_roles st' q) = rs_wgmma_pending_regs (es_roles st q)) /\
        exists ipc', pp_idle_pc_inv st' (set_prog p r rest) r t_next ipc')).
    { intros t_next ipc (Hiq & His & Hipr & Hires) Hping_match.
      destruct ipc as [pre|pre| |post].
      - destruct Hires as (Htn & Hsc & Hr0pos & Hp).
        destruct pre as [|a0 pre'].
        + (* Head is ActMbarTryWait r (pp_ping_of (1-r)) par_wait false -> STRICTLY BLOCKED! *)
          cbv zeta in Hp; cbn [app] in Hp; rewrite Hp in Hpr_eq; inversion Hpr_eq; subst a rest; clear Hpr_eq.
          destruct (Hping_match [] eq_refl) as [Hm1 Hm0].
          assert (Hmb_blk : exists mb, es_mbars st (pp_ping_of (1 - r)) = Some mb /\
            mbar_visible_to (rs_vc (es_roles st r)) r mb = true /\
            (0 < mb_phase mb -> exists cvc, mb_completed_vcs mb (mb_phase mb - 1) = Some cvc) /\
            Nat.odd (mb_phase mb) = (if r =? 0 then Nat.odd (t_next - 1) else Nat.odd t_next)).
          { destruct r as [|[|r']]; try lia.
            - unfold pp_ping_of; cbn [Nat.sub Nat.eqb].
              destruct Hping1 as [mb1 (E1 & _ & Hir1 & Hfn1 & Hvc1 & Hph1 & _&_&_&_&_& Hcv1)].
              exists mb1; repeat (match goal with |- _ /\ _ => split end); try assumption.
              + unfold mbar_visible_to; rewrite Hir1, Hfn1; unfold vc_happens_after; apply Nat.leb_le; apply Hvc1; lia.
              + rewrite Hph1; apply Hcv1.
              + rewrite Hph1, (Hm0 eq_refl); replace (S (turn / 2) - 1) with (turn / 2) by lia; reflexivity.
            - unfold pp_ping_of; cbn [Nat.sub Nat.eqb].
              destruct Hping0 as [mb0 (E0 & _ & Hir0 & Hfn0 & Hvc0 & Hph0 & _&_&_&_&_& Hcv0)].
              exists mb0; repeat (match goal with |- _ /\ _ => split end); try assumption.
              + unfold mbar_visible_to; rewrite Hir0, Hfn0; unfold vc_happens_after; apply Nat.leb_le; apply Hvc0; lia.
              + rewrite Hph0; apply Hcv0.
              + rewrite Hph0, (Hm1 eq_refl); reflexivity. }
          destruct Hmb_blk as [mb (Emb & Hvis & Hcvc & Hpar)].
          assert (Hwf_a : act_wf st (ActMbarTryWait r (pp_ping_of (1 - r)) (if r =? 0 then Nat.odd (t_next - 1) else Nat.odd t_next) false) = true)
            by (apply (pp_act_wf_mbar_op st _ Hnr Hth); simpl; lia).
          split.
          * eapply pp_trywait_outcome_ok; eassumption.
          * intros st' Hst'. rewrite epoch_step_unfold_wf in Hst' by exact Hwf_a; unfold epoch_step_core in Hst'.
            change (match r with 0 => 1 | S _ => 0 end) with (1 - r) in Hst'.
            rewrite Emb, Hvis, Hpar, Bool.eqb_reflx in Hst'; discriminate.
        + (* Scalar action in CIWait *)
          cbv zeta in Hp; cbn [app] in Hp; rewrite Hp in Hpr_eq; inversion Hpr_eq; subst a rest; clear Hpr_eq.
          cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha0 Hrest].
          destruct (pp_sc_step_single st r a0 Hnr Hth ltac:(lia) Ha0) as [st1 (Hst1 & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & _)].
          { intros rg _; unfold reg_in_flight; rewrite Hiq, Hipr; reflexivity. }
          split; [eapply pp_step_outcome_of_step; exact Hst1|].
          intros st' Hst'; rewrite Hst1 in Hst'; inversion Hst'; subst st'; clear Hst'.
          repeat (match goal with |- _ /\ _ => split end); try assumption; try congruence.
          exists (CIWait pre').
          destruct (S11 r) as (_ & Q1 & S1' & P1).
          unfold pp_idle_pc_inv; repeat (match goal with |- _ /\ _ => split end); try congruence; try assumption.
          unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
      - (* CITailPre (a0 :: pre') *)
        destruct Hires as (HtT & Hne & Hsc & Hp).
        destruct pre as [|a0 pre']; [contradiction|].
        cbn [app] in Hp; rewrite Hp in Hpr_eq; inversion Hpr_eq; subst a rest; clear Hpr_eq.
        cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha0 Hrest].
        destruct (pp_sc_step_single st r a0 Hnr Hth ltac:(lia) Ha0) as [st1 (Hst1 & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & _)].
        { intros rg _; unfold reg_in_flight; rewrite Hiq, Hipr; reflexivity. }
        split; [eapply pp_step_outcome_of_step; exact Hst1|].
        intros st' Hst'; rewrite Hst1 in Hst'; inversion Hst'; subst st'; clear Hst'.
        repeat (match goal with |- _ /\ _ => split end); try assumption; try congruence.
        subst t_next. destruct (S11 r) as (_ & Q1 & S1' & P1).
        apply (pp_idle_after_tail_pre st1 (set_prog p r (pre' ++ (if ppr_trailing_bar rp then [pp_bar0] else []) ++ pp_tail_post P r)) r pre');
          try congruence; try exact Hr; try exact Hrest.
        unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
      - (* CITailBar: head is pp_bar0, impossible since act_role pp_bar0 = None *)
        destruct Hires as (_&_&Hp); rewrite Hp in Hpr_eq; inversion Hpr_eq; subst a; discriminate Hact_r.
      - (* CITailPost *)
        destruct Hires as (HtT & Hsc & Hp).
        destruct post as [|a0 post']; [rewrite Hp in Hpr_eq; discriminate|].
        rewrite Hp in Hpr_eq; inversion Hpr_eq; subst a rest; clear Hpr_eq.
        cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha0 Hrest].
        destruct (pp_sc_step_single st r a0 Hnr Hth ltac:(lia) Ha0) as [st1 (Hst1 & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & _)].
        { intros rg _; unfold reg_in_flight; rewrite Hiq, Hipr; reflexivity. }
        split; [eapply pp_step_outcome_of_step; exact Hst1|].
        intros st' Hst'; rewrite Hst1 in Hst'; inversion Hst'; subst st'; clear Hst'.
        repeat (match goal with |- _ /\ _ => split end); try assumption; try congruence.
        exists (CITailPost post'). destruct (S11 r) as (_ & Q1 & S1' & P1).
        unfold pp_idle_pc_inv; repeat (match goal with |- _ /\ _ => split end); try congruence; try assumption.
        unfold set_prog; rewrite Nat.eqb_refl; reflexivity. }
    destruct (Nat.ltb_spec turn (2 * T)) as [HltT|HdoneT].
    - destruct Hbranch as (Hr_ci & apc & ipc & Hgca & Hrets & Hapc & Hipc).
      destruct (Hidle_step _ ipc Hipc) as [Hok Hnxt].
      + intros pre _. split; intro Hr_eq.
        * assert (Htm : turn mod 2 = 0) by (pose proof (Nat.mod_upper_bound turn 2 ltac:(lia)); lia).
          pose proof (Nat.div_mod turn 2 ltac:(lia)) as Hdm.
          assert (Hdiv : (turn + 1) / 2 = turn / 2).
          { symmetry. eapply Nat.div_unique with (r := 1); lia. }
          rewrite Hr_eq; cbn [Nat.eqb]; symmetry; exact Hdiv.
        * assert (Htm : turn mod 2 = 1) by (pose proof (Nat.mod_upper_bound turn 2 ltac:(lia)); lia).
          pose proof (Nat.div_mod turn 2 ltac:(lia)) as Hdm.
          assert (Hdiv : (turn + 1) / 2 = S (turn / 2)).
          { symmetry. eapply Nat.div_unique with (r := 0); lia. }
          rewrite Hr_eq; cbn [Nat.eqb]; exact Hdiv.
      + split; [exact Hok|].
        intros st' Hst'.
        destruct (Hnxt st' Hst') as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & [ipc' Hipc']).
        unfold pp_main_inv.
        repeat (match goal with |- _ /\ _ => split end); try assumption.
        * intros q Hq; unfold set_prog; destruct (Nat.eqb_spec q r); [lia | apply Hge3; exact Hq].
        * rewrite S8 by (unfold pp_prod; lia); exact Hpq.
        * rewrite S8 by (unfold pp_prod; lia); exact Hps.
        * rewrite S8 by (unfold pp_prod; lia); exact Hpr.
        * exists turn, ppc, g_c_arr, ret_s.
          repeat (match goal with |- _ /\ _ => split end); try assumption.
          -- eapply pp_safe_ping_preserve; [rewrite S7; reflexivity | intros q Hq; destruct (S9 q) as [Hv _]; rewrite Hv; lia | exact Hping0].
          -- eapply pp_safe_ping_preserve; [rewrite S7; reflexivity | intros q Hq; destruct (S9 q) as [Hv _]; rewrite Hv; lia | exact Hping1].
          -- intros m0 H1 H2 H3; rewrite S7; apply Hmb_none; assumption.
          -- eapply pp_prod_pc_preserve_other; [rewrite S8 by (unfold pp_prod; lia); reflexivity | unfold set_prog, pp_prod; rewrite (proj2 (Nat.eqb_neq 2 r) ltac:(lia)); reflexivity | | exact Hppc].
             intros gp mid Hpp_eq; subst ppc; destruct Hppc as (_&_&Hrev_gc&_); split; [exact Hrev_gc | intros x _; rewrite S6; reflexivity].
          -- intros s Hs; eapply pp_safe_stage_preserve; [rewrite S7; reflexivity | rewrite S7; reflexivity | rewrite S6; intros; reflexivity
               | intros q _; destruct (S9 q) as [Hv _]; rewrite Hv; lia | intros q; destruct (S9 pp_prod) as [Hv _]; rewrite Hv; lia
               | destruct (S9 pp_env_role) as [Hv _]; rewrite Hv; lia
               | intros q x _ _; destruct (S9 q) as (_ & Hq & Hs' & _); unfold wgq_of; rewrite Hq, Hs'; reflexivity | exact (Hstages s Hs)].
          -- rewrite (proj2 (Nat.ltb_lt turn (2 * T)) HltT).
             exists apc, ipc'. repeat (match goal with |- _ /\ _ => split end); [exact Hgca | exact Hrets | | rewrite <- Hr_ci; exact Hipc'].
             eapply pp_act_pc_preserve_other;
               [apply S8; pose proof (Nat.mod_upper_bound turn 2 ltac:(lia)); lia
               |unfold set_prog; rewrite (proj2 (Nat.eqb_neq (turn mod 2) r) ltac:(pose proof (Nat.mod_upper_bound turn 2 ltac:(lia)); lia)); reflexivity
               |intros s q _ _ Hrev _; repeat split; [exact Hrev | rewrite S7; reflexivity | intros x _; rewrite S6; reflexivity]
               |exact Hapc].
    - destruct Hbranch as (Hgca & Hrets & ipc0 & ipc1 & Hipc0 & Hipc1).
      assert (Hr_case : (r = 0 /\ pp_idle_pc_inv st p r T ipc0) \/ (r = 1 /\ pp_idle_pc_inv st p r T ipc1))
        by (destruct r as [|[|r']]; [left; split; auto | right; split; auto | lia]).
      destruct Hr_case as [[Hr0 Hipc]|[Hr1 Hipc]].
      + destruct (Hidle_step T ipc0 Hipc) as [Hok Hnxt].
        { intros pre Heq; subst ipc0; destruct Hipc as (_&_&_&Htlt&_); lia. }
        split; [exact Hok|].
        intros st' Hst'.
        destruct (Hnxt st' Hst') as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & [ipc0' Hipc0']).
        unfold pp_main_inv; repeat (match goal with |- _ /\ _ => split end); try assumption.
        * intros q Hq; unfold set_prog; destruct (Nat.eqb_spec q r); [lia | apply Hge3; exact Hq].
        * rewrite S8 by (unfold pp_prod; lia); exact Hpq.
        * rewrite S8 by (unfold pp_prod; lia); exact Hps.
        * rewrite S8 by (unfold pp_prod; lia); exact Hpr.
        * exists turn, ppc, g_c_arr, ret_s; repeat (match goal with |- _ /\ _ => split end); try assumption.
          -- eapply pp_safe_ping_preserve; [rewrite S7; reflexivity | intros q _; destruct (S9 q) as [Hv _]; rewrite Hv; lia | exact Hping0].
          -- eapply pp_safe_ping_preserve; [rewrite S7; reflexivity | intros q _; destruct (S9 q) as [Hv _]; rewrite Hv; lia | exact Hping1].
          -- intros m0 H1 H2 H3; rewrite S7; apply Hmb_none; assumption.
          -- eapply pp_prod_pc_preserve_other; [rewrite S8 by (unfold pp_prod; lia); reflexivity | unfold set_prog, pp_prod; rewrite (proj2 (Nat.eqb_neq 2 r) ltac:(lia)); reflexivity | | exact Hppc].
             intros gp mid Hpp_eq; subst ppc; destruct Hppc as (_&_&Hrev_gc&_); split; [exact Hrev_gc | intros x _; rewrite S6; reflexivity].
          -- intros s Hs; eapply pp_safe_stage_preserve; [rewrite S7; reflexivity | rewrite S7; reflexivity | rewrite S6; intros; reflexivity
               | intros q _; destruct (S9 q) as [Hv _]; rewrite Hv; lia | intros q; destruct (S9 pp_prod) as [Hv _]; rewrite Hv; lia
               | destruct (S9 pp_env_role) as [Hv _]; rewrite Hv; lia
               | intros q x _ _; destruct (S9 q) as (_ & Hq & Hs' & _); unfold wgq_of; rewrite Hq, Hs'; reflexivity | exact (Hstages s Hs)].
          -- rewrite (proj2 (Nat.ltb_ge turn (2 * T)) HdoneT).
             repeat (match goal with |- _ /\ _ => split end); [exact Hgca | exact Hrets|].
             exists ipc0', ipc1; split; [rewrite <- Hr0; exact Hipc0'|].
             eapply pp_idle_pc_preserve_other; [apply S8; lia | unfold set_prog; rewrite (proj2 (Nat.eqb_neq 1 r) ltac:(lia)); reflexivity | exact Hipc1].
      + destruct (Hidle_step T ipc1 Hipc) as [Hok Hnxt].
        { intros pre Heq; subst ipc1; destruct Hipc as (_&_&_&Htlt&_); lia. }
        split; [exact Hok|].
        intros st' Hst'.
        destruct (Hnxt st' Hst') as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & [ipc1' Hipc1']).
        unfold pp_main_inv; repeat (match goal with |- _ /\ _ => split end); try assumption.
        * intros q Hq; unfold set_prog; destruct (Nat.eqb_spec q r); [lia | apply Hge3; exact Hq].
        * rewrite S8 by (unfold pp_prod; lia); exact Hpq.
        * rewrite S8 by (unfold pp_prod; lia); exact Hps.
        * rewrite S8 by (unfold pp_prod; lia); exact Hpr.
        * exists turn, ppc, g_c_arr, ret_s; repeat (match goal with |- _ /\ _ => split end); try assumption.
          -- eapply pp_safe_ping_preserve; [rewrite S7; reflexivity | intros q _; destruct (S9 q) as [Hv _]; rewrite Hv; lia | exact Hping0].
          -- eapply pp_safe_ping_preserve; [rewrite S7; reflexivity | intros q _; destruct (S9 q) as [Hv _]; rewrite Hv; lia | exact Hping1].
          -- intros m0 H1 H2 H3; rewrite S7; apply Hmb_none; assumption.
          -- eapply pp_prod_pc_preserve_other; [rewrite S8 by (unfold pp_prod; lia); reflexivity | unfold set_prog, pp_prod; rewrite (proj2 (Nat.eqb_neq 2 r) ltac:(lia)); reflexivity | | exact Hppc].
             intros gp mid Hpp_eq; subst ppc; destruct Hppc as (_&_&Hrev_gc&_); split; [exact Hrev_gc | intros x _; rewrite S6; reflexivity].
          -- intros s Hs; eapply pp_safe_stage_preserve; [rewrite S7; reflexivity | rewrite S7; reflexivity | rewrite S6; intros; reflexivity
               | intros q _; destruct (S9 q) as [Hv _]; rewrite Hv; lia | intros q; destruct (S9 pp_prod) as [Hv _]; rewrite Hv; lia
               | destruct (S9 pp_env_role) as [Hv _]; rewrite Hv; lia
               | intros q x _ _; destruct (S9 q) as (_ & Hq & Hs' & _); unfold wgq_of; rewrite Hq, Hs'; reflexivity | exact (Hstages s Hs)].
          -- rewrite (proj2 (Nat.ltb_ge turn (2 * T)) HdoneT).
             repeat (match goal with |- _ /\ _ => split end); [exact Hgca | exact Hrets|].
             exists ipc0, ipc1'; split; [|rewrite <- Hr1; exact Hipc1'].
             eapply pp_idle_pc_preserve_other; [apply S8; lia | unfold set_prog; rewrite (proj2 (Nat.eqb_neq 0 r) ltac:(lia)); reflexivity | exact Hipc0].
  Qed.

  Lemma pp_main_step_prod : forall st p a rest,
    pp_main_inv st p ->
    p pp_prod = a :: rest ->
    act_role a = Some pp_prod ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> pp_main_inv st' (set_prog p pp_prod rest)).
  Proof.
    intros st p a rest
      (Hnr & Hns & Hth & Hunf & Hbar0 & Hge3 & Hpq & Hps & Hpr &
       turn & ppc & g_c_arr & ret_s &
       Hturn & Hgc_le & Hgp_le & Hping0 & Hping1 & Hmb_none & Hppc & Hstages & Hcons) Hpp_eq Hact_r.
    assert (Hprod_sc : forall ppc',
      is_sc_r pp_prod a = true ->
      pp_prod_g_end ppc' = pp_prod_g_end ppc ->
      (match ppc with PPTma _ _ => False | _ => True end) ->
      (match ppc' with PPTma _ _ => False | _ => True end) ->
      (forall st1,
        es_n_roles st1 = 3 -> es_n_slots st1 = ppr_n_slots rp -> es_role_threads st1 = pp_threads ->
        es_slots st1 = es_slots st -> es_mbars st1 = es_mbars st ->
        (forall q, q <> pp_prod -> es_roles st1 q = es_roles st q) ->
        (forall q, rs_vc (es_roles st1 q) = rs_vc (es_roles st q) /\
                   rs_wgmma_queue (es_roles st1 q) = rs_wgmma_queue (es_roles st q) /\
                   rs_wgmma_pending_smem (es_roles st1 q) = rs_wgmma_pending_smem (es_roles st q) /\
                   rs_wgmma_pending_regs (es_roles st1 q) = rs_wgmma_pending_regs (es_roles st q)) ->
        pp_prod_pc_inv st1 (set_prog p pp_prod rest) g_c_arr ppc') ->
      epoch_step_outcome st a <> StepErr /\
      (forall st', epoch_step st a = Some st' -> pp_main_inv st' (set_prog p pp_prod rest))).
    { intros ppc' Hsc Hgpe Hnt1 Hnt2 Hmk_ppc.
      destruct (pp_sc_step_single st pp_prod a Hnr Hth ltac:(unfold pp_prod; lia) Hsc) as
        [st1 (Hst1 & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & _)].
      { intros rg _; unfold reg_in_flight; rewrite Hpq, Hpr; reflexivity. }
      split; [eapply pp_step_outcome_of_step; exact Hst1|].
      intros st' Hst'; rewrite Hst1 in Hst'; inversion Hst'; subst st'; clear Hst'.
      unfold pp_main_inv.
      repeat (match goal with |- _ /\ _ => split end); try congruence; try assumption.
      - intros q Hq; unfold set_prog; destruct (Nat.eqb_spec q pp_prod); [unfold pp_prod in *; lia | apply Hge3; exact Hq].
      - destruct (S11 pp_prod) as (_ & Hq & _); congruence.
      - destruct (S11 pp_prod) as (_ & _ & Hs & _); congruence.
      - destruct (S11 pp_prod) as (_ & _ & _ & Hp); congruence.
      - exists turn, ppc', g_c_arr, ret_s.
        rewrite Hgpe.
        repeat (match goal with |- _ /\ _ => split end); try assumption.
        + eapply pp_safe_ping_preserve; [rewrite S5; reflexivity | intros q _; destruct (S11 q) as [Hv _]; rewrite Hv; lia | exact Hping0].
        + eapply pp_safe_ping_preserve; [rewrite S5; reflexivity | intros q _; destruct (S11 q) as [Hv _]; rewrite Hv; lia | exact Hping1].
        + intros m0 H1 H2 H3; rewrite S5; apply Hmb_none; assumption.
        + apply Hmk_ppc; try congruence; assumption.
        + intros s Hs.
          assert (Heq_m : (match ppc' with PPTma gp rem => if s =? gp mod R then Some rem else None | _ => None end) =
                          (match ppc with PPTma gp rem => if s =? gp mod R then Some rem else None | _ => None end))
            by (destruct ppc', ppc; try reflexivity; contradiction).
          rewrite Heq_m.
          eapply pp_safe_stage_preserve; [rewrite S5; reflexivity | rewrite S5; reflexivity | rewrite S4; intros; reflexivity
            | intros q _; destruct (S11 q) as [Hv _]; rewrite Hv; lia
            | intros q; destruct (S11 pp_prod) as [Hv _]; rewrite Hv; lia
            | destruct (S11 pp_env_role) as [Hv _]; rewrite Hv; lia
            | intros q x _ _; destruct (S11 q) as (_ & Hq & Hs' & _); unfold wgq_of; rewrite Hq, Hs'; reflexivity
            | exact (Hstages s Hs)].
        + destruct (turn <? 2 * T).
          * destruct Hcons as (apc & ipc & Hgca & Hrets & Hapc & Hipc).
            exists apc, ipc; repeat (match goal with |- _ /\ _ => split end); [exact Hgca | exact Hrets | |].
            -- eapply pp_act_pc_preserve_other;
                 [apply S10; pose proof (Nat.mod_upper_bound turn 2 ltac:(lia)); unfold pp_prod; lia
                 |unfold set_prog, pp_prod; rewrite (proj2 (Nat.eqb_neq (turn mod 2) 2) ltac:(pose proof (Nat.mod_upper_bound turn 2 ltac:(lia)); lia)); reflexivity
                 |intros s q _ _ Hrev _; repeat split; [exact Hrev | rewrite S5; reflexivity | intros x _; rewrite S4; reflexivity]
                 |exact Hapc].
            -- eapply pp_idle_pc_preserve_other;
                 [apply S10; unfold pp_prod; destruct (turn mod 2); lia
                 |unfold set_prog, pp_prod; rewrite (proj2 (Nat.eqb_neq (1 - turn mod 2) 2) ltac:(destruct (turn mod 2); lia)); reflexivity
                 |exact Hipc].
          * destruct Hcons as (Hgca & Hrets & ipc0 & ipc1 & Hipc0 & Hipc1).
            repeat (match goal with |- _ /\ _ => split end); [exact Hgca | exact Hrets|].
            exists ipc0, ipc1; split;
              [eapply pp_idle_pc_preserve_other; [apply S10; unfold pp_prod; lia | unfold set_prog, pp_prod; reflexivity | exact Hipc0]
              |eapply pp_idle_pc_preserve_other; [apply S10; unfold pp_prod; lia | unfold set_prog, pp_prod; reflexivity | exact Hipc1]]. }
    destruct ppc as [gp pre|gp mid|gp rem|gp post|pre| |post];
      unfold pp_prod_pc_inv in Hppc.
    - (* PPPre gp pre *)
      destruct Hppc as (Hgp & Hsc & Hpp).
      destruct pre as [|a0 pre'].
      + cbn [app] in Hpp; rewrite Hpp in Hpp_eq; inversion Hpp_eq; subst a rest; clear Hpp_eq.
        set (s := gp mod R) in *. set (q := gp / R) in *.
        assert (Hs : s < R) by (unfold s; apply Nat.mod_upper_bound; lia).
        pose proof (Hstages s Hs) as Hs_inv.
        unfold pp_safe_stage_inv in Hs_inv; cbn [pp_prod_g_end] in Hs_inv.
        assert (Hqp : rev_of R gp s = q) by (unfold s, q; apply rev_of_at; lia).
        rewrite Hqp in Hs_inv.
        set (qc := rev_of R g_c_arr s) in *.
        destruct Hs_inv as (Hle1 & Hle2 & mbf & mbe & Embf & Embe & Hiaf & Hiae & Hirf & Hire & Hfnf & Hfne &
                            Hivc & Hpe & Hae & Htxe & Hise & Hce & Hpse & Hcvce & Hcase).
        assert (Hwf_a : act_wf st (ActMbarTryWait pp_prod (pp_mempty R s) (negb (Nat.odd q)) true) = true)
          by (apply (pp_act_wf_mbar_op st _ Hnr Hth); unfold pp_prod; simpl; lia).
        assert (Hvis : mbar_visible_to (rs_vc (es_roles st pp_prod)) pp_prod mbe = true).
        { unfold mbar_visible_to; rewrite Hire, Nat.eqb_refl; reflexivity. }
        split.
        * eapply pp_trywait_outcome_ok; [exact Hwf_a | exact Embe | exact Hvis|].
          rewrite Hpe; intros Hqc; destruct (Hcvce Hqc) as [cvc_e [He _]]; exists cvc_e; exact He.
        * intros st' Hst'.
          destruct (Nat.eqb_spec qc q) as [Hqc_q|Hqc_lt].
          -- assert (Hpar_neq : Bool.eqb (Nat.odd (mb_phase mbe)) (negb (Nat.odd q)) = false).
             { rewrite Hpe, Hqc_q. destruct (Nat.odd q); reflexivity. }
             assert (Hst'_eq :
               es_n_roles st' = 3 /\ es_n_slots st' = ppr_n_slots rp /\
               es_role_threads st' = pp_threads /\ es_unfenced st' = [] /\
               es_bars st' 0 = Some (pp_all_roles, pp_total_threads) /\
               es_slots st' = es_slots st /\ es_mbars st' = es_mbars st /\
               (forall r0, r0 <> pp_prod -> es_roles st' r0 = es_roles st r0) /\
               rs_wgmma_queue (es_roles st' pp_prod) = [] /\
               rs_wgmma_pending_smem (es_roles st' pp_prod) = [] /\
               rs_wgmma_pending_regs (es_roles st' pp_prod) = [] /\
               (forall r0, rs_vc (es_roles st pp_prod) r0 <= rs_vc (es_roles st' pp_prod) r0) /\
               (forall x, In x (ppr_stage_slots rp s) -> slot_writable_by (rs_vc (es_roles st' pp_prod)) (es_slots st x) = true)).
             { rewrite epoch_step_unfold_wf in Hst' by exact Hwf_a; unfold epoch_step_core in Hst';
                 rewrite Embe, Hvis, Hpar_neq in Hst'.
               destruct (Nat.eqb_spec q 0) as [Hq0|Hqpos].
               - rewrite Hpe, Hqc_q, Hq0 in Hst'; inversion Hst'; subst st'; clear Hst'.
                 repeat (match goal with |- _ /\ _ => split end); try assumption; try reflexivity; try lia.
                 intros x Hx. rewrite Hqc_q, Nat.eqb_refl in Hcase.
                 destruct Hcase as (_&_&_&_&_&_&_&_&_&Hxs).
                 destruct (Hxs x Hx) as (Ho & _ & _ & Hz).
                 destruct (Hz Hq0) as [Hwr Hrd].
                 unfold slot_writable_by, slot_owner_is_none, slot_writer_happens_before, slot_readers_happen_before.
                 rewrite Ho, Hwr, Hrd; reflexivity.
               - destruct (mb_phase mbe) as [|ph'] eqn:Eph; [lia|].
                 assert (Hph' : ph' = qc - 1) by lia.
                 destruct (Hcvce ltac:(lia)) as [cvc_e [Hce_eq Hwr_e]].
                 rewrite <- Hph' in Hce_eq. rewrite Hce_eq in Hst'; inversion Hst'; subst st'; clear Hst'.
                 repeat (match goal with |- _ /\ _ => split end);
                   try (cbn [es_n_roles es_n_slots es_role_threads es_unfenced es_bars es_slots es_mbars upd_role]; assumption || reflexivity).
                 + intros r0 Hr0; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq r0 pp_prod) Hr0); reflexivity.
                 + intros r0; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; unfold vc_join; lia.
                 + intros x Hx; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc].
                   eapply pp_slot_writable_by_mono; [|apply (Hwr_e ltac:(lia) x Hx)].
                   intros r0; unfold vc_join; lia. }
             destruct Hst'_eq as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & Hvc_le & Hwr').
             unfold pp_main_inv; repeat (match goal with |- _ /\ _ => split end); try assumption.
             ++ intros r0 Hr0; unfold set_prog; destruct (Nat.eqb_spec r0 pp_prod); [unfold pp_prod in *; lia | apply Hge3; exact Hr0].
             ++ exists turn, (PPMid gp (ppp_mid (pp_prod_ch P gp))), g_c_arr, ret_s.
                cbn [pp_prod_g_end] in *.
                repeat (match goal with |- _ /\ _ => split end); try assumption.
                ** eapply pp_safe_ping_preserve; [rewrite E7; reflexivity| |exact Hping0].
                   intros r0 _; destruct (Nat.eqb_spec r0 pp_prod) as [->|Hne]; [apply Hvc_le | rewrite E8 by exact Hne; lia].
                ** eapply pp_safe_ping_preserve; [rewrite E7; reflexivity| |exact Hping1].
                   intros r0 _; destruct (Nat.eqb_spec r0 pp_prod) as [->|Hne]; [apply Hvc_le | rewrite E8 by exact Hne; lia].
                ** intros m0 H1 H2 H3; rewrite E7; apply Hmb_none; assumption.
                ** unfold pp_prod_pc_inv; repeat (match goal with |- _ /\ _ => split end); try exact Hgp.
                   --- destruct (Hpch_ok gp Hgp) as (_ & Hmid & _); exact Hmid.
                   --- exact Hqc_q.
                   --- intros x Hx; rewrite E6; apply Hwr'; exact Hx.
                   --- unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
                ** intros s' Hs'.
                   eapply pp_safe_stage_preserve; [rewrite E7; reflexivity | rewrite E7; reflexivity | rewrite E6; intros; reflexivity | | | | | exact (Hstages s' Hs')].
                   --- intros r0 _; destruct (Nat.eqb_spec r0 pp_prod) as [->|Hne]; [apply Hvc_le | rewrite E8 by exact Hne; lia].
                   --- intros q0; apply Hvc_le.
                   --- rewrite E8 by (unfold pp_env_role, pp_prod; lia); lia.
                   --- intros r0 x Hr0 _; rewrite E8 by (unfold pp_prod; lia); reflexivity.
                ** destruct (turn <? 2 * T).
                   --- destruct Hcons as (apc & ipc & Hgca & Hrets & Hapc & Hipc).
                       exists apc, ipc; repeat (match goal with |- _ /\ _ => split end); [exact Hgca | exact Hrets | |].
                       +++ eapply pp_act_pc_preserve_other;
                             [apply E8; pose proof (Nat.mod_upper_bound turn 2 ltac:(lia)); unfold pp_prod; lia
                             |unfold set_prog, pp_prod; rewrite (proj2 (Nat.eqb_neq (turn mod 2) 2) ltac:(pose proof (Nat.mod_upper_bound turn 2 ltac:(lia)); lia)); reflexivity
                             |intros s' q' _ _ Hrev _; repeat split; [exact Hrev | rewrite E7; reflexivity | rewrite E6; intros; reflexivity]
                             |exact Hapc].
                       +++ eapply pp_idle_pc_preserve_other;
                             [apply E8; unfold pp_prod; destruct (turn mod 2); lia
                             |unfold set_prog, pp_prod; rewrite (proj2 (Nat.eqb_neq (1 - turn mod 2) 2) ltac:(destruct (turn mod 2); lia)); reflexivity
                             |exact Hipc].
                   --- destruct Hcons as (Hgca & Hrets & ipc0 & ipc1 & Hipc0 & Hipc1).
                       repeat (match goal with |- _ /\ _ => split end); [exact Hgca | exact Hrets|].
                       exists ipc0, ipc1; split;
                         [eapply pp_idle_pc_preserve_other; [apply E8; unfold pp_prod; lia | unfold set_prog, pp_prod; reflexivity | exact Hipc0]
                         |eapply pp_idle_pc_preserve_other; [apply E8; unfold pp_prod; lia | unfold set_prog, pp_prod; reflexivity | exact Hipc1]].
          -- assert (Hsqc : q = S qc) by lia.
             assert (Hpar_eq : Bool.eqb (Nat.odd (mb_phase mbe)) (negb (Nat.odd q)) = true).
             { rewrite Hpe, Hsqc, Nat.odd_succ. rewrite <- Nat.negb_odd. destruct (Nat.odd qc); reflexivity. }
             rewrite epoch_step_unfold_wf in Hst' by exact Hwf_a; unfold epoch_step_core in Hst';
               rewrite Embe, Hvis, Hpar_eq in Hst'; discriminate.
      + cbn [app] in Hpp; rewrite Hpp in Hpp_eq; inversion Hpp_eq; subst a rest; clear Hpp_eq.
        cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha0 Hrest].
        apply (Hprod_sc (PPPre gp pre') Ha0 eq_refl I I).
        intros st1 _ _ _ _ _ _ _. unfold pp_prod_pc_inv; repeat (match goal with |- _ /\ _ => split end); [exact Hgp | exact Hrest | unfold set_prog; rewrite Nat.eqb_refl; reflexivity].
    - (* PPMid gp mid *)
      destruct Hppc as (Hgp & Hsc & Hrev_gc & Hwr_s & Hpp).
      destruct mid as [|a0 mid'].
      + cbn [app] in Hpp; rewrite Hpp in Hpp_eq; inversion Hpp_eq; subst a rest; clear Hpp_eq.
        set (s := gp mod R) in *. set (q := gp / R) in *. set (L := length (ppr_stage_slots rp s)) in *.
        assert (Hs : s < R) by (unfold s; apply Nat.mod_upper_bound; lia).
        assert (HL_pos : 1 <= L) by (unfold L; destruct (ppr_stage_slots rp s) eqn:El; [exfalso; exact (Hne_s s Hs El) | cbn; lia]).
        pose proof (Hstages s Hs) as Hs_inv.
        unfold pp_safe_stage_inv in Hs_inv; cbn [pp_prod_g_end] in Hs_inv.
        assert (Hqp : rev_of R gp s = q) by (unfold s, q; apply rev_of_at; lia).
        rewrite Hqp, Hrev_gc, Nat.eqb_refl in Hs_inv.
        destruct Hs_inv as (_ & _ & mbf & mbe & Embf & Embe & Hiaf & Hiae & Hirf & Hire & Hfnf & Hfne &
                            Hivc & Hpe & Hae & Htxe & Hise & Hce & Hpse & Hcvce &
                            (_ & Hret_neq & Hphf & Harf & Htxf & Hisf & Hcf & Hpsf & Hcvcf & Hxs)).
        assert (Hwf_a : act_wf st (ActMbarExpectTx pp_prod (pp_mfull s) L true) = true)
          by (apply (pp_act_wf_mbar_op st _ Hnr Hth); unfold pp_prod; simpl; lia).
        assert (Hvis : mbar_visible_to (rs_vc (es_roles st pp_prod)) pp_prod mbf = true).
        { unfold mbar_visible_to; rewrite Hirf, Nat.eqb_refl; reflexivity. }
        assert (Hcond : negb (Nat.eqb 1 0) && mbar_visible_to (rs_vc (es_roles st pp_prod)) pp_prod mbf &&
                        (mb_arrived mbf + 1 <=? mb_init_arrivals mbf) = true).
        { rewrite Hvis, Harf, Hiaf; reflexivity. }
        assert (Hstep : exists st1, epoch_step st (ActMbarExpectTx pp_prod (pp_mfull s) L true) = Some st1).
        { eexists; rewrite epoch_step_unfold_wf by exact Hwf_a; unfold epoch_step_core; rewrite Embf, Hcond; reflexivity. }
        destruct Hstep as [st1 Hst1].
        split; [eapply pp_step_outcome_of_step; exact Hst1|].
        intros st' Hst'; rewrite Hst1 in Hst'; inversion Hst'; subst st'; clear Hst'.
        rewrite epoch_step_unfold_wf in Hst1 by exact Hwf_a; unfold epoch_step_core in Hst1; rewrite Embf, Hcond in Hst1; inversion Hst1; subst st1; clear Hst1.
        set (mb1 := mk_mbar_record (mb_init_arrivals mbf) (mb_init_role mbf) (mb_init_vc mbf) (mb_fenced_init mbf)
                      (mb_phase mbf) (mb_arrived mbf + 1) (mb_pending_tx mbf + L) (mb_issued_tmas mbf)
                      (mb_completed_tmas mbf) (vc_join (mb_phase_vc mbf) (rs_vc (es_roles st pp_prod)))
                      (mb_phase_slots mbf) (mb_completed_vcs mbf)).
        assert (Hmc_false : (mb_arrived mb1 =? mb_init_arrivals mb1) && (mb_pending_tx mb1 =? 0) &&
                            (mb_completed_tmas mb1 =? mb_issued_tmas mb1) = false).
        { unfold mb1; cbn [mb_pending_tx]; rewrite Htxf; cbn [Nat.add].
          assert (Hnz : (L =? 0) = false) by (apply Nat.eqb_neq; lia).
          rewrite Hnz, andb_false_r; reflexivity. }
        unfold mbar_maybe_complete; rewrite Hmc_false.
        assert (Hsgp_le : S gp <= g_c_arr + R) by (apply pp_rev_of_eq_lt_add_R; exact Hrev_gc).
        unfold pp_main_inv; repeat (match goal with |- _ /\ _ => split end);
          try (cbn [es_n_roles es_n_slots es_role_threads es_unfenced es_bars es_roles upd_mbar]; assumption).
        * intros q0 Hq0; unfold set_prog; destruct (Nat.eqb_spec q0 pp_prod); [unfold pp_prod in *; lia | apply Hge3; exact Hq0].
        * exists turn, (PPTma gp (ppr_stage_slots rp s)), g_c_arr, ret_s.
          cbn [pp_prod_g_end] in *.
          repeat (match goal with |- _ /\ _ => split end); try assumption; try lia.
          -- eapply (pp_safe_ping_preserve st); [cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq (pp_mping0 R) (pp_mfull s)) ltac:(unfold pp_mping0, pp_mfull; lia)); reflexivity | intros; apply Nat.le_refl | exact Hping0].
          -- eapply (pp_safe_ping_preserve st); [cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq (pp_mping1 R) (pp_mfull s)) ltac:(unfold pp_mping1, pp_mfull; lia)); reflexivity | intros; apply Nat.le_refl | exact Hping1].
          -- intros m0 H1 H2 H3; cbn [es_mbars upd_mbar]; destruct (H1 s Hs) as [Hns0 _]; rewrite (proj2 (Nat.eqb_neq m0 (pp_mfull s)) Hns0); apply Hmb_none; assumption.
          -- unfold pp_prod_pc_inv; repeat (match goal with |- _ /\ _ => split end); [exact Hgp | apply Hne_s; exact Hs | unfold set_prog; rewrite Nat.eqb_refl; reflexivity].
          -- intros s' Hs'. destruct (Nat.eqb_spec s' s) as [->|Hneq'].
             ++ rewrite Nat.eqb_refl. unfold pp_safe_stage_inv.
                assert (Hrev_s : rev_of R (S gp) s = S q) by (unfold s, q; apply pp_rev_of_at_same).
                rewrite Hrev_s, Hrev_gc.
                split; [lia | split; [lia|]].
                exists mb1, mbe. cbn [es_mbars upd_mbar].
                rewrite Nat.eqb_refl, (proj2 (Nat.eqb_neq (pp_mempty R s) (pp_mfull s)) ltac:(unfold pp_mempty, pp_mfull; lia)), Embe.
                repeat (match goal with |- _ /\ _ => split end); try assumption; try reflexivity.
                ** intros Hq0; destruct (Hcvce Hq0) as [cvc_e [He _]]; exists cvc_e; split; [exact He | lia].
                ** rewrite (proj2 (Nat.eqb_neq (S q) q) ltac:(lia)). right.
                   unfold mb1; cbn [mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_slots mb_completed_vcs].
                   rewrite Hphf, Harf, Htxf, Hisf, Hcf, Hpsf.
                   repeat (match goal with |- _ /\ _ => split end);
                     try assumption; try lia; [intros ? H; inversion H | apply Hne_s; exact Hs | apply Hnd_s; exact Hs | apply Forall_forall; auto | |].
                   --- intros x Hx. rewrite (proj2 (nat_in_list_true_iff x (ppr_stage_slots rp s)) Hx).
                       destruct (Hxs x Hx) as (Ho & Hp & _). repeat split; [exact Ho | exact Hp | apply Hwr_s; exact Hx].
                   --- intros r0 x Hr0 Hx. destruct (Hxs x Hx) as (_ & _ & How & _).
                       apply (How r0); unfold pcrp; cbn [pcr_n_cons pp_as_pc_rp]; lia.
             ++ fold s; rewrite (proj2 (Nat.eqb_neq s' s) Hneq').
                assert (Hrev_o : rev_of R (S gp) s' = rev_of R gp s') by (apply pp_rev_of_at_other; [exact Hs' | exact Hneq']).
                pose proof (Hstages s' Hs') as Hs'_inv.
                cbn [pp_prod_g_end] in Hs'_inv.
                unfold pp_safe_stage_inv in Hs'_inv |- *. rewrite Hrev_o.
                eapply (pp_safe_stage_preserve st (upd_mbar st (pp_mfull s) mb1) gp g_c_arr None ret_s s');
                  [cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq (pp_mfull s') (pp_mfull s)) ltac:(unfold pp_mfull; lia)); reflexivity
                  |cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq (pp_mempty R s') (pp_mfull s)) ltac:(unfold pp_mempty, pp_mfull; lia)); reflexivity
                  |intros; reflexivity | intros; apply Nat.le_refl | intros; apply Nat.le_refl | apply Nat.le_refl | intros; reflexivity | exact Hs'_inv].
          -- destruct (turn <? 2 * T).
             ++ destruct Hcons as (apc & ipc & Hgca & Hrets & Hapc & Hipc).
                exists apc, ipc; repeat (match goal with |- _ /\ _ => split end); [exact Hgca | exact Hrets | |].
                ** eapply (pp_act_pc_preserve_other st);
                     [reflexivity
                     |unfold set_prog, pp_prod; rewrite (proj2 (Nat.eqb_neq (turn mod 2) 2) ltac:(pose proof (Nat.mod_upper_bound turn 2 ltac:(lia)); lia)); reflexivity
                     | | exact Hapc].
                   intros s' q' Hs' Hle_gc Hrev [mbf' [Em' Hph']].
                   assert (Hneq_s' : s' <> s).
                   { intro Heq; subst s'. rewrite Embf in Em'; inversion Em'; subst mbf'.
                     rewrite <- Hgca in Hle_gc; lia. }
                   repeat (match goal with |- _ /\ _ => split end).
                   --- rewrite pp_rev_of_at_other by assumption; exact Hrev.
                   --- cbn [es_mbars upd_mbar]; rewrite (proj2 (Nat.eqb_neq (pp_mfull s') (pp_mfull s)) ltac:(unfold pp_mfull; lia)); reflexivity.
                   --- intros; reflexivity.
                ** eapply (pp_idle_pc_preserve_other st);
                     [reflexivity
                     |unfold set_prog, pp_prod; rewrite (proj2 (Nat.eqb_neq (1 - turn mod 2) 2) ltac:(destruct (turn mod 2); lia)); reflexivity
                     |exact Hipc].
             ++ destruct Hcons as (Hgca & Hrets & ipc0 & ipc1 & Hipc0 & Hipc1).
                repeat (match goal with |- _ /\ _ => split end); [exact Hgca | exact Hrets|].
                exists ipc0, ipc1; split;
                  [eapply (pp_idle_pc_preserve_other st); [reflexivity | unfold set_prog, pp_prod; reflexivity | exact Hipc0]
                  |eapply (pp_idle_pc_preserve_other st); [reflexivity | unfold set_prog, pp_prod; reflexivity | exact Hipc1]].
      + cbn [app] in Hpp; rewrite Hpp in Hpp_eq; inversion Hpp_eq; subst a rest; clear Hpp_eq.
        cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha0 Hrest].
        apply (Hprod_sc (PPMid gp mid') Ha0 eq_refl I I).
        intros st1 _ _ _ Hsl _ _ H11.
        unfold pp_prod_pc_inv; repeat (match goal with |- _ /\ _ => split end); [exact Hgp | exact Hrest | exact Hrev_gc | | unfold set_prog; rewrite Nat.eqb_refl; reflexivity].
        intros x Hx; rewrite Hsl; destruct (H11 pp_prod) as [Hv _]; rewrite Hv; apply Hwr_s; exact Hx.
    - (* PPTma gp rem *)
      destruct Hppc as (Hgp & Hne_rem & Hpp).
      destruct rem as [|x rem']; [contradiction|].
      cbn [map app] in Hpp; rewrite Hpp in Hpp_eq; inversion Hpp_eq; subst a rest; clear Hpp_eq.
      set (s := gp mod R) in *. set (q := gp / R) in *. set (L := length (ppr_stage_slots rp s)) in *.
      assert (Hs : s < R) by (unfold s; apply Nat.mod_upper_bound; lia).
      pose proof (Hstages s Hs) as Hs_inv.
      unfold pp_safe_stage_inv in Hs_inv; rewrite Nat.eqb_refl in Hs_inv; cbn [pp_prod_g_end] in Hs_inv.
      assert (Hrev_s : rev_of R (S gp) s = S q) by (unfold s, q; apply pp_rev_of_at_same).
      rewrite Hrev_s in Hs_inv.
      set (qc := rev_of R g_c_arr s) in *.
      destruct Hs_inv as (Hle1 & Hle2 & mbf & mbe & Embf & Embe & Hiaf & Hiae & Hirf & Hire & Hfnf & Hfne &
                          Hivc & Hpe & Hae & Htxe & Hise & Hce & Hpse & Hcvce & Hcase).
      destruct (Nat.eqb_spec (S q) qc) as [Heq_c|Hneq_c]; [destruct Hcase as [Habs _]; discriminate|].
      destruct Hcase as [(_ & Habs & _) |
        (Hphf & Hret_neq & Harf & Htx1 & Htxsum & Hclei & Hcvcf & Hps_in & (Hne' & Hnd_r & Hfa_r & Hlen_r & Hxall) & Hocc0)];
        [discriminate|].
      assert (Hqc_q : qc = q) by lia.
      inversion Hfa_r as [|? ? Hx_in Hfa_r']; subst.
      inversion Hnd_r as [|? ? Hx_nin Hnd_r']; subst.
      pose proof (Hxall x Hx_in) as Hx_prop.
      cbn [nat_in_list existsb] in Hx_prop; rewrite Nat.eqb_refl in Hx_prop; cbn [orb] in Hx_prop.
      destruct Hx_prop as (Hx_own & Hx_prox & Hx_wr).
      assert (Hwf_a : act_wf st (ActMbarTmaIssue pp_prod (pp_mfull s) [x]) = true).
      { apply (pp_act_wf_tma_issue st pp_prod (pp_mfull s) x Hnr Hns Hth ltac:(unfold pp_prod; lia)).
        apply (Hbound_s s x Hs Hx_in). }
      assert (Hvis : mbar_visible_to (rs_vc (es_roles st pp_prod)) pp_prod mbf = true).
      { unfold mbar_visible_to; rewrite Hirf, Nat.eqb_refl; reflexivity. }
      assert (Hsl_ok : slot_writable_by (rs_vc (es_roles st pp_prod)) (es_slots st x) &&
                       slot_reads_fenced st x && slot_store_fenced st x = true).
      { rewrite Hx_wr. unfold slot_reads_fenced, slot_store_fenced; rewrite Hunf.
        destruct (sl_writer (es_slots st x)) as [[? ?]|]; destruct (sl_proxy (es_slots st x)); try reflexivity; exfalso; exact (Hx_prox eq_refl). }
      assert (Hstep : exists st1, epoch_step st (ActMbarTmaIssue pp_prod (pp_mfull s) [x]) = Some st1).
      { eexists; rewrite epoch_step_unfold_wf by exact Hwf_a; unfold epoch_step_core; rewrite Embf, Hvis;
          cbn [forallb]; rewrite Hsl_ok; reflexivity. }
      destruct Hstep as [st1 Hst1].
      split; [eapply pp_step_outcome_of_step; exact Hst1|].
      intros st' Hst'; rewrite Hst1 in Hst'; inversion Hst'; subst st'; clear Hst'.
      rewrite epoch_step_unfold_wf in Hst1 by exact Hwf_a; unfold epoch_step_core in Hst1; rewrite Embf, Hvis in Hst1;
        cbn [forallb] in Hst1; rewrite Hsl_ok in Hst1; cbn [andb fold_left] in Hst1; inversion Hst1; subst st1; clear Hst1.
      set (mb1 := mk_mbar_record (mb_init_arrivals mbf) (mb_init_role mbf) (mb_init_vc mbf) (mb_fenced_init mbf)
                    (mb_phase mbf) (mb_arrived mbf) (mb_pending_tx mbf) (S (mb_issued_tmas mbf)) (mb_completed_tmas mbf)
                    (mb_phase_vc mbf) (nat_list_union (mb_phase_slots mbf) [x]) (mb_completed_vcs mbf)).
      set (st1 := upd_slot (upd_mbar st (pp_mfull s) mb1) x
                    (mk_slot_record (sl_writer (es_slots st x)) (sl_readers (es_slots st x)) VisNone (OwnerTma (pp_mfull s) (mb_phase mbf)))).
      assert (Hppc_next : exists ppc',
        pp_prod_g_end ppc' = S gp /\
        pp_prod_pc_inv st1 (set_prog p pp_prod (map (fun y => ActMbarTmaIssue pp_prod (pp_mfull s) [y]) rem' ++ ppp_post (pp_prod_ch P gp) ++ pp_prod_from (S gp) ++ pp_role_tail rp P pp_prod)) g_c_arr ppc' /\
        (forall s', (match ppc' with PPTma gp' rem0 => if s' =? gp' mod R then Some rem0 else None | _ => None end) =
                    (if (s' =? s) then match rem' with [] => None | _ => Some rem' end else None))).
      { destruct rem' as [|y rem''].
        - cbn [map app].
          destruct (pp_prod_after_post st1 (set_prog p pp_prod (ppp_post (pp_prod_ch P gp) ++ pp_prod_from (S gp) ++ pp_role_tail rp P pp_prod)) g_c_arr gp (ppp_post (pp_prod_ch P gp)) Hgp)
            as [ppc' (Hg' & Hinv' & Hnt')];
            [destruct (Hpch_ok gp Hgp) as (_ & _ & Hpst); exact Hpst
            |unfold set_prog; rewrite Nat.eqb_refl; reflexivity
            |auto|].
          exists ppc'; repeat (match goal with |- _ /\ _ => split end); [exact Hg' | exact Hinv'|].
          intros s'; destruct ppc'; try (destruct (s' =? s); reflexivity); contradiction.
        - exists (PPTma gp (y :: rem'')). split; [reflexivity | split; [unfold pp_prod_pc_inv; repeat (match goal with |- _ /\ _ => split end); [exact Hgp | discriminate | unfold set_prog; rewrite Nat.eqb_refl; reflexivity] |]].
          intros s'; fold s; destruct (s' =? s); reflexivity. }
      destruct Hppc_next as [ppc' (Hgp'_eq & Hppc'_inv & Hmatch_rem)].
      unfold pp_main_inv; repeat (match goal with |- _ /\ _ => split end);
        try (unfold st1; cbn [es_n_roles es_n_slots es_role_threads es_unfenced es_bars es_roles upd_slot upd_mbar]; assumption).
      * intros q0 Hq0; unfold set_prog; destruct (Nat.eqb_spec q0 pp_prod); [unfold pp_prod in *; lia | apply Hge3; exact Hq0].
      * exists turn, ppc', g_c_arr, ret_s.
        rewrite Hgp'_eq.
        repeat (match goal with |- _ /\ _ => split end); try assumption.
        -- eapply (pp_safe_ping_preserve st); [unfold st1; cbn [es_mbars upd_slot upd_mbar]; rewrite (proj2 (Nat.eqb_neq (pp_mping0 R) (pp_mfull s)) ltac:(unfold pp_mping0, pp_mfull; lia)); reflexivity | intros; apply Nat.le_refl | exact Hping0].
        -- eapply (pp_safe_ping_preserve st); [unfold st1; cbn [es_mbars upd_slot upd_mbar]; rewrite (proj2 (Nat.eqb_neq (pp_mping1 R) (pp_mfull s)) ltac:(unfold pp_mping1, pp_mfull; lia)); reflexivity | intros; apply Nat.le_refl | exact Hping1].
        -- intros m0 H1 H2 H3; unfold st1; cbn [es_mbars upd_slot upd_mbar]; destruct (H1 s Hs) as [Hns0 _]; rewrite (proj2 (Nat.eqb_neq m0 (pp_mfull s)) Hns0); apply Hmb_none; assumption.
        -- intros s' Hs'. rewrite Hmatch_rem.
           destruct (Nat.eqb_spec s' s) as [->|Hneq'].
           ++ unfold pp_safe_stage_inv; rewrite Hrev_s; fold qc L.
              split; [exact Hle1 | split; [exact Hle2|]].
              exists mb1, mbe. unfold st1; cbn [es_mbars upd_slot upd_mbar].
              rewrite Nat.eqb_refl, (proj2 (Nat.eqb_neq (pp_mempty R s) (pp_mfull s)) ltac:(unfold pp_mempty, pp_mfull; lia)), Embe.
              repeat (match goal with |- _ /\ _ => split end); try assumption; try reflexivity.
              ** intros Hqc; destruct (Hcvce Hqc) as [cvc_e [He _]]; exists cvc_e; split; [exact He | lia].
              ** rewrite (proj2 (Nat.eqb_neq (S q) qc) Hneq_c). right.
                 unfold mb1; cbn [mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_slots mb_completed_vcs].
                 repeat (match goal with |- _ /\ _ => split end); try assumption; try lia.
                 --- intros y Hy. apply nat_list_union_in in Hy as [Hy|[<-|[]]]; [apply Hps_in; exact Hy | exact Hx_in].
                 --- assert (Hslot_rem : forall y, In y (ppr_stage_slots rp s) ->
                       if nat_in_list y rem' then
                         sl_owner (es_slots st1 y) = OwnerNone /\ sl_proxy (es_slots st1 y) <> VisGeneric /\
                         slot_writable_by (rs_vc (es_roles st1 pp_prod)) (es_slots st1 y) = true
                       else In y (nat_list_union (mb_phase_slots mbf) [x]) /\ sl_owner (es_slots st1 y) = OwnerTma (pp_mfull s) qc).
                     { intros y Hy. destruct (Nat.eqb_spec y x) as [->|Hyx].
                       - rewrite (proj2 (nat_in_list_false_iff x rem') Hx_nin).
                         split; [apply nat_list_union_in; right; left; reflexivity|].
                         unfold st1; cbn [es_slots upd_slot upd_mbar sl_owner]; rewrite Nat.eqb_refl, Hphf; reflexivity.
                       - pose proof (Hxall y Hy) as Hy_old.
                         cbn [nat_in_list existsb] in Hy_old; rewrite (proj2 (Nat.eqb_neq y x) Hyx) in Hy_old; cbn [orb] in Hy_old.
                         unfold st1; cbn [es_slots es_roles upd_slot upd_mbar]; rewrite (proj2 (Nat.eqb_neq y x) Hyx).
                         unfold nat_in_list; destruct (existsb (Nat.eqb y) rem'); [exact Hy_old|].
                         destruct Hy_old as [Hin Ho]; split; [apply nat_list_union_in; left; exact Hin | exact Ho]. }
                     destruct rem' as [|z rem''].
                     +++ cbn [length] in Hlen_r. split; [lia|].
                         intros y Hy. pose proof (Hslot_rem y Hy) as Hsr. cbn [nat_in_list] in Hsr. exact Hsr.
                     +++ cbn [length] in Hlen_r |- *. repeat split; try discriminate; try assumption; lia.
           ++ pose proof (Hstages s' Hs') as Hs'_inv.
              fold s in Hs'_inv; rewrite (proj2 (Nat.eqb_neq s' s) Hneq') in Hs'_inv.
              eapply (pp_safe_stage_preserve st); [ | | | | | | | exact Hs'_inv].
              ** unfold st1; cbn [es_mbars upd_slot upd_mbar]; rewrite (proj2 (Nat.eqb_neq (pp_mfull s') (pp_mfull s)) ltac:(unfold pp_mfull; lia)); reflexivity.
              ** unfold st1; cbn [es_mbars upd_slot upd_mbar]; rewrite (proj2 (Nat.eqb_neq (pp_mempty R s') (pp_mfull s)) ltac:(unfold pp_mempty, pp_mfull; lia)); reflexivity.
              ** intros y Hy; unfold st1; cbn [es_slots upd_slot upd_mbar].
                 assert (Hyx : y <> x) by (intro Heq; subst y; exact (Hdisj_s s s' x Hs Hs' ltac:(lia) Hx_in Hy)).
                 rewrite (proj2 (Nat.eqb_neq y x) Hyx); reflexivity.
              ** intros; apply Nat.le_refl.
              ** intros; apply Nat.le_refl.
              ** apply Nat.le_refl.
              ** intros; reflexivity.
        -- destruct (turn <? 2 * T).
           ++ destruct Hcons as (apc & ipc & Hgca & Hrets & Hapc & Hipc).
              exists apc, ipc; repeat (match goal with |- _ /\ _ => split end); [exact Hgca | exact Hrets | |].
              ** eapply (pp_act_pc_preserve_other st);
                   [reflexivity
                   |unfold set_prog, pp_prod; rewrite (proj2 (Nat.eqb_neq (turn mod 2) 2) ltac:(pose proof (Nat.mod_upper_bound turn 2 ltac:(lia)); lia)); reflexivity
                   | | exact Hapc].
                 intros s' q' Hs' Hle_gc Hrev [mbf' [Em' Hph']].
                 assert (Hneq_s' : s' <> s).
                 { intro Heq; subst s'. rewrite Embf in Em'; inversion Em'; subst mbf'.
                   rewrite <- Hgca in Hle_gc; fold qc in Hle_gc; lia. }
                 repeat (match goal with |- _ /\ _ => split end); [exact Hrev| |].
                 --- unfold st1; cbn [es_mbars upd_slot upd_mbar]; rewrite (proj2 (Nat.eqb_neq (pp_mfull s') (pp_mfull s)) ltac:(unfold pp_mfull; lia)); reflexivity.
                 --- intros y Hy; unfold st1; cbn [es_slots upd_slot upd_mbar].
                     assert (Hyx : y <> x) by (intro Heq; subst y; exact (Hdisj_s s s' x Hs Hs' ltac:(lia) Hx_in Hy)).
                     rewrite (proj2 (Nat.eqb_neq y x) Hyx); reflexivity.
              ** eapply (pp_idle_pc_preserve_other st);
                   [reflexivity
                   |unfold set_prog, pp_prod; rewrite (proj2 (Nat.eqb_neq (1 - turn mod 2) 2) ltac:(destruct (turn mod 2); lia)); reflexivity
                   |exact Hipc].
           ++ destruct Hcons as (Hgca & Hrets & ipc0 & ipc1 & Hipc0 & Hipc1).
              repeat (match goal with |- _ /\ _ => split end); [exact Hgca | exact Hrets|].
              exists ipc0, ipc1; split;
                [eapply (pp_idle_pc_preserve_other st); [reflexivity | unfold set_prog, pp_prod; reflexivity | exact Hipc0]
                |eapply (pp_idle_pc_preserve_other st); [reflexivity | unfold set_prog, pp_prod; reflexivity | exact Hipc1]].
    - (* PPPost gp post *)
      destruct Hppc as (Hgp & Hne & Hsc & Hpp).
      destruct post as [|a0 post']; [contradiction|].
      cbn [app] in Hpp; rewrite Hpp in Hpp_eq; inversion Hpp_eq; subst a rest; clear Hpp_eq.
      cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha0 Hrest].
      destruct (pp_prod_after_post st (set_prog p pp_prod (post' ++ pp_prod_from (S gp) ++ pp_role_tail rp P pp_prod)) g_c_arr gp post' Hgp Hrest
                  ltac:(unfold set_prog; rewrite Nat.eqb_refl; reflexivity) ltac:(auto)) as [ppc' (Hg' & Hinv' & Hnt')].
      apply (Hprod_sc ppc' Ha0 Hg' I Hnt').
      intros st1 _ _ _ Hsl _ _ H11.
      eapply pp_prod_pc_preserve_other; [destruct (H11 pp_prod) as [Hv _]; exact Hv | reflexivity | | exact Hinv'].
      intros gp0 mid0 Heq; subst ppc'; destruct Hinv' as (_&_&Hrev0&_); split; [exact Hrev0 | intros; rewrite Hsl; reflexivity].
    - (* PPTailPre pre *)
      destruct Hppc as (Hne & Hsc & Hpp).
      destruct pre as [|a0 pre']; [contradiction|].
      cbn [app] in Hpp; rewrite Hpp in Hpp_eq; inversion Hpp_eq; subst a rest; clear Hpp_eq.
      cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha0 Hrest].
      destruct (pp_prod_after_tail_pre st (set_prog p pp_prod (pre' ++ (if ppr_trailing_bar rp then [pp_bar0] else []) ++ pp_tail_post P pp_prod)) g_c_arr pre' Hrest
                  ltac:(unfold set_prog; rewrite Nat.eqb_refl; reflexivity)) as [ppc' (Hg' & Hinv' & Hnt')].
      apply (Hprod_sc ppc' Ha0 Hg' I Hnt').
      intros st1 _ _ _ Hsl _ _ H11.
      eapply pp_prod_pc_preserve_other; [destruct (H11 pp_prod) as [Hv _]; exact Hv | reflexivity | | exact Hinv'].
      intros gp0 mid0 Heq; subst ppc'; destruct Hinv' as (_&_&Hrev0&_); split; [exact Hrev0 | intros; rewrite Hsl; reflexivity].
    - (* PPTailBar: impossible *)
      destruct Hppc as [_ Hpp]; rewrite Hpp in Hpp_eq; inversion Hpp_eq; subst a; discriminate Hact_r.
    - (* PPTailPost post *)
      destruct Hppc as (Hsc & Hpp).
      destruct post as [|a0 post']; [rewrite Hpp in Hpp_eq; discriminate|].
      rewrite Hpp in Hpp_eq; inversion Hpp_eq; subst a rest; clear Hpp_eq.
      cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha0 Hrest].
      apply (Hprod_sc (PPTailPost post') Ha0 eq_refl I I).
      intros st1 _ _ _ _ _ _ _. split; [exact Hrest | unfold set_prog; rewrite Nat.eqb_refl; reflexivity].
  Qed.

  Definition pp_act_after_mid_pc (c t ck : nat) (mid : list epoch_action) : pp_act_pc :=
    match mid with
    | [] => if ck =? 0 then if C <=? 1 then CADrainWait else CAChkPre 1 (ppc_c_pre (ppt_chunks (pp_tile P c t) 1))
            else CAWaitPrev ck
    | _ :: _ => CAMid ck mid
    end.

  Lemma pp_act_after_mid : forall st p turn g_p ck mid,
    let c := turn mod 2 in
    let t := turn / 2 in
    let base_g := turn * C in
    let g := base_g + ck in let s := g mod R in let q := g / R in
    let sp := (g - 1) mod R in let qp_prev := (g - 1) / R in
    let tail_after_chunks :=
      [ActWgmmaWait c 0; ActMbarArrive c (pp_mempty R ((base_g + C - 1) mod R)) 1 false; ActMbarArrive c (pp_ping_of c) 1 false] ++
      ppt_epi (pp_tile P c t) ++ pp_cons_tiles_from c (S t) ++ pp_role_tail rp P c in
    let chunks_from (k : nat) :=
      flat_map (fun j => pp_cons_chunk_acts rp c (base_g + j) (negb (j =? 0)) (ppt_chunks (pp_tile P c t) j)) (seq k (C - k)) in
    turn < 2 * T -> ck < C ->
    forallb (is_scx_r AR c) mid = true ->
    (forall grp, In grp (rs_wgmma_queue (es_roles st c)) -> forall rg, In rg (wg_regs grp) -> In rg AR) ->
    rs_wgmma_pending_smem (es_roles st c) = [] ->
    rs_wgmma_pending_regs (es_roles st c) = [] ->
    (if ck =? 0 then exists grp_c, rs_wgmma_queue (es_roles st c) = [grp_c] /\
          (forall x, In x (wg_smem_slots grp_c) -> In x (ppr_stage_slots rp s))
     else rev_of R g_p sp = S qp_prev /\
          (exists mbf_p, es_mbars st (pp_mfull sp) = Some mbf_p /\ mb_phase mbf_p = S qp_prev) /\
          pp_stage_writer_hb st c sp /\
          exists grp_p grp_c, rs_wgmma_queue (es_roles st c) = [grp_p; grp_c] /\
            (forall x, In x (wg_smem_slots grp_p) -> In x (ppr_stage_slots rp sp)) /\
            (forall x, In x (wg_smem_slots grp_c) -> In x (ppr_stage_slots rp s))) ->
    rev_of R g_p s = S q ->
    (exists mbf, es_mbars st (pp_mfull s) = Some mbf /\ mb_phase mbf = S q) ->
    pp_stage_writer_hb st c s ->
    p c = mid ++ (if negb (ck =? 0) then [ActWgmmaWait c 1; ActMbarArrive c (pp_mempty R sp) 1 false] else []) ++
          chunks_from (S ck) ++ tail_after_chunks ->
    exists apc',
      apc' = pp_act_after_mid_pc c t ck mid /\
      pp_act_g_arr base_g apc' = (if ck =? 0 then base_g else base_g + ck - 1) /\
      pp_act_ret_s base_g apc' = None /\
      pp_act_pc_inv st p turn g_p apc'.
  Proof.
    intros st p turn g_p ck mid c t base_g g s q sp qp_prev tail_after_chunks chunks_from
      Hturn Hck Hsc Hqr Hps Hpr Hq Hrevs Hmbfs Hhbs Hp.
    destruct mid as [|a0 mid'].
    - cbn [app] in Hp. destruct (Nat.eqb_spec ck 0) as [Hck0|Hcknz].
      + subst ck. cbn [Nat.eqb negb app] in Hq, Hp |- *.
        destruct (le_lt_dec C 1) as [HC1|HC2].
        * assert (HC_eq : C = 1) by lia.
          assert (Hcf1 : chunks_from 1 = []) by (unfold chunks_from; replace (C - 1) with 0 by lia; reflexivity).
          rewrite Hcf1 in Hp; cbn [app] in Hp.
          unfold tail_after_chunks in Hp.
          exists CADrainWait. unfold pp_act_after_mid_pc; rewrite (proj2 (Nat.leb_le C 1) HC1); cbn [pp_act_g_arr pp_act_ret_s Nat.eqb].
          unfold pp_act_pc_inv; fold c t base_g.
          replace (base_g + C - 1) with g in * by (unfold g; lia).
          repeat (match goal with |- _ /\ _ => split end); try (unfold g; lia); try reflexivity; try assumption.
          intros rg Hrg; rewrite Hpr in Hrg; destruct Hrg.
        * exists (CAChkPre 1 (ppc_c_pre (ppt_chunks (pp_tile P c t) 1))).
          unfold pp_act_after_mid_pc; rewrite (proj2 (Nat.leb_gt C 1) HC2); cbn [pp_act_g_arr pp_act_ret_s Nat.eqb].
          unfold pp_act_pc_inv; fold c t base_g; cbn [Nat.eqb].
          replace (base_g + 1 - 1) with g in * by (unfold g; lia).
          repeat (match goal with |- _ /\ _ => split end); try (unfold g; lia); try reflexivity; try assumption.
          -- intros rg Hrg; rewrite Hpr in Hrg; destruct Hrg.
          -- assert (Hc2 : c < 2) by (unfold c; apply Nat.mod_upper_bound; lia).
             assert (HtT : t < T) by (unfold t; apply Nat.Div0.div_lt_upper_bound; lia).
             destruct (Htl_ok c t Hc2 HtT) as (_ & _ & Hch).
             destruct (Hch 1 HC2) as [Hpre _]. exact Hpre.
          -- assert (Hcf1 : chunks_from 1 =
               pp_cons_chunk_acts rp c (base_g + 1) true (ppt_chunks (pp_tile P c t) 1) ++ chunks_from 2).
             { unfold chunks_from. replace (C - 1) with (S (C - 2)) by lia. cbn [seq flat_map]. reflexivity. }
             rewrite Hcf1 in Hp. unfold pp_cons_chunk_acts in Hp. rewrite <- !app_assoc in Hp.
             replace (base_g + 1 - 1) with g in Hp by (unfold g; lia). exact Hp.
      + cbn [negb app] in Hp.
        exists (CAWaitPrev ck). unfold pp_act_after_mid_pc; cbn [pp_act_g_arr pp_act_ret_s].
        unfold pp_act_pc_inv; fold c t base_g.
        rewrite (proj2 (Nat.eqb_neq ck 0) Hcknz).
        repeat (match goal with |- _ /\ _ => split end); try lia; try reflexivity; try assumption;
          try (intros rg Hrg; rewrite Hpr in Hrg; destruct Hrg);
          try (destruct Hq as (H1 & H2 & H3 & H4); exact H1 || exact H2 || exact H3 || exact H4).
    - exists (CAMid ck (a0 :: mid')). unfold pp_act_after_mid_pc; cbn [pp_act_g_arr pp_act_ret_s].
      unfold pp_act_pc_inv; fold c t base_g.
      repeat (match goal with |- _ /\ _ => split end); try reflexivity; try discriminate; try assumption.
      intros rg Hrg; rewrite Hpr in Hrg; destruct Hrg.
  Qed.

  Lemma pp_act_next_chunk : forall st p turn g_p ck,
    let c := turn mod 2 in
    let t := turn / 2 in
    let base_g := turn * C in
    let g := base_g + ck in let s := g mod R in let q := g / R in
    let tail_after_chunks :=
      [ActWgmmaWait c 0; ActMbarArrive c (pp_mempty R ((base_g + C - 1) mod R)) 1 false; ActMbarArrive c (pp_ping_of c) 1 false] ++
      ppt_epi (pp_tile P c t) ++ pp_cons_tiles_from c (S t) ++ pp_role_tail rp P c in
    let chunks_from (k : nat) :=
      flat_map (fun j => pp_cons_chunk_acts rp c (base_g + j) (negb (j =? 0)) (ppt_chunks (pp_tile P c t) j)) (seq k (C - k)) in
    turn < 2 * T -> 1 <= ck -> ck < C ->
    (forall grp, In grp (rs_wgmma_queue (es_roles st c)) -> forall rg, In rg (wg_regs grp) -> In rg AR) ->
    rs_wgmma_pending_smem (es_roles st c) = [] ->
    rs_wgmma_pending_regs (es_roles st c) = [] ->
    (exists grp_c, rs_wgmma_queue (es_roles st c) = [grp_c] /\
      (forall x, In x (wg_smem_slots grp_c) -> In x (ppr_stage_slots rp s))) ->
    rev_of R g_p s = S q ->
    (exists mbf, es_mbars st (pp_mfull s) = Some mbf /\ mb_phase mbf = S q) ->
    pp_stage_writer_hb st c s ->
    p c = chunks_from (S ck) ++ tail_after_chunks ->
    exists apc',
      pp_act_g_arr base_g apc' = base_g + ck /\
      pp_act_ret_s base_g apc' = None /\
      pp_act_pc_inv st p turn g_p apc'.
  Proof.
    intros st p turn g_p ck c t base_g g s q tail_after_chunks chunks_from
      Hturn Hck1 Hck Hqr Hps Hpr Hq Hrevs Hmbfs Hhbs Hp.
    destruct (le_lt_dec C (S ck)) as [Hdone|Hmore].
    - assert (Hck_last : ck = C - 1) by lia.
      assert (Hcf : chunks_from (S ck) = []) by (unfold chunks_from; replace (C - S ck) with 0 by lia; reflexivity).
      rewrite Hcf in Hp; cbn [app] in Hp.
      unfold tail_after_chunks in Hp.
      exists CADrainWait. cbn [pp_act_g_arr pp_act_ret_s].
      unfold pp_act_pc_inv; fold c t base_g.
      replace (base_g + C - 1) with g in * by (unfold g; lia).
      repeat (match goal with |- _ /\ _ => split end); try (unfold g; lia); try reflexivity; try assumption.
      intros rg Hrg; rewrite Hpr in Hrg; destruct Hrg.
    - exists (CAChkPre (S ck) (ppc_c_pre (ppt_chunks (pp_tile P c t) (S ck)))).
      cbn [pp_act_g_arr pp_act_ret_s Nat.eqb].
      unfold pp_act_pc_inv; fold c t base_g; cbn [Nat.eqb].
      replace (base_g + S ck - 1) with g in * by (unfold g; lia).
      repeat (match goal with |- _ /\ _ => split end); try (unfold g; lia); try reflexivity; try assumption.
      + intros rg Hrg; rewrite Hpr in Hrg; destruct Hrg.
      + assert (Hc2 : c < 2) by (unfold c; apply Nat.mod_upper_bound; lia).
        assert (HtT : t < T) by (unfold t; apply Nat.Div0.div_lt_upper_bound; lia).
        destruct (Htl_ok c t Hc2 HtT) as (_ & _ & Hch).
        destruct (Hch (S ck) Hmore) as [Hpre _]. cbn [Nat.eqb] in Hpre. exact Hpre.
      + assert (Hcf : chunks_from (S ck) =
          pp_cons_chunk_acts rp c (base_g + S ck) true (ppt_chunks (pp_tile P c t) (S ck)) ++ chunks_from (S (S ck))).
        { unfold chunks_from. replace (C - S ck) with (S (C - S (S ck))) by lia. cbn [seq flat_map]. reflexivity. }
        rewrite Hcf in Hp. unfold pp_cons_chunk_acts in Hp. rewrite <- !app_assoc in Hp.
        replace (base_g + S ck - 1) with g in Hp by (unfold g; lia). exact Hp.
  Qed.

  Lemma pp_main_step_act : forall st p a rest,
    pp_main_inv st p ->
    forall turn ppc g_c_arr ret_s apc ipc,
      turn < 2 * T ->
      g_c_arr <= pp_prod_g_end ppc -> pp_prod_g_end ppc <= g_c_arr + R ->
      pp_safe_ping_inv st (pp_mping0 R) ((turn + 1) / 2) ->
      pp_safe_ping_inv st (pp_mping1 R) (turn / 2) ->
      (forall m, (forall s, s < R -> m <> pp_mfull s /\ m <> pp_mempty R s) -> m <> pp_mping0 R -> m <> pp_mping1 R -> es_mbars st m = None) ->
      pp_prod_pc_inv st p g_c_arr ppc ->
      (forall s, s < R -> pp_safe_stage_inv st (pp_prod_g_end ppc) g_c_arr
        (match ppc with PPTma gp rem => if s =? gp mod R then Some rem else None | _ => None end) ret_s s) ->
      g_c_arr = pp_act_g_arr (turn * C) apc ->
      ret_s = pp_act_ret_s (turn * C) apc ->
      pp_act_pc_inv st p turn (pp_prod_g_end ppc) apc ->
      pp_idle_pc_inv st p (1 - turn mod 2) (if (1 - turn mod 2) =? 0 then (turn + 1) / 2 else turn / 2) ipc ->
      p (turn mod 2) = a :: rest ->
      act_role a = Some (turn mod 2) ->
      epoch_step_outcome st a <> StepErr /\
      (forall st', epoch_step st a = Some st' -> pp_main_inv st' (set_prog p (turn mod 2) rest)).
  Proof.
    intros st p a rest
      (Hnr & Hns & Hth & Hunf & Hbar0 & Hge3 & Hpq & Hps & Hpr & _)
      turn ppc g_c_arr ret_s apc ipc
      Hturn Hgc_le Hgp_le Hping0 Hping1 Hmb_none Hppc Hstages Hgca Hrets Hapc Hipc Hpc_eq Hact_r.
    set (c := turn mod 2) in *.
    set (ci := 1 - c) in *.
    set (t := turn / 2) in *.
    set (base_g := turn * C) in *.
    set (g_p := pp_prod_g_end ppc) in *.
    assert (Hc2 : c < 2) by (unfold c; apply Nat.mod_upper_bound; lia).
    assert (Hci2 : ci < 2) by (unfold ci; lia).
    assert (Hc_neq_ci : c <> ci) by (unfold ci; lia).
    assert (HtT : t < T) by (unfold t; apply Nat.Div0.div_lt_upper_bound; lia).
    destruct Hapc as (Hqr & Hpr_ar & Hapc_body).
    cbv zeta in Hqr, Hpr_ar, Hapc_body; fold c t base_g in Hqr, Hpr_ar, Hapc_body.
    (* Helper for scalar actions of active consumer c *)
    assert (Hact_sc : forall apc',
      is_sc_r c a = true ->
      (forall rg, a = ActScalarRegRead c rg \/ a = ActScalarRegWrite c rg -> reg_in_flight (es_roles st c) rg = false) ->
      g_c_arr = pp_act_g_arr base_g apc' ->
      ret_s = pp_act_ret_s base_g apc' ->
      (forall st1,
        es_n_roles st1 = 3 -> es_n_slots st1 = ppr_n_slots rp -> es_role_threads st1 = pp_threads ->
        es_slots st1 = es_slots st -> es_mbars st1 = es_mbars st ->
        (forall q, q <> c -> es_roles st1 q = es_roles st q) ->
        (forall q, rs_vc (es_roles st1 q) = rs_vc (es_roles st q) /\
                   rs_wgmma_queue (es_roles st1 q) = rs_wgmma_queue (es_roles st q) /\
                   rs_wgmma_pending_smem (es_roles st1 q) = rs_wgmma_pending_smem (es_roles st q) /\
                   rs_wgmma_pending_regs (es_roles st1 q) = rs_wgmma_pending_regs (es_roles st q)) ->
        (forall rg, In rg (rs_wgmma_touched_regs (es_roles st1 c)) ->
          In rg (rs_wgmma_touched_regs (es_roles st c)) \/ a = ActScalarRegWrite c rg) ->
        pp_act_pc_inv st1 (set_prog p c rest) turn g_p apc') ->
      epoch_step_outcome st a <> StepErr /\
      (forall st', epoch_step st a = Some st' -> pp_main_inv st' (set_prog p c rest))).
    { intros apc' Hsc Hnif Hgca' Hrets' Hmk_apc.
      destruct (pp_sc_step_single st c a Hnr Hth ltac:(lia) Hsc Hnif) as
        [st1 (Hst1 & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12)].
      split; [eapply pp_step_outcome_of_step; exact Hst1|].
      intros st' Hst'; rewrite Hst1 in Hst'; inversion Hst'; subst st'; clear Hst'.
      unfold pp_main_inv; repeat (match goal with |- _ /\ _ => split end); try congruence; try assumption.
      - intros q Hq; unfold set_prog; destruct (Nat.eqb_spec q c); [lia | apply Hge3; exact Hq].
      - rewrite S10 by (unfold pp_prod; lia); exact Hpq.
      - rewrite S10 by (unfold pp_prod; lia); exact Hps.
      - rewrite S10 by (unfold pp_prod; lia); exact Hpr.
      - exists turn, ppc, g_c_arr, ret_s; repeat (match goal with |- _ /\ _ => split end); try lia; try assumption.
        + eapply pp_safe_ping_preserve; [rewrite S5; reflexivity | intros q _; destruct (S11 q) as [Hv _]; rewrite Hv; lia | exact Hping0].
        + eapply pp_safe_ping_preserve; [rewrite S5; reflexivity | intros q _; destruct (S11 q) as [Hv _]; rewrite Hv; lia | exact Hping1].
        + intros m0 H1 H2 H3; rewrite S5; apply Hmb_none; assumption.
        + eapply pp_prod_pc_preserve_other; [rewrite S10 by (unfold pp_prod; lia); reflexivity | unfold set_prog, pp_prod; rewrite (proj2 (Nat.eqb_neq 2 c) ltac:(lia)); reflexivity | | exact Hppc].
          intros gp mid Heq; subst ppc; destruct Hppc as (_&_&Hrev0&_); split; [exact Hrev0 | intros; rewrite S4; reflexivity].
        + intros s Hs; eapply pp_safe_stage_preserve; [rewrite S5; reflexivity | rewrite S5; reflexivity | rewrite S4; intros; reflexivity
            | intros q _; destruct (S11 q) as [Hv _]; rewrite Hv; lia
            | intros q; destruct (S11 pp_prod) as [Hv _]; rewrite Hv; lia
            | destruct (S11 pp_env_role) as [Hv _]; rewrite Hv; lia
            | intros q x _ _; destruct (S11 q) as (_ & Hq & Hs' & _); unfold wgq_of; rewrite Hq, Hs'; reflexivity
            | exact (Hstages s Hs)].
        + rewrite (proj2 (Nat.ltb_lt turn (2 * T)) Hturn).
          exists apc', ipc; repeat (match goal with |- _ /\ _ => split end); [exact Hgca' | exact Hrets' | |].
          * apply Hmk_apc; try congruence; assumption.
          * eapply pp_idle_pc_preserve_other; [apply S10; lia | unfold set_prog; fold c ci; rewrite (proj2 (Nat.eqb_neq ci c) ltac:(lia)); reflexivity | exact Hipc]. }
    (* Helper for reg_in_flight = false from is_scx_r AR c a *)
    assert (Hscx_nif : is_scx_r AR c a = true ->
      forall rg, a = ActScalarRegRead c rg \/ a = ActScalarRegWrite c rg -> reg_in_flight (es_roles st c) rg = false).
    { intros Hscx rg [->| ->]; cbn [is_scx_r] in Hscx; apply andb_prop in Hscx as [_ Hnin];
        apply negb_true_iff in Hnin; unfold reg_in_flight, reg_in_wgmma_queue;
        rewrite orb_false_iff; split.
      - apply nat_in_list_false_iff; intro Hin; apply Hpr_ar in Hin; apply nat_in_list_true_iff in Hin; congruence.
      - apply Bool.not_true_is_false; rewrite existsb_exists; intros [grp [Hgrp Hin]]; apply nat_in_list_true_iff in Hin;
          pose proof (Hqr grp Hgrp rg Hin) as Har; apply nat_in_list_true_iff in Har; congruence.
      - apply nat_in_list_false_iff; intro Hin; apply Hpr_ar in Hin; apply nat_in_list_true_iff in Hin; congruence.
      - apply Bool.not_true_is_false; rewrite existsb_exists; intros [grp [Hgrp Hin]]; apply nat_in_list_true_iff in Hin;
          pose proof (Hqr grp Hgrp rg Hin) as Har; apply nat_in_list_true_iff in Har; congruence. }
    (* Dispatch on the 10 active-consumer PC states *)
    destruct apc as [pre|ck pre|ck|ck iss|ck mid|ck|ck| | |].
    - (* 1. CAWait pre *)
      destruct Hapc_body as (Hturn_pos & Hsc & Hcq & Hcps & Hcpr & Hpc).
      destruct pre as [|a0 pre'].
      + (* ActMbarTryWait c (pp_ping_of ci) par_wait false -> SUCCEEDS! *)
        cbv zeta in Hpc; fold c t base_g ci in Hpc; cbn [app] in Hpc; rewrite Hpc in Hpc_eq; inversion Hpc_eq; subst a rest; clear Hpc_eq.
        assert (Hping_ready : exists mb cvc,
          es_mbars st (pp_ping_of ci) = Some mb /\
          mbar_visible_to (rs_vc (es_roles st c)) c mb = true /\
          0 < mb_phase mb /\
          Bool.eqb (Nat.odd (mb_phase mb)) (if c =? 0 then Nat.odd (t - 1) else Nat.odd t) = false /\
          mb_completed_vcs mb (mb_phase mb - 1) = Some cvc).
        { destruct (Nat.eqb_spec c 0) as [Hc0|Hc1].
          - assert (Hci1 : ci = 1) by lia.
            assert (Ht_pos : 0 < t).
            { unfold t, c in *. pose proof (Nat.div_mod turn 2 ltac:(lia)); lia. }
            assert (Hph1 : turn / 2 = t) by reflexivity.
            unfold pp_ping_of; rewrite Hci1, Hc0; cbn [Nat.eqb].
            destruct Hping1 as [mb1 (E1 & _ & Hir1 & Hfn1 & Hvc1 & Hph & _&_&_&_&_& Hcv1)].
            destruct (Hcv1 ltac:(lia)) as [cvc Hc].
            exists mb1, cvc; repeat split; try assumption; try lia.
            + unfold mbar_visible_to; rewrite Hir1, Hfn1; unfold vc_happens_after; apply Nat.leb_le; apply Hvc1; lia.
            + rewrite Hph; fold t. replace t with (S (t - 1)) at 1 by lia.
              rewrite Nat.odd_succ, <- Nat.negb_odd. destruct (Nat.odd (t - 1)); reflexivity.
            + rewrite Hph; exact Hc.
          - assert (Hc_eq1 : c = 1) by lia. assert (Hci0 : ci = 0) by lia.
            assert (Hph0 : (turn + 1) / 2 = S t).
            { unfold t, c in *. pose proof (Nat.div_mod turn 2 ltac:(lia)).
              symmetry; eapply Nat.div_unique with (r := 0); lia. }
            unfold pp_ping_of; rewrite Hci0, Hc_eq1; cbn [Nat.eqb].
            destruct Hping0 as [mb0 (E0 & _ & Hir0 & Hfn0 & Hvc0 & Hph & _&_&_&_&_& Hcv0)].
            destruct (Hcv0 ltac:(lia)) as [cvc Hc].
            exists mb0, cvc; repeat split; try assumption; try lia.
            + unfold mbar_visible_to; rewrite Hir0, Hfn0; unfold vc_happens_after; apply Nat.leb_le; apply Hvc0; lia.
            + rewrite Hph, Hph0, Nat.odd_succ, <- Nat.negb_odd. destruct (Nat.odd t); reflexivity.
            + rewrite Hph; exact Hc. }
        destruct Hping_ready as [mb [cvc (Emb & Hvis & Hph_pos & Hpar_f & Hcvc)]].
        assert (Hwf_a : act_wf st (ActMbarTryWait c (pp_ping_of ci) (if c =? 0 then Nat.odd (t - 1) else Nat.odd t) false) = true)
          by (apply (pp_act_wf_mbar_op st _ Hnr Hth); simpl; lia).
        set (vc' := vc_join (rs_vc (es_roles st c)) cvc).
        set (st1 := upd_role st c (set_role_vc (es_roles st c) vc')).
        assert (Hstep : epoch_step st (ActMbarTryWait c (pp_ping_of ci) (if c =? 0 then Nat.odd (t - 1) else Nat.odd t) false) = Some st1).
        { rewrite epoch_step_unfold_wf by exact Hwf_a; unfold epoch_step_core; rewrite Emb, Hvis, Hpar_f.
          destruct (mb_phase mb) as [|ph'] eqn:Eph; [lia|].
          replace (S ph' - 1) with ph' in Hcvc by lia. rewrite Hcvc; reflexivity. }
        split; [eapply pp_step_outcome_of_step; exact Hstep|].
        intros st' Hst'; rewrite Hstep in Hst'; inversion Hst'; subst st'; clear Hst'.
        assert (Hvc_le : forall q, rs_vc (es_roles st c) q <= vc' q)
          by (intros q; unfold vc', vc_join; lia).
        unfold pp_main_inv; repeat (match goal with |- _ /\ _ => split end);
          try (unfold st1; cbn [es_n_roles es_n_slots es_role_threads es_unfenced es_bars es_roles upd_role]; assumption).
        * intros q Hq; unfold set_prog; destruct (Nat.eqb_spec q c); [lia | apply Hge3; exact Hq].
        * unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); exact Hpq.
        * unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); exact Hps.
        * unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); exact Hpr.
        * exists turn, ppc, g_c_arr, ret_s; repeat (match goal with |- _ /\ _ => split end); try lia; try assumption.
          -- eapply (pp_safe_ping_preserve st); [reflexivity| |exact Hping0].
             intros q _; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q c) as [->|]; [cbn [rs_vc set_role_vc]; apply Hvc_le | lia].
          -- eapply (pp_safe_ping_preserve st); [reflexivity| |exact Hping1].
             intros q _; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q c) as [->|]; [cbn [rs_vc set_role_vc]; apply Hvc_le | lia].
          -- eapply pp_prod_pc_preserve_other; [unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); reflexivity
               |unfold set_prog, pp_prod; rewrite (proj2 (Nat.eqb_neq 2 c) ltac:(lia)); reflexivity | | exact Hppc].
             intros gp mid Heq; subst ppc; destruct Hppc as (_&_&Hrev0&_); split; [exact Hrev0 | intros; reflexivity].
          -- intros s Hs; eapply (pp_safe_stage_preserve st); [reflexivity | reflexivity | intros; reflexivity | | | | | exact (Hstages s Hs)].
             ++ intros q _; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q c) as [->|]; [cbn [rs_vc set_role_vc]; apply Hvc_le | lia].
             ++ intros q; unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); lia.
             ++ unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_env_role c) ltac:(unfold pp_env_role; lia)); lia.
             ++ intros q x _ _; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q c) as [->|]; [cbn [wgq_of set_role_vc]; reflexivity | reflexivity].
          -- rewrite (proj2 (Nat.ltb_lt turn (2 * T)) Hturn).
             exists (CAChkPre 0 (ppc_c_pre (ppt_chunks (pp_tile P c t) 0))), ipc.
             cbn [pp_act_g_arr pp_act_ret_s Nat.eqb] in Hgca, Hrets |- *.
             split; [exact Hgca | split; [exact Hrets | split; [unfold pp_act_pc_inv; fold c t base_g; cbn [Nat.eqb]; repeat (match goal with |- _ /\ _ => split end) |]]].
             ++ unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue set_role_vc]; exact Hqr.
             ++ unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_pending_regs set_role_vc]; exact Hpr_ar.
             ++ exact HC.
             ++ destruct (Htl_ok c t Hc2 HtT) as (_ & _ & Hch).
                destruct (Hch 0 ltac:(lia)) as [Hpre _]; exact Hpre.
             ++ unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; exact Hcps.
             ++ unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; exact Hcpr.
             ++ unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; exact Hcq.
             ++ unfold set_prog; rewrite Nat.eqb_refl.
                assert (Hcf0 : flat_map (fun j => pp_cons_chunk_acts rp c (base_g + j) (negb (j =? 0)) (ppt_chunks (pp_tile P c t) j)) (seq 0 (C - 0)) =
                               pp_cons_chunk_acts rp c (base_g + 0) false (ppt_chunks (pp_tile P c t) 0) ++
                               flat_map (fun j => pp_cons_chunk_acts rp c (base_g + j) (negb (j =? 0)) (ppt_chunks (pp_tile P c t) j)) (seq 1 (C - 1))).
                { replace (C - 0) with (S (C - 1)) by lia. cbn [seq flat_map Nat.eqb negb]. reflexivity. }
                rewrite Hcf0. unfold pp_cons_chunk_acts. rewrite <- !app_assoc. reflexivity.
             ++ eapply pp_idle_pc_preserve_other; [unfold st1; cbn [es_roles upd_role]; fold c ci; rewrite (proj2 (Nat.eqb_neq ci c) ltac:(lia)); reflexivity
                  |unfold set_prog; fold c ci; rewrite (proj2 (Nat.eqb_neq ci c) ltac:(lia)); reflexivity | exact Hipc].
      + (* Scalar action in CAWait *)
        cbv zeta in Hpc; fold c t base_g ci in Hpc; cbn [app] in Hpc; rewrite Hpc in Hpc_eq; inversion Hpc_eq; subst a rest; clear Hpc_eq.
        cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha0 Hrest].
        apply (Hact_sc (CAWait pre') Ha0); [intros rg _; unfold reg_in_flight; rewrite Hcq, Hcpr; reflexivity | exact Hgca | exact Hrets|].
        intros st1 _ _ _ _ _ _ H11 _.
        destruct (H11 c) as (_ & Q1 & S1' & P1).
        unfold pp_act_pc_inv; fold c t base_g; repeat (match goal with |- _ /\ _ => split end); try congruence; try assumption;
          try (rewrite Q1; exact Hqr); try (rewrite P1; exact Hpr_ar).
        unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
    - (* 2. CAChkPre ck pre *)
      destruct Hapc_body as (Hck & Hsc & Hcps & Hcpr & Hcq_case & Hpc).
      destruct pre as [|a0 pre'].
      + (* ActMbarTryWait c (pp_mfull s) (Nat.odd q) false *)
        cbv zeta in Hpc; fold c t base_g ci in Hpc; cbn [app] in Hpc; rewrite Hpc in Hpc_eq; inversion Hpc_eq; subst a rest; clear Hpc_eq.
        set (g := base_g + ck) in *. set (s := g mod R) in *. set (q := g / R) in *.
        assert (Hs : s < R) by (unfold s; apply Nat.mod_upper_bound; lia).
        assert (Hqc_q : rev_of R g_c_arr s = q).
        { rewrite Hgca; cbn [pp_act_g_arr]. destruct (Nat.eqb_spec ck 0) as [->|Hcknz].
          - unfold s, q, g; rewrite Nat.add_0_r; apply rev_of_at; lia.
          - assert (Hgpos : 1 <= g) by (unfold g; lia).
            replace (base_g + ck - 1) with (g - 1) by (unfold g; lia).
            assert (Hsn : s <> (g - 1) mod R) by (unfold s; intro E; exact (pp_stage_prev_neq g Hgpos (eq_sym E))).
            pose proof (pp_rev_of_at_other (g - 1) s Hs Hsn) as Hr.
            replace (S (g - 1)) with g in Hr by lia. rewrite <- Hr. unfold s, q; apply rev_of_at; lia. }
        pose proof (Hstages s Hs) as Hs_inv.
        unfold pp_safe_stage_inv in Hs_inv; rewrite Hqc_q in Hs_inv.
        set (qp := rev_of R g_p s) in *.
        destruct Hs_inv as (Hle1 & Hle2 & mbf & mbe & Embf & Embe & Hiaf & Hiae & Hirf & Hire & Hfnf & Hfne &
                            Hivc & Hpe & Hae & Htxe & Hise & Hce & Hpse & Hcvce & Hcase).
        assert (Hwf_a : act_wf st (ActMbarTryWait c (pp_mfull s) (Nat.odd q) false) = true)
          by (apply (pp_act_wf_mbar_op st _ Hnr Hth); simpl; lia).
        assert (Hvis : mbar_visible_to (rs_vc (es_roles st c)) c mbf = true).
        { unfold mbar_visible_to; rewrite Hirf, Hfnf, (proj2 (Nat.eqb_neq c pp_prod) ltac:(unfold pp_prod; lia)); cbn [andb]; unfold vc_happens_after; apply Nat.leb_le; apply Hivc; lia. }
        (* Note: either mb_phase mbf = q (StepBlocked) OR qp = S q /\ mb_phase mbf = S q (Succeeds!) *)
        assert (Hph_cases : (mb_phase mbf = q /\ (0 < q -> exists cvc_f, mb_completed_vcs mbf (q - 1) = Some cvc_f)) \/
                            (qp = S q /\ mb_phase mbf = S q /\ exists cvc_f we, mb_completed_vcs mbf q = Some cvc_f /\ we <= cvc_f pp_env_role /\
                              forall x, In x (ppr_stage_slots rp s) -> sl_writer (es_slots st x) = Some (pp_env_role, we))).
        { destruct (Nat.eqb_spec qp q) as [Heq|Hneq].
          - destruct Hcase as (_&_&Hph&_&_&_&_&_&Hcv&_). left; auto.
          - destruct Hcase as [(Hph&_&_&_&_&_&_&cvc_f&we&Hcf&Hwe&_&Hxall)|(Hph&_&_&_&_&_&Hcv&_)].
            + right; repeat split; [lia | exact Hph |].
              exists cvc_f, we; repeat split; [exact Hcf | exact Hwe | intros x Hx; destruct (Hxall x Hx) as [Hw _]; exact Hw].
            + left; auto. }
        destruct Hph_cases as [[Hphq Hcvq]|(Hqp_sq & Hph_sq & cvc_f & we & Hcf & Hwe & Hxw)].
        * (* Blocked! *)
          split.
          -- eapply pp_trywait_outcome_ok; [exact Hwf_a | exact Embf | exact Hvis | rewrite Hphq; exact Hcvq].
          -- intros st' Hst'; rewrite epoch_step_unfold_wf in Hst' by exact Hwf_a; unfold epoch_step_core in Hst';
               rewrite Embf, Hvis, Hphq, Bool.eqb_reflx in Hst'; discriminate.
        * (* Succeeds! *)
          assert (Hpar_f : Bool.eqb (Nat.odd (mb_phase mbf)) (Nat.odd q) = false).
          { rewrite Hph_sq, Nat.odd_succ, <- Nat.negb_odd. destruct (Nat.odd q); reflexivity. }
          set (vc' := vc_join (rs_vc (es_roles st c)) cvc_f).
          set (st1 := upd_role st c (set_role_vc (es_roles st c) vc')).
          assert (Hstep : epoch_step st (ActMbarTryWait c (pp_mfull s) (Nat.odd q) false) = Some st1).
          { rewrite epoch_step_unfold_wf by exact Hwf_a; unfold epoch_step_core; rewrite Embf, Hvis, Hpar_f, Hph_sq, Hcf; reflexivity. }
          split; [eapply pp_step_outcome_of_step; exact Hstep|].
          intros st' Hst'; rewrite Hstep in Hst'; inversion Hst'; subst st'; clear Hst'.
          assert (Hvc_le : forall q0, rs_vc (es_roles st c) q0 <= vc' q0)
            by (intros q0; unfold vc', vc_join; lia).
          assert (Hcvc_le : forall q0, cvc_f q0 <= vc' q0)
            by (intros q0; unfold vc', vc_join; lia).
          unfold pp_main_inv; repeat (match goal with |- _ /\ _ => split end);
            try (unfold st1; cbn [es_n_roles es_n_slots es_role_threads es_unfenced es_bars es_roles upd_role]; assumption).
          -- intros q0 Hq0; unfold set_prog; destruct (Nat.eqb_spec q0 c); [lia | apply Hge3; exact Hq0].
          -- unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); exact Hpq.
          -- unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); exact Hps.
          -- unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); exact Hpr.
          -- exists turn, ppc, g_c_arr, ret_s; repeat (match goal with |- _ /\ _ => split end); try lia; try assumption.
             ++ eapply (pp_safe_ping_preserve st); [reflexivity| |exact Hping0].
                intros q0 _; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c) as [->|]; [cbn [rs_vc set_role_vc]; apply Hvc_le | lia].
             ++ eapply (pp_safe_ping_preserve st); [reflexivity| |exact Hping1].
                intros q0 _; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c) as [->|]; [cbn [rs_vc set_role_vc]; apply Hvc_le | lia].
             ++ eapply pp_prod_pc_preserve_other; [unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); reflexivity
                  |unfold set_prog, pp_prod; rewrite (proj2 (Nat.eqb_neq 2 c) ltac:(lia)); reflexivity | | exact Hppc].
                intros gp mid Heq; subst ppc; destruct Hppc as (_&_&Hrev0&_); split; [exact Hrev0 | intros; reflexivity].
             ++ intros s' Hs'; eapply (pp_safe_stage_preserve st); [reflexivity | reflexivity | intros; reflexivity | | | | | exact (Hstages s' Hs')].
                ** intros q0 _; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c) as [->|]; [cbn [rs_vc set_role_vc]; apply Hvc_le | lia].
                ** intros q0; unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); lia.
                ** unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_env_role c) ltac:(unfold pp_env_role; lia)); lia.
                ** intros q0 x _ _; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c) as [->|]; [cbn [wgq_of set_role_vc]; reflexivity | reflexivity].
             ++ rewrite (proj2 (Nat.ltb_lt turn (2 * T)) Hturn).
                exists (CAFence ck), ipc.
                split; [exact Hgca | split; [exact Hrets | split; [unfold pp_act_pc_inv; fold c t base_g; repeat (match goal with |- _ /\ _ => split end); try assumption; try reflexivity |]]].
                ** unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_queue set_role_vc]; exact Hqr.
                ** unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_wgmma_pending_regs set_role_vc]; exact Hpr_ar.
                ** unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; exact Hcps.
                ** unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; exact Hcpr.
                ** destruct (ck =? 0); unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; [exact Hcq_case|].
                   destruct Hcq_case as (H1 & H2 & H3 & H4). repeat (match goal with |- _ /\ _ => split end); try assumption.
                   intros x Hx; destruct (H3 x Hx) as [we' [Hw' Hle']]; exists we'; split; [exact Hw'|].
                   unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc]; pose proof (Hvc_le pp_env_role); lia.
                ** exists mbf; split; [exact Embf | exact Hph_sq].
                ** intros x Hx; exists we; split; [apply Hxw; exact Hx|].
                   unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc set_role_vc].
                   pose proof (Hcvc_le pp_env_role); lia.
                ** unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
                ** eapply pp_idle_pc_preserve_other; [unfold st1; cbn [es_roles upd_role]; fold c ci; rewrite (proj2 (Nat.eqb_neq ci c) ltac:(lia)); reflexivity
                     |unfold set_prog; fold c ci; rewrite (proj2 (Nat.eqb_neq ci c) ltac:(lia)); reflexivity | exact Hipc].
      + (* Scalar action in CAChkPre *)
        cbv zeta in Hpc; fold c t base_g ci in Hpc; cbn [app] in Hpc; rewrite Hpc in Hpc_eq; inversion Hpc_eq; subst a rest; clear Hpc_eq.
        cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha0 Hrest].
        assert (Ha_sc : is_sc_r c a0 = true)
          by (destruct (ck =? 0); [exact Ha0 | apply pp_is_scx_imp_sc; exact Ha0]).
        assert (Ha_nif : forall rg, a0 = ActScalarRegRead c rg \/ a0 = ActScalarRegWrite c rg -> reg_in_flight (es_roles st c) rg = false).
        { destruct (ck =? 0); [intros rg _; unfold reg_in_flight; rewrite Hcq_case, Hcpr; reflexivity | apply Hscx_nif; exact Ha0]. }
        apply (Hact_sc (CAChkPre ck pre') Ha_sc Ha_nif Hgca Hrets).
        intros st1 _ _ _ Hsl Hmb _ H11 _.
        destruct (H11 c) as (V1 & Q1 & S1' & P1).
        unfold pp_act_pc_inv; fold c t base_g; repeat (match goal with |- _ /\ _ => split end); try congruence; try assumption;
          try (rewrite Q1; exact Hqr); try (rewrite P1; exact Hpr_ar).
        * destruct (ck =? 0); [congruence|].
          destruct Hcq_case as (H1 & [mbfp [Em Hph]] & H3 & H4).
          repeat split; try assumption; [exists mbfp; rewrite Hmb; split; assumption | intros x Hx; rewrite Hsl, V1; apply H3; exact Hx | rewrite Q1; exact H4].
        * unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
    - (* 3. CAFence ck *)
      destruct Hapc_body as (Hck & Hcps & Hcpr & Hcq_case & Hrevs & Hmbfs & Hhbs & Hpc).
      cbn [app] in Hpc; rewrite Hpc in Hpc_eq; inversion Hpc_eq; subst a rest; clear Hpc_eq.
      assert (Hwf_a : act_wf st (ActWgmmaFence c) = true).
      { apply (act_wf_of_layout st _ 3 pp_threads Hnr Hth pp_layout_ok).
        cbn [act_shape_ok]; unfold role_ok; rewrite Hnr, (proj2 (Nat.ltb_lt c 3) ltac:(lia)), (pp_role_wg_ok st c Hnr Hth ltac:(lia)); reflexivity. }
      set (rs := es_roles st c).
      set (rs1 := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs)
                    (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs) [] (rs_bulk_queue rs) (rs_bulk_pending rs)).
      set (st1 := upd_role st c rs1).
      assert (Hstep : epoch_step st (ActWgmmaFence c) = Some st1)
        by (rewrite epoch_step_unfold_wf by exact Hwf_a; reflexivity).
      split; [eapply pp_step_outcome_of_step; exact Hstep|].
      intros st' Hst'; rewrite Hstep in Hst'; inversion Hst'; subst st'; clear Hst'.
      unfold pp_main_inv; repeat (match goal with |- _ /\ _ => split end);
        try (unfold st1; cbn [es_n_roles es_n_slots es_role_threads es_unfenced es_bars es_roles upd_role]; assumption).
      + intros q0 Hq0; unfold set_prog; destruct (Nat.eqb_spec q0 c); [lia | apply Hge3; exact Hq0].
      + unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); exact Hpq.
      + unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); exact Hps.
      + unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); exact Hpr.
      + exists turn, ppc, g_c_arr, ret_s; repeat (match goal with |- _ /\ _ => split end); try lia; try assumption.
        * eapply (pp_safe_ping_preserve st); [reflexivity | intros q0 _; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c) as [->|]; [reflexivity | lia] | exact Hping0].
        * eapply (pp_safe_ping_preserve st); [reflexivity | intros q0 _; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c) as [->|]; [reflexivity | lia] | exact Hping1].
        * eapply pp_prod_pc_preserve_other; [unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); reflexivity
            |unfold set_prog, pp_prod; rewrite (proj2 (Nat.eqb_neq 2 c) ltac:(lia)); reflexivity | | exact Hppc].
          intros gp mid Heq; subst ppc; destruct Hppc as (_&_&Hrev0&_); split; [exact Hrev0 | intros; reflexivity].
        * intros s' Hs'; eapply (pp_safe_stage_preserve st); [reflexivity | reflexivity | intros; reflexivity | | | | | exact (Hstages s' Hs')].
          -- intros q0 _; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c) as [->|]; [reflexivity | lia].
          -- intros q0; unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); lia.
          -- unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_env_role c) ltac:(unfold pp_env_role; lia)); lia.
          -- intros q0 x _ _; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c) as [->|]; [unfold wgq_of, rs1; reflexivity | reflexivity].
        * rewrite (proj2 (Nat.ltb_lt turn (2 * T)) Hturn).
          exists (CAIss ck (ppc_c_iss (ppt_chunks (pp_tile P c t) ck))), ipc.
          split; [exact Hgca | split; [exact Hrets | split; [unfold pp_act_pc_inv; fold c t base_g; repeat (match goal with |- _ /\ _ => split end); try assumption; try reflexivity |]]].
          -- unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; exact Hqr.
          -- unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; exact Hpr_ar.
          -- destruct (Htl_ok c t Hc2 HtT) as (_ & _ & Hch).
             destruct (Hch ck Hck) as (_ & Hiss & _).
             replace ((2 * t + c) * pp_chunks P) with base_g in Hiss by (unfold base_g, C, t, c; pose proof (Nat.div_mod turn 2 ltac:(lia)); lia). exact Hiss.
          -- intros rg Hin; unfold st1 in Hin; cbn [es_roles upd_role rs_wgmma_touched_regs rs1] in Hin; rewrite Nat.eqb_refl in Hin; destruct Hin.
          -- intros x Hin; unfold st1 in Hin; cbn [es_roles upd_role] in Hin; rewrite Nat.eqb_refl in Hin; unfold rs1, rs in Hin; cbn [rs_wgmma_pending_smem] in Hin; rewrite Hcps in Hin; destruct Hin.
          -- destruct (ck =? 0); [unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; exact Hcq_case|].
             destruct Hcq_case as (H1 & H2 & H3 & H4); repeat (match goal with |- _ /\ _ => split end); try assumption.
             ++ intros x Hx; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; exact (H3 x Hx).
             ++ unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; exact H4.
          -- intros x Hx; unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; exact (Hhbs x Hx).
          -- unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
          -- eapply pp_idle_pc_preserve_other; [unfold st1; cbn [es_roles upd_role]; fold c ci; rewrite (proj2 (Nat.eqb_neq ci c) ltac:(lia)); reflexivity
               |unfold set_prog; fold c ci; rewrite (proj2 (Nat.eqb_neq ci c) ltac:(lia)); reflexivity | exact Hipc].
    - (* 4. CAIss ck iss *)
      destruct Hapc_body as (Hck & Hiss & Htr & Hps_in & Hcq_case & Hrevs & Hmbfs & Hhbs & Hpc).
      set (g := base_g + ck) in *. set (s := g mod R) in *. set (q := g / R) in *.
      destruct iss as [|a0 iss'].
      + (* ActWgmmaCommit c *)
        cbv zeta in Hpc; fold c t base_g ci in Hpc; cbn [app] in Hpc; rewrite Hpc in Hpc_eq; inversion Hpc_eq; subst a rest; clear Hpc_eq.
        assert (Hwf_a : act_wf st (ActWgmmaCommit c) = true).
        { apply (act_wf_of_layout st _ 3 pp_threads Hnr Hth pp_layout_ok).
          cbn [act_shape_ok]; unfold role_ok; rewrite Hnr, (proj2 (Nat.ltb_lt c 3) ltac:(lia)), (pp_role_wg_ok st c Hnr Hth ltac:(lia)); reflexivity. }
        set (rs := es_roles st c).
        set (grp := mk_wgmma_group (rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs)).
        set (rs1 := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs ++ [grp])
                      [] [] (rs_wgmma_touched_regs rs) (rs_bulk_queue rs) (rs_bulk_pending rs)).
        set (st1 := upd_role st c rs1).
        assert (Hstep : epoch_step st (ActWgmmaCommit c) = Some st1)
          by (rewrite epoch_step_unfold_wf by exact Hwf_a; reflexivity).
        split; [eapply pp_step_outcome_of_step; exact Hstep|].
        intros st' Hst'; rewrite Hstep in Hst'; inversion Hst'; subst st'; clear Hst'.
        assert (Hocc_eq : forall r0 x, occ (wgq_of (es_roles st1 r0)) x = occ (wgq_of (es_roles st r0)) x).
        { intros r0 x; unfold st1; cbn [es_roles upd_role].
          destruct (Nat.eqb_spec r0 c) as [->|]; [|reflexivity].
          unfold wgq_of, rs1, grp, rs; cbn [rs_wgmma_queue rs_wgmma_pending_smem wg_smem_slots].
          rewrite map_app, concat_app; cbn [map concat wg_smem_slots]; rewrite !app_nil_r; reflexivity. }
        assert (Hqr1 : forall grp0, In grp0 (rs_wgmma_queue (es_roles st1 c)) -> forall rg, In rg (wg_regs grp0) -> In rg AR).
        { intros grp0 Hin rg Hrg; unfold st1 in Hin; cbn [es_roles upd_role rs_wgmma_queue rs1] in Hin; rewrite Nat.eqb_refl in Hin.
          apply in_app_iff in Hin as [Hin|[<-|[]]]; [exact (Hqr grp0 Hin rg Hrg) | exact (Hpr_ar rg Hrg)]. }
        assert (Hq1 : if ck =? 0 then exists grp_c, rs_wgmma_queue (es_roles st1 c) = [grp_c] /\
                        (forall x, In x (wg_smem_slots grp_c) -> In x (ppr_stage_slots rp s))
                      else rev_of R g_p ((g - 1) mod R) = S ((g - 1) / R) /\
                        (exists mbf_p, es_mbars st1 (pp_mfull ((g - 1) mod R)) = Some mbf_p /\ mb_phase mbf_p = S ((g - 1) / R)) /\
                        pp_stage_writer_hb st1 c ((g - 1) mod R) /\
                        exists grp_p grp_c, rs_wgmma_queue (es_roles st1 c) = [grp_p; grp_c] /\
                          (forall x, In x (wg_smem_slots grp_p) -> In x (ppr_stage_slots rp ((g - 1) mod R))) /\
                          (forall x, In x (wg_smem_slots grp_c) -> In x (ppr_stage_slots rp s))).
        { unfold st1; cbn [es_roles es_mbars es_slots upd_role]; rewrite Nat.eqb_refl; unfold rs1, rs; cbn [rs_wgmma_queue].
          destruct (ck =? 0).
          - rewrite Hcq_case; exists grp; split; [reflexivity | exact Hps_in].
          - destruct Hcq_case as (H1 & H2 & H3 & [grp_p [Hqp Hgps]]).
            repeat (match goal with |- _ /\ _ => split end); try assumption.
            + intros x Hx; unfold st1; cbn [es_roles es_slots upd_role]; rewrite Nat.eqb_refl; exact (H3 x Hx).
            + exists grp_p, grp; repeat (match goal with |- _ /\ _ => split end); [rewrite Hqp; reflexivity | exact Hgps | exact Hps_in]. }
        destruct (pp_act_after_mid st1 (set_prog p c (ppc_c_mid (ppt_chunks (pp_tile P c t) ck) ++
                    (if negb (ck =? 0) then [ActWgmmaWait c 1; ActMbarArrive c (pp_mempty R ((g - 1) mod R)) 1 false] else []) ++
                    flat_map (fun j => pp_cons_chunk_acts rp c (base_g + j) (negb (j =? 0)) (ppt_chunks (pp_tile P c t) j)) (seq (S ck) (C - S ck)) ++
                    [ActWgmmaWait c 0; ActMbarArrive c (pp_mempty R ((base_g + C - 1) mod R)) 1 false; ActMbarArrive c (pp_ping_of c) 1 false] ++
                    ppt_epi (pp_tile P c t) ++ pp_cons_tiles_from c (S t) ++ pp_role_tail rp P c))
                    turn g_p ck (ppc_c_mid (ppt_chunks (pp_tile P c t) ck)) Hturn Hck)
          as [apc' (_ & Hgca' & Hrets' & Hapc')];
          try exact Hqr1; try exact Hq1; try exact Hrevs; try exact Hmbfs.
        * destruct (Htl_ok c t Hc2 HtT) as (_ & _ & Hch). destruct (Hch ck Hck) as (_&_&Hmid); exact Hmid.
        * unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity.
        * unfold st1; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity.
        * intros x Hx; unfold st1; cbn [es_roles es_slots upd_role]; rewrite Nat.eqb_refl; exact (Hhbs x Hx).
        * unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
        * unfold pp_main_inv; repeat (match goal with |- _ /\ _ => split end);
            try (unfold st1; cbn [es_n_roles es_n_slots es_role_threads es_unfenced es_bars es_roles upd_role]; assumption).
          -- intros q0 Hq0; unfold set_prog; destruct (Nat.eqb_spec q0 c); [lia | apply Hge3; exact Hq0].
          -- unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); exact Hpq.
          -- unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); exact Hps.
          -- unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); exact Hpr.
          -- exists turn, ppc, g_c_arr, ret_s; repeat (match goal with |- _ /\ _ => split end); try lia; try assumption.
             ++ eapply (pp_safe_ping_preserve st); [reflexivity | intros q0 _; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c) as [->|]; [reflexivity | lia] | exact Hping0].
             ++ eapply (pp_safe_ping_preserve st); [reflexivity | intros q0 _; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c) as [->|]; [reflexivity | lia] | exact Hping1].
             ++ eapply pp_prod_pc_preserve_other; [unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); reflexivity
                  |unfold set_prog, pp_prod; rewrite (proj2 (Nat.eqb_neq 2 c) ltac:(lia)); reflexivity | | exact Hppc].
                intros gp mid Heq; subst ppc; destruct Hppc as (_&_&Hrev0&_); split; [exact Hrev0 | intros; reflexivity].
             ++ intros s' Hs'; eapply (pp_safe_stage_preserve st); [reflexivity | reflexivity | intros; reflexivity | | | | | exact (Hstages s' Hs')].
                ** intros q0 _; unfold st1; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c) as [->|]; [reflexivity | lia].
                ** intros q0; unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); lia.
                ** unfold st1; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_env_role c) ltac:(unfold pp_env_role; lia)); lia.
                ** intros q0 x _ _; apply Hocc_eq.
             ++ rewrite (proj2 (Nat.ltb_lt turn (2 * T)) Hturn).
                exists apc', ipc; repeat (match goal with |- _ /\ _ => split end); [rewrite Hgca, Hgca'; reflexivity | rewrite Hrets, Hrets'; reflexivity | exact Hapc'|].
                eapply pp_idle_pc_preserve_other; [unfold st1; cbn [es_roles upd_role]; fold c ci; rewrite (proj2 (Nat.eqb_neq ci c) ltac:(lia)); reflexivity
                  |unfold set_prog; fold c ci; rewrite (proj2 (Nat.eqb_neq ci c) ltac:(lia)); reflexivity | exact Hipc].
      + (* Element a0 of iss: either ActWgmmaIssue c smem regs OR is_scx_r AR c a0 *)
        cbv zeta in Hpc; fold c t base_g ci in Hpc; cbn [app] in Hpc; rewrite Hpc in Hpc_eq; inversion Hpc_eq; subst a rest; clear Hpc_eq.
        cbn [forallb] in Hiss; apply andb_prop in Hiss as [Ha0 Hrest].
        destruct a0 as [| |q0 rg|q0 rg| | | | | | |q0 smem regs| | | | | | | | | | | | | | | |];
          try (unfold pp_is_iss_r in Ha0; cbn [is_iss_r is_scx_r] in Ha0; discriminate Ha0).
        * (* Scalar read *)
          unfold pp_is_iss_r in Ha0; cbn [is_iss_r] in Ha0; rewrite orb_false_r in Ha0; fold AR in Ha0.
          assert (Ha_sc : is_sc_r c (ActScalarRegRead q0 rg) = true) by (apply pp_is_scx_imp_sc; exact Ha0).
          apply (Hact_sc (CAIss ck iss') Ha_sc (Hscx_nif Ha0) Hgca Hrets).
          intros st1 _ _ _ Hsl Hmb _ H11 H12.
          destruct (H11 c) as (V1 & Q1 & S1' & P1).
          unfold pp_act_pc_inv; fold c t base_g; repeat (match goal with |- _ /\ _ => split end); try congruence; try assumption;
            try (rewrite Q1; exact Hqr); try (rewrite P1; exact Hpr_ar); try (rewrite S1'; exact Hps_in).
          -- intros rg0 Hrg0; destruct (H12 rg0 Hrg0) as [H0|Habs]; [exact (Htr rg0 H0) | discriminate Habs].
          -- destruct (ck =? 0); [congruence|].
             destruct Hcq_case as (H1 & [mbfp [Em Hph]] & H3 & H4).
             repeat split; try assumption; [exists mbfp; rewrite Hmb; split; assumption | intros x Hx; rewrite Hsl, V1; apply H3; exact Hx | rewrite Q1; exact H4].
          -- destruct Hmbfs as [mbf [Em Hph]]; exists mbf; rewrite Hmb; split; assumption.
          -- intros x Hx; rewrite Hsl, V1; exact (Hhbs x Hx).
          -- unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
        * (* Scalar write *)
          unfold pp_is_iss_r in Ha0; cbn [is_iss_r] in Ha0; rewrite orb_false_r in Ha0; fold AR in Ha0.
          assert (Ha_sc : is_sc_r c (ActScalarRegWrite q0 rg) = true) by (apply pp_is_scx_imp_sc; exact Ha0).
          assert (Hrg_nin : ~ In rg AR).
          { cbn [is_scx_r] in Ha0; apply andb_prop in Ha0 as [_ Hnin]; apply negb_true_iff in Hnin.
            intro Hin; apply nat_in_list_true_iff in Hin; congruence. }
          apply (Hact_sc (CAIss ck iss') Ha_sc (Hscx_nif Ha0) Hgca Hrets).
          intros st1 _ _ _ Hsl Hmb _ H11 H12.
          destruct (H11 c) as (V1 & Q1 & S1' & P1).
          unfold pp_act_pc_inv; fold c t base_g; repeat (match goal with |- _ /\ _ => split end); try congruence; try assumption;
            try (rewrite Q1; exact Hqr); try (rewrite P1; exact Hpr_ar); try (rewrite S1'; exact Hps_in).
          -- intros rg0 Hrg0; destruct (H12 rg0 Hrg0) as [H0|Heq]; [exact (Htr rg0 H0) | inversion Heq; subst; exact Hrg_nin].
          -- destruct (ck =? 0); [congruence|].
             destruct Hcq_case as (H1 & [mbfp [Em Hph]] & H3 & H4).
             repeat split; try assumption; [exists mbfp; rewrite Hmb; split; assumption | intros x Hx; rewrite Hsl, V1; apply H3; exact Hx | rewrite Q1; exact H4].
          -- destruct Hmbfs as [mbf [Em Hph]]; exists mbf; rewrite Hmb; split; assumption.
          -- intros x Hx; rewrite Hsl, V1; exact (Hhbs x Hx).
          -- unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
        * (* ActWgmmaIssue q0 smem regs *)
          unfold pp_is_iss_r in Ha0; cbn [is_iss_r is_scx_r orb pp_as_pc_rp pcr_stage_slots pcr_AR] in Ha0; fold AR in Ha0. repeat rewrite andb_true_iff in Ha0.
          destruct Ha0 as [[[[Hq0 _] _] Hsmem_in] Hregs_ar].
          apply Nat.eqb_eq in Hq0; subst q0.
          assert (Hs : s < R) by (unfold s; apply Nat.mod_upper_bound; lia).
          assert (Hsmem_sub : forall x, In x smem -> In x (ppr_stage_slots rp s)).
          { intros x Hx; rewrite forallb_forall in Hsmem_in; apply nat_in_list_true_iff; exact (Hsmem_in x Hx). }
          assert (Hregs_sub : forall rg, In rg regs -> In rg AR).
          { intros rg Hrg; rewrite forallb_forall in Hregs_ar; apply nat_in_list_true_iff; exact (Hregs_ar rg Hrg). }
          assert (Hwf_a : act_wf st (ActWgmmaIssue c smem regs) = true).
          { apply (act_wf_of_layout st _ 3 pp_threads Hnr Hth pp_layout_ok).
            cbn [act_shape_ok]; unfold role_ok; rewrite Hnr, (proj2 (Nat.ltb_lt c 3) ltac:(lia)), (pp_role_wg_ok st c Hnr Hth ltac:(lia)).
            cbn [andb]; apply forallb_forall; intros x Hx; unfold slot_ok; rewrite Hns; apply Nat.ltb_lt; apply (Hbound_s s x Hs (Hsmem_sub x Hx)). }
          pose proof (Hstages s Hs) as Hs_inv.
          destruct Hmbfs as [mbf [Embf Hph_sq]].
          assert (Hqc_q : rev_of R g_c_arr s = q).
          { rewrite Hgca; cbn [pp_act_g_arr]. destruct (Nat.eqb_spec ck 0) as [->|Hcknz].
            - unfold s, q, g; rewrite Nat.add_0_r; apply rev_of_at; lia.
            - assert (Hgpos : 1 <= g) by (unfold g; lia).
              replace (base_g + ck - 1) with (g - 1) by (unfold g; lia).
              assert (Hsn : s <> (g - 1) mod R) by (unfold s; intro E; exact (pp_stage_prev_neq g Hgpos (eq_sym E))).
              pose proof (pp_rev_of_at_other (g - 1) s Hs Hsn) as Hr.
              replace (S (g - 1)) with g in Hr by lia. rewrite <- Hr. unfold s, q; apply rev_of_at; lia. }
          (* Extract stage s properties (must be TMA completed!) *)
          assert (Hstage_s : forall x, In x (ppr_stage_slots rp s) ->
            sl_proxy (es_slots st x) = VisBoth /\
            owner_eq_wgmma pcrp st x (sl_owner (es_slots st x)) /\
            (exists we, sl_writer (es_slots st x) = Some (pp_env_role, we) /\ we <= rs_vc (es_roles st c) pp_env_role)).
          { intros x Hx.
            unfold pp_safe_stage_inv in Hs_inv; rewrite Hrevs, Hqc_q in Hs_inv.
            destruct Hs_inv as (Hl1 & Hl2 & mbf' & mbe' & Embf' & _&_&_&_&_&_&_&_&_&_&_&_&_&_&_& Hcase).
            rewrite Embf in Embf'; inversion Embf'; subst mbf'.
            rewrite (proj2 (Nat.eqb_neq (S q) q) ltac:(lia)) in Hcase.
            destruct Hcase as [(_&_&_&_&_&_&_&cvc_f&we&_&_&_&Hxall)|(Hph'&_)]; [|lia].
            destruct (Hxall x Hx) as (_ & Hp & Ho & _).
            repeat split; [exact Hp | exact Ho | exact (Hhbs x Hx)]. }
          assert (Hsmem_ok : forallb (fun x =>
            let sl := es_slots st x in
            proxy_async_ok (sl_proxy sl) && slot_owner_allows_wgmma (sl_owner sl) && slot_has_visible_writer (rs_vc (es_roles st c)) sl) smem = true).
          { apply forallb_forall; intros x Hx.
            destruct (Hstage_s x (Hsmem_sub x Hx)) as (Hp & Ho & [we [Hwr Hle]]).
            unfold proxy_async_ok, slot_owner_allows_wgmma, slot_has_visible_writer, vc_happens_after.
            rewrite Hp, Hwr, (proj2 (Nat.leb_le we _) Hle).
            unfold owner_eq_wgmma in Ho; destruct (sl_owner (es_slots st x)); try contradiction; reflexivity. }
          assert (Hregs_ok : forallb (fun rg => negb (nat_in_list rg (rs_wgmma_touched_regs (es_roles st c)))) regs = true).
          { apply forallb_forall; intros rg Hrg; apply negb_true_iff, nat_in_list_false_iff; intro Hin.
            exact (Htr rg Hin (Hregs_sub rg Hrg)). }
          set (rs := es_roles st c).
          set (rs1 := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs)
                        (smem ++ rs_wgmma_pending_smem rs) (regs ++ rs_wgmma_pending_regs rs)
                        (rs_wgmma_touched_regs rs) (rs_bulk_queue rs) (rs_bulk_pending rs)).
          set (st1_base := upd_role st c rs1).
          set (st1 := fold_left (fun acc x => let sl := es_slots acc x in
                        upd_slot acc x (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl))))
                        smem st1_base).
          assert (Hstep : epoch_step st (ActWgmmaIssue c smem regs) = Some st1).
          { rewrite epoch_step_unfold_wf by exact Hwf_a; unfold epoch_step_core.
            cbv zeta in Hsmem_ok |- *; rewrite Hregs_ok, Hsmem_ok; reflexivity. }
          split; [eapply pp_step_outcome_of_step; exact Hstep|].
          intros st' Hst'; rewrite Hstep in Hst'; inversion Hst'; subst st'; clear Hst'.
          destruct (fold_left_mbars slot_id
            (fun acc x => let sl := es_slots acc x in
              upd_slot acc x (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl))))
            smem st1_base) as (Mb1 & Mbi1 & N1 & Ns1 & Th1 & Ro1 & Br1 & Uf1);
            [intros acc x; repeat split; reflexivity|].
          fold st1 in Mb1, N1, Ns1, Th1, Ro1, Br1, Uf1.
          unfold st1_base in Mb1, N1, Ns1, Th1, Br1, Uf1;
            cbn [es_mbars es_n_roles es_n_slots es_role_threads es_bars es_unfenced upd_role] in Mb1, N1, Ns1, Th1, Br1, Uf1.
          set (rs_aux := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs)
                           (smem ++ rs_wgmma_pending_smem rs) (rs_wgmma_pending_regs rs)
                           (rs_wgmma_touched_regs rs) (rs_bulk_queue rs) (rs_bulk_pending rs)).
          set (st1_aux := fold_left (fun acc x => let sl := es_slots acc x in
                            upd_slot acc x (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl))))
                            smem (upd_role st c rs_aux)).
          destruct (fold_wgmma_add pcrp smem c st ltac:(cbn; exact Hc2) (fun x Hx => proj1 (proj2 (Hstage_s x (Hsmem_sub x Hx)))) (fun _ _ H => H) rs_aux st1_aux eq_refl eq_refl) as [Hown_aux Hsl_aux].
          assert (Hsl_eq_aux : es_slots st1 = es_slots st1_aux).
          { assert (Hf : forall l a b, es_slots a = es_slots b ->
              es_slots (fold_left (fun acc x => let sl := es_slots acc x in
                upd_slot acc x (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl)))) l a) =
              es_slots (fold_left (fun acc x => let sl := es_slots acc x in
                upd_slot acc x (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl)))) l b)).
            { clear; induction l as [|z l IH]; intros a b E; [exact E | cbn; apply IH; cbn; rewrite E; reflexivity]. }
            apply Hf; reflexivity. }
          assert (Hown1 : forall x, owner_eq_wgmma pcrp st x (sl_owner (es_slots st x)) -> owner_eq_wgmma pcrp st1 x (sl_owner (es_slots st1 x))).
          { intros x Hx. rewrite Hsl_eq_aux. eapply owner_eq_wgmma_ext; [|apply Hown_aux; exact Hx].
            intros q0 _.
            assert (Hrf : forall l stx, es_roles (fold_left (fun acc y => let sl := es_slots acc y in
              upd_slot acc y (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner c (sl_owner sl)))) l stx) = es_roles stx).
            { clear; induction l as [|z l IH]; intros stx; [reflexivity | cbn; rewrite IH; reflexivity]. }
            unfold st1, st1_aux; rewrite !Hrf; unfold st1_base; cbn [es_roles upd_role].
            destruct (Nat.eqb_spec q0 c); [unfold wgq_of, rs1, rs_aux; reflexivity | reflexivity]. }
          assert (Hsl1_meta : forall x, sl_writer (es_slots st1 x) = sl_writer (es_slots st x) /\
                                        sl_readers (es_slots st1 x) = sl_readers (es_slots st x) /\
                                        sl_proxy (es_slots st1 x) = sl_proxy (es_slots st x)).
          { intros x; rewrite Hsl_eq_aux; exact (Hsl_aux x). }
          assert (Hsl1_out : forall s' x, s' < R -> s' <> s -> In x (ppr_stage_slots rp s') -> es_slots st1 x = es_slots st x).
          { intros s' x Hs' Hneq' Hx. unfold st1; transitivity (es_slots st1_base x); [|reflexivity].
            apply fold_left_slots_other with (P := fun z => In z (ppr_stage_slots rp s')); [|exact Hx].
            intros acc y Hy Hz; assert (Hne : x <> y) by (intro E; subst y; exact (Hdisj_s s s' x Hs Hs' ltac:(lia) (Hsmem_sub x Hy) Hz));
              cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq x y) Hne); reflexivity. }
          assert (Hocc_other : forall s' r0 x, s' < R -> s' <> s -> r0 < 2 -> In x (ppr_stage_slots rp s') ->
            occ (wgq_of (es_roles st1 r0)) x = occ (wgq_of (es_roles st r0)) x).
          { intros s' r0 x Hs' Hneq' Hr0 Hx. rewrite Ro1; unfold st1_base; cbn [es_roles upd_role].
            destruct (Nat.eqb_spec r0 c) as [->|]; [|reflexivity].
            unfold wgq_of, rs1, rs; cbn [rs_wgmma_queue rs_wgmma_pending_smem]; rewrite !occ_app.
            assert (Hnin : ~ In x smem) by (intro Hin; exact (Hdisj_s s s' x Hs Hs' ltac:(lia) (Hsmem_sub x Hin) Hx)).
            pose proof (occ_zero_notin smem x Hnin); unfold occ in *; lia. }
          unfold pp_main_inv; repeat (match goal with |- _ /\ _ => split end); try congruence; try assumption.
          -- intros q0 Hq0; unfold set_prog; destruct (Nat.eqb_spec q0 c); [lia | apply Hge3; exact Hq0].
          -- rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); exact Hpq.
          -- rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); exact Hps.
          -- rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); exact Hpr.
          -- exists turn, ppc, g_c_arr, ret_s; repeat (match goal with |- _ /\ _ => split end); try lia; try assumption.
             ++ eapply pp_safe_ping_preserve; [rewrite Mb1; reflexivity | intros q0 _; rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c) as [->|]; [reflexivity | lia] | exact Hping0].
             ++ eapply pp_safe_ping_preserve; [rewrite Mb1; reflexivity | intros q0 _; rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c) as [->|]; [reflexivity | lia] | exact Hping1].
             ++ intros m0 H1 H2 H3; rewrite Mb1; apply Hmb_none; assumption.
             ++ eapply pp_prod_pc_preserve_other;
                  [rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); reflexivity
                  |unfold set_prog, pp_prod; rewrite (proj2 (Nat.eqb_neq 2 c) ltac:(lia)); reflexivity | | exact Hppc].
                intros gp mid Heq; subst ppc.
                assert (Hs_neq_gp : gp mod R <> s).
                { intro Heq_gp; destruct Hppc as (_&_&Hrev0&_). rewrite Heq_gp in Hrev0.
                  cbn [pp_prod_g_end] in Hrevs. rewrite <- Heq_gp, rev_of_at in Hrevs by lia.
                  pose proof (Hstages s Hs) as Hs'. unfold pp_safe_stage_inv in Hs'; cbn [pp_prod_g_end] in Hs'.
                  rewrite <- Heq_gp, rev_of_at, Heq_gp, Hrev0, Nat.eqb_refl in Hs' by lia.
                  destruct Hs' as (_&_&mbf'&_&Em'&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&(_&_&Hph'&_)).
                  rewrite Embf in Em'; inversion Em'; subst mbf'. lia. }
                destruct Hppc as (_&_&Hrev0&_).
                split; [exact Hrev0 | intros x Hx; apply (Hsl1_out (gp mod R) x ltac:(apply Nat.mod_upper_bound; lia) Hs_neq_gp Hx)].
             ++ intros s' Hs'. destruct (Nat.eqb_spec s' s) as [->|Hneq'].
                ** (* Stage s: still TMA-completed, owner_eq_wgmma updated via Hadd! *)
                   pose proof (Hstages s Hs) as Hs_cur. unfold pp_safe_stage_inv in Hs_cur |- *.
                   fold g_p; rewrite Hrevs, Hqc_q in Hs_cur |- *.
                   destruct Hs_cur as (Hl1 & Hl2 & mbf' & mbe' & Embf' & Embe' & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & Hcase).
                   rewrite Embf in Embf'; inversion Embf'; subst mbf'.
                   rewrite (proj2 (Nat.eqb_neq (S q) q) ltac:(lia)) in Hcase |- *.
                   destruct Hcase as [(Hph' & B1 & B2 & B3 & B4 & B5 & B6 & cvc_f & we & Hcf & Hwe & Hwenv & Hxall)|(Hph' & _)]; [|lia].
                   split; [exact Hl1 | split; [exact Hl2|]].
                   exists mbf, mbe'; rewrite Mb1, Embf, Embe'.
                   repeat (match goal with |- _ /\ _ => split end); try assumption; try reflexivity.
                   --- intros q0 Hq0; rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c) as [->|]; [apply A7; exact Hq0 | apply A7; exact Hq0].
                   --- intros Hqc; destruct (A14 Hqc) as [cvc_e [He _]]; exists cvc_e; split; [exact He | lia].
                   --- left; repeat (match goal with |- _ /\ _ => split end); try assumption.
                       exists cvc_f, we; split; [exact Hcf | split; [exact Hwe | split; [rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_env_role c) ltac:(unfold pp_env_role; lia)); exact Hwenv|]]].
                       intros x Hx; destruct (Hxall x Hx) as (Hw & Hp & Ho & Hrd).
                       destruct (Hsl1_meta x) as (Mw & Mr & Mp).
                       repeat split; [congruence | congruence | apply Hown1; exact Ho | intros Hnr'; rewrite Mr; apply Hrd; exact Hnr'].
                ** eapply pp_safe_stage_preserve; [rewrite Mb1; reflexivity | rewrite Mb1; reflexivity | intros x Hx; apply (Hsl1_out s' x Hs' Hneq' Hx)
                     | intros q0 _; rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c) as [->|]; [reflexivity | lia]
                     | intros q0; rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); lia
                     | rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_env_role c) ltac:(unfold pp_env_role; lia)); lia
                     | intros q0 x Hq0 Hx; apply (Hocc_other s' q0 x Hs' Hneq' Hq0 Hx)
                     | exact (Hstages s' Hs')].
             ++ rewrite (proj2 (Nat.ltb_lt turn (2 * T)) Hturn).
                exists (CAIss ck iss'), ipc.
                split; [exact Hgca | split; [exact Hrets | split; [unfold pp_act_pc_inv; fold c t base_g; repeat (match goal with |- _ /\ _ => split end); try assumption; try reflexivity |]]].
                ** rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; exact Hqr.
                ** intros rg Hrg; rewrite Ro1 in Hrg; unfold st1_base in Hrg; cbn [es_roles upd_role] in Hrg;
                     rewrite Nat.eqb_refl in Hrg; unfold rs1, rs in Hrg; cbn [rs_wgmma_pending_regs] in Hrg;
                     apply in_app_iff in Hrg as [H1|H2]; [apply Hregs_sub; exact H1 | apply Hpr_ar; exact H2].
                ** rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; exact Htr.
                ** intros x Hx; rewrite Ro1 in Hx; unfold st1_base in Hx; cbn [es_roles upd_role] in Hx;
                     rewrite Nat.eqb_refl in Hx; unfold rs1, rs in Hx; cbn [rs_wgmma_pending_smem] in Hx;
                     apply in_app_iff in Hx as [H1|H2]; [apply Hsmem_sub; exact H1 | apply Hps_in; exact H2].
                ** destruct (ck =? 0); [rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; exact Hcq_case|].
                   destruct Hcq_case as (H1 & [mbfp [Em Hph]] & H3 & H4).
                   repeat (match goal with |- _ /\ _ => split end); try assumption; [exists mbfp; rewrite Mb1; split; assumption | | rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; exact H4].
                   intros x Hx; rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite Nat.eqb_refl;
                     destruct (Hsl1_meta x) as [Mw _]; rewrite Mw; exact (H3 x Hx).
                ** exists mbf; rewrite Mb1; split; assumption.
                ** intros x Hx; rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite Nat.eqb_refl;
                     destruct (Hsl1_meta x) as [Mw _]; rewrite Mw; exact (Hhbs x Hx).
                ** unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
                ** eapply pp_idle_pc_preserve_other; [rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; fold c ci; rewrite (proj2 (Nat.eqb_neq ci c) ltac:(lia)); reflexivity
                     |unfold set_prog; fold c ci; rewrite (proj2 (Nat.eqb_neq ci c) ltac:(lia)); reflexivity | exact Hipc].
    - (* 5. CAMid ck mid *)
      destruct Hapc_body as (Hck & Hne_mid & Hsc & Hcps & Hcpr & Hcq_case & Hrevs & Hmbfs & Hhbs & Hpc).
      destruct mid as [|a0 mid']; [contradiction|].
      cbn [app] in Hpc; rewrite Hpc in Hpc_eq; inversion Hpc_eq; subst a rest; clear Hpc_eq.
      cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha0 Hrest].
      assert (Ha_sc : is_sc_r c a0 = true) by (apply pp_is_scx_imp_sc; exact Ha0).
      destruct (pp_act_after_mid st (set_prog p c (mid' ++
                  (if negb (ck =? 0) then [ActWgmmaWait c 1; ActMbarArrive c (pp_mempty R ((base_g + ck - 1) mod R)) 1 false] else []) ++
                  flat_map (fun j => pp_cons_chunk_acts rp c (base_g + j) (negb (j =? 0)) (ppt_chunks (pp_tile P c t) j)) (seq (S ck) (C - S ck)) ++
                  [ActWgmmaWait c 0; ActMbarArrive c (pp_mempty R ((base_g + C - 1) mod R)) 1 false; ActMbarArrive c (pp_ping_of c) 1 false] ++
                  ppt_epi (pp_tile P c t) ++ pp_cons_tiles_from c (S t) ++ pp_role_tail rp P c))
                  turn g_p ck mid' Hturn Hck Hrest Hqr Hcps Hcpr Hcq_case Hrevs Hmbfs Hhbs
                  ltac:(unfold set_prog; rewrite Nat.eqb_refl; reflexivity))
        as [apc' (Epc' & Hgca' & Hrets' & Hapc')].
      fold base_g in Hgca', Hrets'.
      apply (Hact_sc apc' Ha_sc (Hscx_nif Ha0) ltac:(rewrite Hgca, Hgca'; reflexivity) ltac:(rewrite Hrets, Hrets'; reflexivity)).
      intros st1 _ _ _ Hsl Hmb _ H11 _.
      destruct (H11 c) as (V1 & Q1 & S1' & P1).
      destruct (pp_act_after_mid st1 (set_prog p c (mid' ++
                  (if negb (ck =? 0) then [ActWgmmaWait c 1; ActMbarArrive c (pp_mempty R ((base_g + ck - 1) mod R)) 1 false] else []) ++
                  flat_map (fun j => pp_cons_chunk_acts rp c (base_g + j) (negb (j =? 0)) (ppt_chunks (pp_tile P c t) j)) (seq (S ck) (C - S ck)) ++
                  [ActWgmmaWait c 0; ActMbarArrive c (pp_mempty R ((base_g + C - 1) mod R)) 1 false; ActMbarArrive c (pp_ping_of c) 1 false] ++
                  ppt_epi (pp_tile P c t) ++ pp_cons_tiles_from c (S t) ++ pp_role_tail rp P c))
                  turn g_p ck mid' Hturn Hck Hrest)
        as [apc'' (Epc'' & _ & _ & Hapc'')]; try (fold c; congruence); try exact Hrevs.
      + intros grp Hgrp; fold c in Hgrp; rewrite Q1 in Hgrp; exact (Hqr grp Hgrp).
      + fold c t base_g; destruct (ck =? 0); [destruct Hcq_case as [grp_c [Hq Hsub]]; exists grp_c; rewrite Q1; split; assumption|].
        destruct Hcq_case as (H1 & [mbfp [Em Hph]] & H3 & [grp_p [grp_c [Hq [Hsubp Hsubc]]]]).
        repeat (match goal with |- _ /\ _ => split end); try assumption; [exists mbfp; rewrite Hmb; split; assumption | intros x Hx; rewrite Hsl, V1; exact (H3 x Hx) | exists grp_p, grp_c; rewrite Q1; auto].
      + destruct Hmbfs as [mbf [Em Hph]]; exists mbf; rewrite Hmb; split; assumption.
      + fold c t base_g; intros x Hx; rewrite Hsl, V1; exact (Hhbs x Hx).
      + fold c t base_g; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
      + rewrite Epc'' in Hapc''. rewrite Epc'. exact Hapc''.
    - (* 6. CAWaitPrev ck -> ActWgmmaWait c 1 -> CAArrPrev ck *)
      destruct Hapc_body as (Hck1 & Hck & Hcps & Hcpr & Hrevp & Hmbfp & Hhbp & [grp_p [grp_c (Hqc & Hgp_sub & Hgc_sub)]] & Hrevs & Hmbfs & Hhbs & Hpc).
      rewrite Hpc in Hpc_eq; inversion Hpc_eq; subst a rest; clear Hpc_eq.
      set (g := base_g + ck) in *. set (s := g mod R) in *. set (q := g / R) in *.
      set (sp := (g - 1) mod R) in *. set (qp_prev := (g - 1) / R) in *.
      assert (Hs : s < R) by (unfold s; apply Nat.mod_upper_bound; lia).
      assert (Hsp : sp < R) by (unfold sp; apply Nat.mod_upper_bound; lia).
      assert (Hsp_neq_s : sp <> s) by (unfold sp, s; apply pp_stage_prev_neq; unfold g; lia).
      assert (Hwf_a : act_wf st (ActWgmmaWait c 1) = true).
      { apply (act_wf_of_layout st _ 3 pp_threads Hnr Hth pp_layout_ok).
        cbn [act_shape_ok]; unfold role_ok; rewrite Hnr, (proj2 (Nat.ltb_lt c 3) ltac:(lia)), (pp_role_wg_ok st c Hnr Hth ltac:(lia)); reflexivity. }
      set (rs := es_roles st c).
      set (vc1 := vc_inc c (rs_vc rs)).
      set (rs1 := mk_role_state vc1 (rs_cp_queue rs) (rs_cp_pending rs) [grp_c] [] [] (rs_wgmma_touched_regs rs) (rs_bulk_queue rs) (rs_bulk_pending rs)).
      set (st1_base := upd_role st c rs1).
      set (st1 := fold_left (fun acc x => let sl := es_slots acc x in
                    upd_slot acc x (mk_slot_record (sl_writer sl) (epoch_pair_add c (vc1 c) (sl_readers sl)) (sl_proxy sl) (release_wgmma_owner c (sl_owner sl))))
                    (wg_smem_slots grp_p) st1_base).
      assert (Hstep : epoch_step st (ActWgmmaWait c 1) = Some st1).
      { rewrite epoch_step_unfold_wf by exact Hwf_a; cbn [epoch_step_core]; cbv zeta.
        rewrite Hqc, Hcps, Hcpr; cbn [length Nat.sub firstn skipn map concat]; rewrite app_nil_r; reflexivity. }
      split; [eapply pp_step_outcome_of_step; exact Hstep|].
      intros st' Hst'; rewrite Hstep in Hst'; inversion Hst'; subst st'; clear Hst'.
      destruct (fold_left_mbars slot_id
        (fun acc x => let sl := es_slots acc x in
          upd_slot acc x (mk_slot_record (sl_writer sl) (epoch_pair_add c (vc1 c) (sl_readers sl)) (sl_proxy sl) (release_wgmma_owner c (sl_owner sl))))
        (wg_smem_slots grp_p) st1_base) as (Mb1 & Mbi1 & N1 & Ns1 & Th1 & Ro1 & Br1 & Uf1);
        [intros acc x; repeat split; reflexivity|].
      fold st1 in Mb1, N1, Ns1, Th1, Ro1, Br1, Uf1.
      unfold st1_base in Mb1, N1, Ns1, Th1, Br1, Uf1;
        cbn [es_mbars es_n_roles es_n_slots es_role_threads es_bars es_unfenced upd_role] in Mb1, N1, Ns1, Th1, Br1, Uf1.
      pose proof (fold_wgmma_dec pcrp (wg_smem_slots grp_p) c vc1 st st1_base ltac:(cbn; exact Hc2)) as Hdec.
      assert (Hdec_res : (forall x, owner_eq_wgmma pcrp st x (sl_owner (es_slots st x)) -> owner_eq_wgmma pcrp st1 x (sl_owner (es_slots st1 x))) /\
                         (forall x, sl_writer (es_slots st1 x) = sl_writer (es_slots st x) /\
                                    sl_proxy (es_slots st1 x) = sl_proxy (es_slots st x) /\
                                    (forall rr re, In (rr, re) (sl_readers (es_slots st1 x)) ->
                                      (In x (wg_smem_slots grp_p) /\ rr = c /\ re = vc1 c) \/ In (rr, re) (sl_readers (es_slots st x))))).
      { apply Hdec.
        - intros x _; unfold wgq_of; rewrite Hqc, Hcps; cbn [app map concat]; rewrite !occ_app; lia.
        - intros q0 Hq0; unfold st1_base; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq q0 c) Hq0); reflexivity.
        - intros x; unfold st1_base; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; unfold wgq_of, rs1;
            rewrite Hqc, Hcps; cbn [rs_wgmma_queue rs_wgmma_pending_smem app map concat]; rewrite !occ_app; lia.
        - reflexivity. }
      destruct Hdec_res as [Hown1 Hsl1_meta].
      assert (Hsl1_out : forall s' x, s' < R -> s' <> sp -> In x (ppr_stage_slots rp s') -> es_slots st1 x = es_slots st x).
      { intros s' x Hs' Hneq' Hx. unfold st1; transitivity (es_slots st1_base x); [|reflexivity].
        apply fold_left_slots_other with (P := fun z => In z (ppr_stage_slots rp s')); [|exact Hx].
        intros acc y Hy Hz; assert (Hne : x <> y) by (intro E; subst y; exact (Hdisj_s sp s' x Hsp Hs' ltac:(lia) (Hgp_sub x Hy) Hz));
          cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq x y) Hne); reflexivity. }
      assert (Hocc_other : forall s' r0 x, s' < R -> s' <> sp -> r0 < 2 -> In x (ppr_stage_slots rp s') ->
        occ (wgq_of (es_roles st1 r0)) x = occ (wgq_of (es_roles st r0)) x).
      { intros s' r0 x Hs' Hneq' Hr0 Hx. rewrite Ro1; unfold st1_base; cbn [es_roles upd_role].
        destruct (Nat.eqb_spec r0 c) as [->|]; [|reflexivity].
        unfold wgq_of, rs1; rewrite Hqc, Hcps; cbn [rs_wgmma_queue rs_wgmma_pending_smem map concat]; rewrite !occ_app.
        assert (Hnin : ~ In x (wg_smem_slots grp_p)) by (intro Hin; exact (Hdisj_s sp s' x Hsp Hs' ltac:(lia) (Hgp_sub x Hin) Hx)).
        pose proof (occ_zero_notin (wg_smem_slots grp_p) x Hnin); unfold occ in *; lia. }
      (* For stage sp: owner becomes OwnerNone and slot_writable_by vc1 = true! *)
      destruct Hmbfp as [mbfp [Embfp Hphp]].
      pose proof (Hstages sp Hsp) as Hsp_inv.
      assert (Hsp_qc : rev_of R g_c_arr sp = qp_prev).
      { rewrite Hgca; cbn [pp_act_g_arr]; rewrite (proj2 (Nat.eqb_neq ck 0) ltac:(lia)).
        unfold sp, qp_prev, g; apply rev_of_at; lia. }
      assert (Hsp_wr1 : forall x, In x (ppr_stage_slots rp sp) ->
        sl_owner (es_slots st1 x) = OwnerNone /\
        forall rr re, In (rr, re) (sl_readers (es_slots st1 x)) -> rr = c /\ re <= vc1 c).
      { intros x Hx.
        unfold pp_safe_stage_inv in Hsp_inv; rewrite Hrevp, Hsp_qc, (proj2 (Nat.eqb_neq (S qp_prev) qp_prev) ltac:(lia)) in Hsp_inv.
        destruct Hsp_inv as (_&_& mbf' & mbe' & Em' & _&_&_&_&_&_&_&_&_&_&_&_&_&_&_& Hcase).
        rewrite Embfp in Em'; inversion Em'; subst mbf'.
        destruct Hcase as [(_&_&_&_&_&_&_&cvc_f&we&_&_&_&Hxall)|(Hph'&_)]; [|lia].
        destruct (Hxall x Hx) as (_ & _ & Ho & Hrd0).
        pose proof (Hown1 x Ho) as Ho1.
        assert (Hown_none : sl_owner (es_slots st1 x) = OwnerNone).
        { unfold owner_eq_wgmma in Ho1; destruct (sl_owner (es_slots st1 x)) as [| | |rds| |] eqn:Eo; try contradiction; [reflexivity|].
          exfalso; destruct Ho1 as [(r0 & Hr0 & Hocc) _].
          unfold pcrp in Hr0; cbn [pcr_n_cons pp_as_pc_rp] in Hr0.
          rewrite Ro1 in Hocc; unfold st1_base in Hocc; cbn [es_roles upd_role] in Hocc.
          destruct (Nat.eqb_spec r0 c) as [->|Hne_r].
          - unfold wgq_of, rs1 in Hocc; cbn [rs_wgmma_queue rs_wgmma_pending_smem map concat] in Hocc; rewrite !app_nil_r in Hocc.
            assert (Hnin : ~ In x (wg_smem_slots grp_c)) by (intro Hin; exact (Hdisj_s s sp x Hs Hsp ltac:(lia) (Hgc_sub x Hin) Hx)).
            pose proof (occ_zero_notin (wg_smem_slots grp_c) x Hnin); unfold occ in *; lia.
          - assert (Hr0_ci : r0 = ci) by lia; subst r0.
            destruct Hipc as (Hiq & His & _); unfold wgq_of in Hocc; rewrite Hiq, His in Hocc; unfold occ in Hocc; cbn in Hocc; lia. }
        split; [exact Hown_none|].
        destruct (Hsl1_meta x) as (_ & _ & Mred).
        intros rr re Hin. destruct (Mred rr re Hin) as [(_ & -> & ->)|Horig]; [lia|].
        rewrite Hrd0 in Horig; [destruct Horig | rewrite Hrets; cbn [pp_act_ret_s]; discriminate]. }
      unfold pp_main_inv; repeat (match goal with |- _ /\ _ => split end); try congruence; try assumption.
      + intros q0 Hq0; unfold set_prog; destruct (Nat.eqb_spec q0 c); [lia | apply Hge3; exact Hq0].
      + rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); exact Hpq.
      + rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); exact Hps.
      + rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); exact Hpr.
      + exists turn, ppc, g_c_arr, (Some sp); repeat (match goal with |- _ /\ _ => split end); try lia; try assumption.
        * eapply pp_safe_ping_preserve; [rewrite Mb1; reflexivity| |exact Hping0].
          intros q0 _; rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c) as [->|]; [cbn [rs_vc rs1]; apply vc_inc_ge | lia].
        * eapply pp_safe_ping_preserve; [rewrite Mb1; reflexivity| |exact Hping1].
          intros q0 _; rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c) as [->|]; [cbn [rs_vc rs1]; apply vc_inc_ge | lia].
        * intros m0 H1 H2 H3; rewrite Mb1; apply Hmb_none; assumption.
        * eapply pp_prod_pc_preserve_other;
            [rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); reflexivity
            |unfold set_prog, pp_prod; rewrite (proj2 (Nat.eqb_neq 2 c) ltac:(lia)); reflexivity | | exact Hppc].
          intros gp mid Heq; subst ppc.
          assert (Hsp_neq_gp : gp mod R <> sp).
          { intro Heq_gp; destruct Hppc as (_&_&Hrev0&_). rewrite Heq_gp in Hrev0.
            cbn [pp_prod_g_end] in Hrevp; rewrite <- Heq_gp, rev_of_at in Hrevp by lia. lia. }
          destruct Hppc as (_&_&Hrev0&_).
          split; [exact Hrev0 | intros x Hx; apply (Hsl1_out (gp mod R) x ltac:(apply Nat.mod_upper_bound; lia) Hsp_neq_gp Hx)].
        * intros s' Hs'. destruct (Nat.eqb_spec s' sp) as [->|Hneq'].
          -- unfold pp_safe_stage_inv in Hsp_inv |- *; fold g_p; rewrite Hrevp, Hsp_qc, (proj2 (Nat.eqb_neq (S qp_prev) qp_prev) ltac:(lia)) in Hsp_inv |- *.
             destruct Hsp_inv as (Hl1 & Hl2 & mbf' & mbe' & Em' & Eme' & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & Hcase).
             rewrite Embfp in Em'; inversion Em'; subst mbf'.
             destruct Hcase as [(Hph' & B1 & B2 & B3 & B4 & B5 & B6 & cvc_f & we & Hcf & Hwe & Hwenv & Hxall)|(Hph' & _)]; [|lia].
             split; [exact Hl1 | split; [exact Hl2|]].
             exists mbfp, mbe'; rewrite Mb1, Embfp, Eme'.
             repeat (match goal with |- _ /\ _ => split end); try assumption; try reflexivity.
             ++ intros q0 Hq0; rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c) as [->|];
                  [cbn [rs_vc rs1]; unfold vc1, rs; pose proof (A7 c Hq0); pose proof (vc_inc_ge c (rs_vc (es_roles st c)) pp_prod); lia | apply A7; exact Hq0].
             ++ intros Hqc0; destruct (A14 Hqc0) as [cvc_e [He _]]; exists cvc_e; split; [exact He | lia].
             ++ left; repeat (match goal with |- _ /\ _ => split end); try assumption.
                exists cvc_f, we; split; [exact Hcf | split; [exact Hwe | split; [rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_env_role c) ltac:(unfold pp_env_role; lia)); exact Hwenv|]]].
                intros x Hx; destruct (Hxall x Hx) as (Hw & Hp & Ho & _); destruct (Hsl1_meta x) as (Mw & Mp & _).
                repeat split; [congruence | congruence | apply Hown1; exact Ho | intro Hc_abs; contradiction].
          -- pose proof (Hstages s' Hs') as Hs'_inv.
             unfold pp_safe_stage_inv in Hs'_inv |- *.
             destruct Hs'_inv as (Hl1 & Hl2 & mbf' & mbe' & Em' & Eme' & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & Hcase).
             split; [exact Hl1 | split; [exact Hl2|]].
             exists mbf', mbe'; rewrite Mb1, Em', Eme'.
             repeat (match goal with |- _ /\ _ => split end); try assumption; try reflexivity.
             ++ intros q0 Hq0; rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c) as [->|];
                  [cbn [rs_vc rs1]; unfold vc1, rs; pose proof (A7 c Hq0); pose proof (vc_inc_ge c (rs_vc (es_roles st c)) pp_prod); lia | apply A7; exact Hq0].
             ++ intros Hqc0; destruct (A14 Hqc0) as [cvc_e [He Hwr]]; exists cvc_e; split; [exact He|].
                intros Heq x Hx; rewrite Hsl1_out with (s' := s') by assumption; apply Hwr; assumption.
             ++ fold g_p; destruct (rev_of R g_p s' =? rev_of R g_c_arr s').
                ** destruct Hcase as (B1 & _ & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
                   repeat (match goal with |- _ /\ _ => split end); try assumption; [congruence|].
                   intros x Hx; destruct (B10 x Hx) as (Ho & Hp & How & Hz); rewrite Hsl1_out with (s' := s') by assumption.
                   repeat (match goal with |- _ /\ _ => split end); try assumption.
                   unfold owner_eq_wgmma in How |- *; intros r0 Hr0; rewrite (Hocc_other s' r0 x Hs' Hneq' ltac:(unfold pcrp in Hr0; cbn [pcr_n_cons pp_as_pc_rp] in Hr0; lia) Hx); exact (How r0 Hr0).
                ** destruct Hcase as [(B1 & B2 & B3 & B4 & B5 & B6 & B7 & cvc_f & we & Hcf & Hwe & Hwenv & Hxall)
                                    |(B1 & _ & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10)].
                   --- left; repeat (match goal with |- _ /\ _ => split end); try assumption.
                       exists cvc_f, we; split; [exact Hcf | split; [exact Hwe | split; [rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_env_role c) ltac:(unfold pp_env_role; lia)); exact Hwenv|]]].
                       intros x Hx; destruct (Hxall x Hx) as (Hw & Hp & Ho & Hrd).
                       rewrite Hsl1_out with (s' := s') by assumption; repeat (match goal with |- _ /\ _ => split end); try assumption.
                       +++ eapply owner_eq_wgmma_ext; [|exact Ho]; intros r0 Hr0; rewrite (Hocc_other s' r0 x Hs' Hneq' ltac:(unfold pcrp in Hr0; cbn [pcr_n_cons pp_as_pc_rp] in Hr0; lia) Hx); reflexivity.
                       +++ intros _; apply Hrd; rewrite Hrets; cbn [pp_act_ret_s]; discriminate.
                   --- right; repeat (match goal with |- _ /\ _ => split end); try assumption; [congruence| |].
                       +++ destruct (match ppc with PPTma gp rem => if s' =? gp mod R then Some rem else None | _ => None end) as [rem|].
                           *** destruct B9 as (C1 & C2 & C3 & C4 & C5); repeat (match goal with |- _ /\ _ => split end); try assumption.
                               intros x Hx; rewrite Hsl1_out with (s' := s') by assumption;
                                 rewrite Ro1; unfold st1_base; cbn [es_roles upd_role];
                                 rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); exact (C5 x Hx).
                           *** destruct B9 as [C1 C2]; split; [exact C1 | intros x Hx; rewrite Hsl1_out with (s' := s') by assumption; exact (C2 x Hx)].
                       +++ intros r0 x Hr0 Hx; rewrite (Hocc_other s' r0 x Hs' Hneq' Hr0 Hx); exact (B10 r0 x Hr0 Hx).
        * rewrite (proj2 (Nat.ltb_lt turn (2 * T)) Hturn).
          exists (CAArrPrev ck), ipc.
          cbn [pp_act_g_arr pp_act_ret_s] in Hgca, Hrets |- *.
          split; [exact Hgca | split; [reflexivity | split; [unfold pp_act_pc_inv; fold c t base_g; repeat (match goal with |- _ /\ _ => split end); try assumption; try reflexivity |]]].
          -- intros grp0 Hin; rewrite Ro1 in Hin; unfold st1_base in Hin; cbn [es_roles upd_role rs_wgmma_queue rs1] in Hin;
               rewrite Nat.eqb_refl in Hin; destruct Hin as [<-|[]]; apply Hqr; rewrite Hqc; right; left; reflexivity.
          -- intros rg Hin; rewrite Ro1 in Hin; unfold st1_base in Hin; cbn [es_roles upd_role rs_wgmma_pending_regs rs1] in Hin;
               rewrite Nat.eqb_refl in Hin; destruct Hin.
          -- rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity.
          -- rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity.
          -- exists mbfp; rewrite Mb1; split; assumption.
          -- exists grp_c; split; [rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity | exact Hgc_sub].
          -- destruct Hmbfs as [mbf [Em Hph]]; exists mbf; rewrite Mb1; split; assumption.
          -- intros x Hx; rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc rs1];
               destruct (Hsl1_meta x) as [Mw _]; rewrite Mw; destruct (Hhbs x Hx) as [we [Hw Hle]]; exists we; split; [exact Hw|];
               unfold vc1, rs; pose proof (vc_inc_ge c (rs_vc (es_roles st c)) pp_env_role); lia.
          -- intros x Hx; rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc rs1]; exact (Hsp_wr1 x Hx).
          -- unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
          -- eapply pp_idle_pc_preserve_other; [rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; fold c ci; rewrite (proj2 (Nat.eqb_neq ci c) ltac:(lia)); reflexivity
               |unfold set_prog; fold c ci; rewrite (proj2 (Nat.eqb_neq ci c) ltac:(lia)); reflexivity | exact Hipc].
    - (* 7. CAArrPrev ck -> ActMbarArrive c (pp_mempty R sp) 1 false *)
      destruct Hapc_body as (Hck1 & Hck & Hcps & Hcpr & Hrevp & [mbfp [Embfp Hphp]] & [grp_c [Hqc Hgc_sub]] & Hrevs & Hmbfs & Hhbs & Hwrp & Hpc).
      rewrite Hpc in Hpc_eq; inversion Hpc_eq; subst a rest; clear Hpc_eq.
      set (g := base_g + ck) in *. set (s := g mod R) in *. set (q := g / R) in *.
      set (sp := (g - 1) mod R) in *. set (qp_prev := (g - 1) / R) in *.
      assert (Hs : s < R) by (unfold s; apply Nat.mod_upper_bound; lia).
      assert (Hsp : sp < R) by (unfold sp; apply Nat.mod_upper_bound; lia).
      assert (Hsp_neq_s : sp <> s) by (unfold sp, s; apply pp_stage_prev_neq; unfold g; lia).
      assert (Hgca_eq : g_c_arr = g - 1) by (rewrite Hgca; cbn [pp_act_g_arr]; rewrite (proj2 (Nat.eqb_neq ck 0) ltac:(lia)); reflexivity).
      assert (Hsp_qc : rev_of R g_c_arr sp = qp_prev) by (rewrite Hgca_eq; unfold sp, qp_prev; apply rev_of_at; lia).
      pose proof (Hstages sp Hsp) as Hsp_inv.
      unfold pp_safe_stage_inv in Hsp_inv; rewrite Hrevp, Hsp_qc, (proj2 (Nat.eqb_neq (S qp_prev) qp_prev) ltac:(lia)) in Hsp_inv.
      destruct Hsp_inv as (_&_& mbf' & mbe & Em' & Embe & Hiaf & Hiae & Hirf & Hire & Hfnf & Hfne &
                          Hivc & Hpe & Hae & Htxe & Hise & Hce & Hpse & Hcvce & Hcase).
      rewrite Embfp in Em'; inversion Em'; subst mbf'.
      destruct Hcase as [(Hph' & Hiss_none & B2 & B3 & B4 & B5 & B6 & cvc_f & we & Hcf & Hwe & Hwenv & Hxall)|(Hph' & _)]; [|lia].
      assert (Hwf_a : act_wf st (ActMbarArrive c (pp_mempty R sp) 1 false) = true)
        by (apply (pp_act_wf_mbar_op st _ Hnr Hth); simpl; lia).
      assert (Hvis : mbar_visible_to (rs_vc (es_roles st c)) c mbe = true).
      { unfold mbar_visible_to; rewrite Hire, Hfne, (proj2 (Nat.eqb_neq c pp_prod) ltac:(unfold pp_prod; lia)); cbn [andb]; unfold vc_happens_after; apply Nat.leb_le; apply Hivc; lia. }
      assert (Hth_c : es_role_threads st c * 1 = 128) by (rewrite Hth; unfold pp_threads; lia).
      assert (Hcond : negb (Nat.eqb (es_role_threads st c * 1) 0) && mbar_visible_to (rs_vc (es_roles st c)) c mbe &&
                      (mb_arrived mbe + es_role_threads st c * 1 <=? mb_init_arrivals mbe) = true)
        by (rewrite Hth_c, Hvis, Hae, Hiae; reflexivity).
      set (vc_c := rs_vc (es_roles st c)).
      set (mb1 := mk_mbar_record (mb_init_arrivals mbe) (mb_init_role mbe) (mb_init_vc mbe) (mb_fenced_init mbe)
                    (mb_phase mbe) (mb_arrived mbe + es_role_threads st c * 1) (mb_pending_tx mbe) (mb_issued_tmas mbe)
                    (mb_completed_tmas mbe) (vc_join (mb_phase_vc mbe) vc_c) (mb_phase_slots mbe) (mb_completed_vcs mbe)).
      assert (Hmc_true : (mb_arrived mb1 =? mb_init_arrivals mb1) && (mb_pending_tx mb1 =? 0) &&
                         (mb_completed_tmas mb1 =? mb_issued_tmas mb1) = true)
        by (unfold mb1; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas];
            rewrite Hth_c, Hae, Hiae, Htxe, Hce, Hise; reflexivity).
      set (env_r := role_env st).
      set (env_ep := S (rs_vc (es_roles st env_r) env_r)).
      set (cvc_e := vc_set env_r env_ep (mb_phase_vc mb1)).
      set (mb_done := mk_mbar_record (mb_init_arrivals mb1) (mb_init_role mb1) (mb_init_vc mb1) (mb_fenced_init mb1)
                        (S (mb_phase mb1)) 0 0 0 0 vc_empty []
                        (fun p' => if Nat.eqb p' (mb_phase mb1) then Some cvc_e else mb_completed_vcs mb1 p')).
      set (st1 := upd_mbar (upd_role st env_r (set_role_vc (es_roles st env_r) (vc_set env_r env_ep (rs_vc (es_roles st env_r)))))
                    (pp_mempty R sp) mb_done).
      assert (Hstep : epoch_step st (ActMbarArrive c (pp_mempty R sp) 1 false) = Some st1).
      { rewrite epoch_step_unfold_wf by exact Hwf_a; unfold epoch_step_core; cbv zeta.
        rewrite Embe, Hcond; fold vc_c; fold mb1; unfold mbar_maybe_complete; rewrite Hmc_true.
        unfold mb1; rewrite Hpse; reflexivity. }
      split; [eapply pp_step_outcome_of_step; exact Hstep|].
      intros st' Hst'; rewrite Hstep in Hst'; inversion Hst'; subst st'; clear Hst'.
      assert (Henv_eq : env_r = pp_env_role) by (unfold env_r, role_env, pp_env_role; lia).
      assert (Hroles_user : forall r0, r0 < 3 -> es_roles st1 r0 = es_roles st r0).
      { intros r0 Hr0; unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq r0 env_r) ltac:(unfold pp_env_role in *; lia)); reflexivity. }
      assert (Henv_le : rs_vc (es_roles st pp_env_role) pp_env_role <= rs_vc (es_roles st1 pp_env_role) pp_env_role).
      { unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite <- Henv_eq, Nat.eqb_refl; cbn [rs_vc set_role_vc];
          unfold vc_set; rewrite Nat.eqb_refl; unfold env_ep; lia. }
      assert (Hg_le_gp : g <= g_p) by (pose proof (pp_rev_of_S_le_g (g - 1) g_p Hrevp); lia).
      assert (Hsp_rev_new : rev_of R g sp = S qp_prev).
      { replace g with (S (g - 1)) by (unfold g; lia); unfold sp, qp_prev; apply pp_rev_of_at_same. }
      assert (Hwr_cvce : forall x, In x (ppr_stage_slots rp sp) -> slot_writable_by cvc_e (es_slots st x) = true).
      { intros x Hx. destruct (Hwrp x Hx) as [Ho Hrd]. destruct (Hxall x Hx) as (Hw & _).
        unfold slot_writable_by, slot_owner_is_none, slot_writer_happens_before, slot_readers_happen_before.
        rewrite Ho, Hw; cbn [andb]; rewrite andb_true_iff; split.
        - unfold vc_happens_after, cvc_e, vc_set; rewrite Henv_eq, Nat.eqb_refl; apply Nat.leb_le; unfold env_ep; rewrite Henv_eq; lia.
        - apply forallb_forall; intros [rr re] Hin. destruct (Hrd rr re Hin) as [-> Hle].
          unfold vc_happens_after, cvc_e, vc_set, mb1; cbn [mb_phase_vc].
          rewrite (proj2 (Nat.eqb_neq c env_r) ltac:(unfold pp_env_role in *; lia)); unfold vc_join; apply Nat.leb_le; unfold vc_c; lia. }
      destruct (pp_act_next_chunk st1 (set_prog p c (flat_map (fun j => pp_cons_chunk_acts rp c (base_g + j) (negb (j =? 0)) (ppt_chunks (pp_tile P c t) j)) (seq (S ck) (C - S ck)) ++
                  [ActWgmmaWait c 0; ActMbarArrive c (pp_mempty R ((base_g + C - 1) mod R)) 1 false; ActMbarArrive c (pp_ping_of c) 1 false] ++
                  ppt_epi (pp_tile P c t) ++ pp_cons_tiles_from c (S t) ++ pp_role_tail rp P c))
                  turn g_p ck Hturn Hck1 Hck) as [apc' (Hgca' & Hrets' & Hapc')].
      + fold c; rewrite Hroles_user by lia; exact Hqr.
      + fold c; rewrite Hroles_user by lia; exact Hcps.
      + fold c; rewrite Hroles_user by lia; exact Hcpr.
      + fold c base_g g s; exists grp_c; rewrite Hroles_user by lia; split; assumption.
      + fold base_g g s q; exact Hrevs.
      + fold base_g g s q; destruct Hmbfs as [mbf [Em Hph]]; exists mbf; unfold st1; cbn [es_mbars upd_mbar upd_role];
          rewrite (proj2 (Nat.eqb_neq (pp_mfull s) (pp_mempty R sp)) ltac:(unfold pp_mfull, pp_mempty; lia)); split; assumption.
      + fold c base_g g s; intros x Hx; rewrite Hroles_user by lia; exact (Hhbs x Hx).
      + fold c t base_g; unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
      + unfold pp_main_inv; repeat (match goal with |- _ /\ _ => split end);
          try (unfold st1; cbn [es_n_roles es_n_slots es_role_threads es_unfenced es_bars upd_mbar upd_role]; assumption);
          try (rewrite Hroles_user by (unfold pp_prod; lia); assumption).
        * intros q0 Hq0; unfold set_prog; destruct (Nat.eqb_spec q0 c); [lia | apply Hge3; exact Hq0].
        * exists turn, ppc, g, None; repeat (match goal with |- _ /\ _ => split end); try lia; try assumption.
          -- eapply pp_safe_ping_preserve; [unfold st1; cbn [es_mbars upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq (pp_mping0 R) (pp_mempty R sp)) ltac:(unfold pp_mping0, pp_mempty; lia)); reflexivity
               | intros q0 Hq0; rewrite Hroles_user by exact Hq0; lia | exact Hping0].
          -- eapply pp_safe_ping_preserve; [unfold st1; cbn [es_mbars upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq (pp_mping1 R) (pp_mempty R sp)) ltac:(unfold pp_mping1, pp_mempty; lia)); reflexivity
               | intros q0 Hq0; rewrite Hroles_user by exact Hq0; lia | exact Hping1].
          -- intros m0 H1 H2 H3; unfold st1; cbn [es_mbars upd_mbar upd_role]; destruct (H1 sp Hsp) as [_ Hne_e]; rewrite (proj2 (Nat.eqb_neq m0 (pp_mempty R sp)) Hne_e); apply Hmb_none; assumption.
          -- eapply pp_prod_pc_preserve_other; [rewrite Hroles_user by (unfold pp_prod; lia); reflexivity
               | unfold set_prog, pp_prod; rewrite (proj2 (Nat.eqb_neq 2 c) ltac:(lia)); reflexivity | | exact Hppc].
             intros gp mid Heq; subst ppc.
             assert (Hgp_neq_sp : gp mod R <> sp).
             { intro Heq_gp; destruct Hppc as (_&_&Hrev0&_). rewrite Heq_gp, Hsp_qc in Hrev0.
               cbn [pp_prod_g_end] in Hrevp; rewrite <- Heq_gp, rev_of_at in Hrevp by lia. lia. }
             destruct Hppc as (_&_&Hrev0&_). split; [|intros; reflexivity].
             replace g with (S (g - 1)) by (unfold g; lia).
             rewrite pp_rev_of_at_other by (try (apply Nat.mod_upper_bound; lia); exact Hgp_neq_sp).
             rewrite <- Hgca_eq; exact Hrev0.
          -- intros s' Hs'. destruct (Nat.eqb_spec s' sp) as [->|Hneq'].
             ++ unfold pp_safe_stage_inv; fold g_p; rewrite Hrevp, Hsp_rev_new, Nat.eqb_refl.
                split; [lia | split; [lia|]].
                exists mbfp, mb_done; unfold st1; cbn [es_mbars upd_mbar upd_role].
                rewrite (proj2 (Nat.eqb_neq (pp_mfull sp) (pp_mempty R sp)) ltac:(unfold pp_mfull, pp_mempty; lia)), Nat.eqb_refl, Embfp; fold st1.
                unfold mb_done, mb1; cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_slots mb_completed_vcs].
                rewrite Hpe.
                repeat (match goal with |- _ /\ _ => split end); try assumption; try reflexivity; try discriminate; try lia.
                ** intros q0 Hq0; rewrite Hroles_user by exact Hq0; apply Hivc; exact Hq0.
                ** intros _; exists cvc_e; replace (S qp_prev - 1) with qp_prev by lia; rewrite Nat.eqb_refl; split; [reflexivity|].
                   intros _ x Hx; exact (Hwr_cvce x Hx).
                ** intros _; exists cvc_f; replace (S qp_prev - 1) with qp_prev by lia; exact Hcf.
                ** intros x Hx; destruct (Hwrp x Hx) as [Ho _]; destruct (Hxall x Hx) as (_ & Hp & How & _).
                   change (es_slots st1 x) with (es_slots st x).
                   repeat (match goal with |- _ /\ _ => split end); [exact Ho | rewrite Hp; discriminate | | lia].
                   rewrite <- Ho. unfold owner_eq_wgmma in How |- *; rewrite Ho in How |- *.
                   intros r0 Hr0; rewrite Hroles_user by (unfold pcrp in Hr0; cbn [pcr_n_cons pp_as_pc_rp] in Hr0; lia); exact (How r0 Hr0).
             ++ assert (Hs'_rev : rev_of R g s' = rev_of R g_c_arr s').
                { rewrite Hgca_eq; replace g with (S (g - 1)) at 1 by (unfold g; lia); apply pp_rev_of_at_other; assumption. }
                pose proof (Hstages s' Hs') as Hs'_inv.
                unfold pp_safe_stage_inv in Hs'_inv |- *; fold g_p; rewrite Hs'_rev.
                (* Note ret_s was Some sp (with s' <> sp), and now ret_s is None, so ret_s <> Some s' still holds! *)
                destruct Hs'_inv as (Hl1 & Hl2 & mbf0 & mbe0 & Em0 & Eme0 & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & Hcase0).
                split; [exact Hl1 | split; [exact Hl2|]].
                exists mbf0, mbe0; unfold st1; cbn [es_mbars upd_mbar upd_role].
                rewrite (proj2 (Nat.eqb_neq (pp_mfull s') (pp_mempty R sp)) ltac:(unfold pp_mfull, pp_mempty; lia)),
                        (proj2 (Nat.eqb_neq (pp_mempty R s') (pp_mempty R sp)) ltac:(unfold pp_mempty; lia)), Em0, Eme0; fold st1.
                repeat (match goal with |- _ /\ _ => split end); try assumption; try reflexivity.
                ** intros q0 Hq0; rewrite Hroles_user by exact Hq0; apply A7; exact Hq0.
                ** change (es_slots st1) with (es_slots st); destruct (rev_of R g_p s' =? rev_of R g_c_arr s').
                   --- destruct Hcase0 as (C1 & _ & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10).
                       repeat (match goal with |- _ /\ _ => split end); try assumption; [discriminate|].
                       intros x Hx; destruct (C10 x Hx) as (Ho & Hp & How & Hz); repeat (match goal with |- _ /\ _ => split end); try assumption.
                       unfold owner_eq_wgmma in How |- *; intros r0 Hr0; rewrite Hroles_user by (unfold pcrp in Hr0; cbn [pcr_n_cons pp_as_pc_rp] in Hr0; lia); exact (How r0 Hr0).
                   --- destruct Hcase0 as [(C1 & C2 & C3 & C4 & C5 & C6 & C7 & cvc0 & we0 & Hcf0 & Hwe0 & Hwenv0 & Hx0)
                                         |(C1 & _ & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10)].
                       +++ left; repeat (match goal with |- _ /\ _ => split end); try assumption.
                           exists cvc0, we0; repeat (match goal with |- _ /\ _ => split end); [exact Hcf0 | exact Hwe0 | lia|].
                           intros x Hx; destruct (Hx0 x Hx) as (Hw & Hp & How & Hrd); repeat (match goal with |- _ /\ _ => split end); try assumption.
                           *** eapply owner_eq_wgmma_ext; [|exact How]; intros r0 Hr0; rewrite Hroles_user by (unfold pcrp in Hr0; cbn [pcr_n_cons pp_as_pc_rp] in Hr0; lia); reflexivity.
                           *** intros _; apply Hrd; rewrite Hrets; cbn [pp_act_ret_s]; fold g sp; congruence.
                       +++ right; repeat (match goal with |- _ /\ _ => split end); try assumption; [discriminate| |].
                           *** destruct (match ppc with PPTma gp rem => if s' =? gp mod R then Some rem else None | _ => None end);
                                 [destruct C9 as (D1&D2&D3&D4&D5); repeat (match goal with |- _ /\ _ => split end); try assumption; intros x Hx; rewrite Hroles_user by (unfold pp_prod; lia); exact (D5 x Hx)
                                 |exact C9].
                           *** intros r0 x Hr0 Hx; rewrite Hroles_user by lia; exact (C10 r0 x Hr0 Hx).
          -- rewrite (proj2 (Nat.ltb_lt turn (2 * T)) Hturn).
             exists apc', ipc; repeat (match goal with |- _ /\ _ => split end); [symmetry; exact Hgca' | symmetry; exact Hrets' | exact Hapc'|].
             eapply pp_idle_pc_preserve_other; [apply Hroles_user; lia | unfold set_prog; fold c ci; rewrite (proj2 (Nat.eqb_neq ci c) ltac:(lia)); reflexivity | exact Hipc].
    - (* 8. CADrainWait -> ActWgmmaWait c 0 -> CADrainArrEmpty *)
      destruct Hapc_body as (Hcps & Hcpr & Hrevl & [mbfl [Embfl Hphl]] & Hhbl & [grp_l [Hqc Hgl_sub]] & Hpc).
      cbn [app] in Hpc; rewrite Hpc in Hpc_eq; inversion Hpc_eq; subst a rest; clear Hpc_eq.
      set (gl := base_g + C - 1) in *. set (sl := gl mod R) in *. set (ql := gl / R) in *.
      assert (Hsl : sl < R) by (unfold sl; apply Nat.mod_upper_bound; lia).
      assert (Hwf_a : act_wf st (ActWgmmaWait c 0) = true).
      { apply (act_wf_of_layout st _ 3 pp_threads Hnr Hth pp_layout_ok).
        cbn [act_shape_ok]; unfold role_ok; rewrite Hnr, (proj2 (Nat.ltb_lt c 3) ltac:(lia)), (pp_role_wg_ok st c Hnr Hth ltac:(lia)); reflexivity. }
      set (rs := es_roles st c).
      set (vc1 := vc_inc c (rs_vc rs)).
      set (rs1 := mk_role_state vc1 (rs_cp_queue rs) (rs_cp_pending rs) [] [] [] (rs_wgmma_touched_regs rs) (rs_bulk_queue rs) (rs_bulk_pending rs)).
      set (st1_base := upd_role st c rs1).
      set (st1 := fold_left (fun acc x => let sl0 := es_slots acc x in
                    upd_slot acc x (mk_slot_record (sl_writer sl0) (epoch_pair_add c (vc1 c) (sl_readers sl0)) (sl_proxy sl0) (release_wgmma_owner c (sl_owner sl0))))
                    (wg_smem_slots grp_l) st1_base).
      assert (Hstep : epoch_step st (ActWgmmaWait c 0) = Some st1).
      { rewrite epoch_step_unfold_wf by exact Hwf_a; cbn [epoch_step_core]; cbv zeta.
        rewrite Hqc, Hcps, Hcpr; cbn [length Nat.sub firstn skipn map concat]; rewrite app_nil_r; reflexivity. }
      split; [eapply pp_step_outcome_of_step; exact Hstep|].
      intros st' Hst'; rewrite Hstep in Hst'; inversion Hst'; subst st'; clear Hst'.
      destruct (fold_left_mbars slot_id
        (fun acc x => let sl0 := es_slots acc x in
          upd_slot acc x (mk_slot_record (sl_writer sl0) (epoch_pair_add c (vc1 c) (sl_readers sl0)) (sl_proxy sl0) (release_wgmma_owner c (sl_owner sl0))))
        (wg_smem_slots grp_l) st1_base) as (Mb1 & Mbi1 & N1 & Ns1 & Th1 & Ro1 & Br1 & Uf1);
        [intros acc x; repeat split; reflexivity|].
      fold st1 in Mb1, N1, Ns1, Th1, Ro1, Br1, Uf1.
      unfold st1_base in Mb1, N1, Ns1, Th1, Br1, Uf1;
        cbn [es_mbars es_n_roles es_n_slots es_role_threads es_bars es_unfenced upd_role] in Mb1, N1, Ns1, Th1, Br1, Uf1.
      pose proof (fold_wgmma_dec pcrp (wg_smem_slots grp_l) c vc1 st st1_base ltac:(cbn; exact Hc2)) as Hdec.
      assert (Hdec_res : (forall x, owner_eq_wgmma pcrp st x (sl_owner (es_slots st x)) -> owner_eq_wgmma pcrp st1 x (sl_owner (es_slots st1 x))) /\
                         (forall x, sl_writer (es_slots st1 x) = sl_writer (es_slots st x) /\
                                    sl_proxy (es_slots st1 x) = sl_proxy (es_slots st x) /\
                                    (forall rr re, In (rr, re) (sl_readers (es_slots st1 x)) ->
                                      (In x (wg_smem_slots grp_l) /\ rr = c /\ re = vc1 c) \/ In (rr, re) (sl_readers (es_slots st x))))).
      { apply Hdec.
        - intros x _; unfold wgq_of; rewrite Hqc, Hcps; cbn [app map concat]; rewrite !app_nil_r; lia.
        - intros q0 Hq0; unfold st1_base; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq q0 c) Hq0); reflexivity.
        - intros x; unfold st1_base; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; unfold wgq_of, rs1;
            rewrite Hqc, Hcps; cbn [rs_wgmma_queue rs_wgmma_pending_smem app map concat]; rewrite !app_nil_r; unfold occ; cbn; lia.
        - reflexivity. }
      destruct Hdec_res as [Hown1 Hsl1_meta].
      assert (Hsl1_out : forall s' x, s' < R -> s' <> sl -> In x (ppr_stage_slots rp s') -> es_slots st1 x = es_slots st x).
      { intros s' x Hs' Hneq' Hx. unfold st1; transitivity (es_slots st1_base x); [|reflexivity].
        apply fold_left_slots_other with (P := fun z => In z (ppr_stage_slots rp s')); [|exact Hx].
        intros acc y Hy Hz; assert (Hne : x <> y) by (intro E; subst y; exact (Hdisj_s sl s' x Hsl Hs' ltac:(lia) (Hgl_sub x Hy) Hz));
          cbn [es_slots upd_slot]; rewrite (proj2 (Nat.eqb_neq x y) Hne); reflexivity. }
      assert (Hocc_other : forall s' r0 x, s' < R -> s' <> sl -> r0 < 2 -> In x (ppr_stage_slots rp s') ->
        occ (wgq_of (es_roles st1 r0)) x = occ (wgq_of (es_roles st r0)) x).
      { intros s' r0 x Hs' Hneq' Hr0 Hx. rewrite Ro1; unfold st1_base; cbn [es_roles upd_role].
        destruct (Nat.eqb_spec r0 c) as [->|]; [|reflexivity].
        unfold wgq_of, rs1; rewrite Hqc, Hcps; cbn [rs_wgmma_queue rs_wgmma_pending_smem map concat]; rewrite !app_nil_r.
        assert (Hnin : ~ In x (wg_smem_slots grp_l)) by (intro Hin; exact (Hdisj_s sl s' x Hsl Hs' ltac:(lia) (Hgl_sub x Hin) Hx)).
        pose proof (occ_zero_notin (wg_smem_slots grp_l) x Hnin); unfold occ in *; cbn; lia. }
      assert (Hsl_qc : rev_of R g_c_arr sl = ql) by (rewrite Hgca; cbn [pp_act_g_arr]; unfold sl, ql, gl; apply rev_of_at; lia).
      pose proof (Hstages sl Hsl) as Hsl_inv.
      assert (Hsl_wr1 : forall x, In x (ppr_stage_slots rp sl) ->
        sl_owner (es_slots st1 x) = OwnerNone /\
        forall rr re, In (rr, re) (sl_readers (es_slots st1 x)) -> rr = c /\ re <= vc1 c).
      { intros x Hx.
        unfold pp_safe_stage_inv in Hsl_inv; rewrite Hrevl, Hsl_qc, (proj2 (Nat.eqb_neq (S ql) ql) ltac:(lia)) in Hsl_inv.
        destruct Hsl_inv as (_&_& mbf' & _ & Em' & _&_&_&_&_&_&_&_&_&_&_&_&_&_&_& Hcase).
        rewrite Embfl in Em'; inversion Em'; subst mbf'.
        destruct Hcase as [(_&_&_&_&_&_&_&cvc_f&we&_&_&_&Hxall)|(Hph'&_)]; [|lia].
        destruct (Hxall x Hx) as (_ & _ & Ho & Hrd0).
        pose proof (Hown1 x Ho) as Ho1.
        assert (Hown_none : sl_owner (es_slots st1 x) = OwnerNone).
        { unfold owner_eq_wgmma in Ho1; destruct (sl_owner (es_slots st1 x)) as [| | |rds| |] eqn:Eo; try contradiction; [reflexivity|].
          exfalso; destruct Ho1 as [(r0 & Hr0 & Hocc) _].
          unfold pcrp in Hr0; cbn [pcr_n_cons pp_as_pc_rp] in Hr0.
          rewrite Ro1 in Hocc; unfold st1_base in Hocc; cbn [es_roles upd_role] in Hocc.
          destruct (Nat.eqb_spec r0 c) as [->|Hne_r].
          - unfold wgq_of, rs1 in Hocc; cbn [rs_wgmma_queue rs_wgmma_pending_smem] in Hocc; unfold occ in Hocc; cbn in Hocc; lia.
          - assert (Hr0_ci : r0 = ci) by lia; subst r0.
            destruct Hipc as (Hiq & His & _); unfold wgq_of in Hocc; rewrite Hiq, His in Hocc; unfold occ in Hocc; cbn in Hocc; lia. }
        split; [exact Hown_none|].
        destruct (Hsl1_meta x) as (_ & _ & Mred).
        intros rr re Hin. destruct (Mred rr re Hin) as [(_ & -> & ->)|Horig]; [lia|].
        rewrite Hrd0 in Horig; [destruct Horig | rewrite Hrets; cbn [pp_act_ret_s]; discriminate]. }
      unfold pp_main_inv; repeat (match goal with |- _ /\ _ => split end); try congruence; try assumption.
      + intros q0 Hq0; unfold set_prog; destruct (Nat.eqb_spec q0 c); [lia | apply Hge3; exact Hq0].
      + rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); exact Hpq.
      + rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); exact Hps.
      + rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); exact Hpr.
      + exists turn, ppc, g_c_arr, (Some sl); repeat (match goal with |- _ /\ _ => split end); try lia; try assumption.
        * eapply pp_safe_ping_preserve; [rewrite Mb1; reflexivity| |exact Hping0].
          intros q0 _; rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c) as [->|]; [cbn [rs_vc rs1]; apply vc_inc_ge | lia].
        * eapply pp_safe_ping_preserve; [rewrite Mb1; reflexivity| |exact Hping1].
          intros q0 _; rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c) as [->|]; [cbn [rs_vc rs1]; apply vc_inc_ge | lia].
        * intros m0 H1 H2 H3; rewrite Mb1; apply Hmb_none; assumption.
        * eapply pp_prod_pc_preserve_other;
            [rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); reflexivity
            |unfold set_prog, pp_prod; rewrite (proj2 (Nat.eqb_neq 2 c) ltac:(lia)); reflexivity | | exact Hppc].
          intros gp mid Heq; subst ppc.
          assert (Hsl_neq_gp : gp mod R <> sl).
          { intro Heq_gp; destruct Hppc as (_&_&Hrev0&_). rewrite Heq_gp in Hrev0.
            cbn [pp_prod_g_end] in Hrevl; rewrite <- Heq_gp, rev_of_at in Hrevl by lia. lia. }
          destruct Hppc as (_&_&Hrev0&_).
          split; [exact Hrev0 | intros x Hx; apply (Hsl1_out (gp mod R) x ltac:(apply Nat.mod_upper_bound; lia) Hsl_neq_gp Hx)].
        * intros s' Hs'. destruct (Nat.eqb_spec s' sl) as [->|Hneq'].
          -- unfold pp_safe_stage_inv in Hsl_inv |- *; fold g_p; rewrite Hrevl, Hsl_qc, (proj2 (Nat.eqb_neq (S ql) ql) ltac:(lia)) in Hsl_inv |- *.
             destruct Hsl_inv as (Hl1 & Hl2 & mbf' & mbe' & Em' & Eme' & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & Hcase).
             rewrite Embfl in Em'; inversion Em'; subst mbf'.
             destruct Hcase as [(Hph' & B1 & B2 & B3 & B4 & B5 & B6 & cvc_f & we & Hcf & Hwe & Hwenv & Hxall)|(Hph' & _)]; [|lia].
             split; [exact Hl1 | split; [exact Hl2|]].
             exists mbfl, mbe'; rewrite Mb1, Embfl, Eme'.
             repeat (match goal with |- _ /\ _ => split end); try assumption; try reflexivity.
             ++ intros q0 Hq0; rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c) as [->|];
                  [cbn [rs_vc rs1]; unfold vc1, rs; pose proof (A7 c Hq0); pose proof (vc_inc_ge c (rs_vc (es_roles st c)) pp_prod); lia | apply A7; exact Hq0].
             ++ intros Hqc0; destruct (A14 Hqc0) as [cvc_e [He _]]; exists cvc_e; split; [exact He | lia].
             ++ left; repeat (match goal with |- _ /\ _ => split end); try assumption.
                exists cvc_f, we; split; [exact Hcf | split; [exact Hwe | split; [rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_env_role c) ltac:(unfold pp_env_role; lia)); exact Hwenv|]]].
                intros x Hx; destruct (Hxall x Hx) as (Hw & Hp & Ho & _); destruct (Hsl1_meta x) as (Mw & Mp & _).
                repeat split; [congruence | congruence | apply Hown1; exact Ho | intro Hc_abs; contradiction].
          -- pose proof (Hstages s' Hs') as Hs'_inv.
             unfold pp_safe_stage_inv in Hs'_inv |- *.
             destruct Hs'_inv as (Hl1 & Hl2 & mbf' & mbe' & Em' & Eme' & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & Hcase).
             split; [exact Hl1 | split; [exact Hl2|]].
             exists mbf', mbe'; rewrite Mb1, Em', Eme'.
             repeat (match goal with |- _ /\ _ => split end); try assumption; try reflexivity.
             ++ intros q0 Hq0; rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 c) as [->|];
                  [cbn [rs_vc rs1]; unfold vc1, rs; pose proof (A7 c Hq0); pose proof (vc_inc_ge c (rs_vc (es_roles st c)) pp_prod); lia | apply A7; exact Hq0].
             ++ intros Hqc0; destruct (A14 Hqc0) as [cvc_e [He Hwr]]; exists cvc_e; split; [exact He|].
                intros Heq x Hx; rewrite Hsl1_out with (s' := s') by assumption; apply Hwr; assumption.
             ++ fold g_p; destruct (rev_of R g_p s' =? rev_of R g_c_arr s').
                ** destruct Hcase as (B1 & _ & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
                   repeat (match goal with |- _ /\ _ => split end); try assumption; [congruence|].
                   intros x Hx; destruct (B10 x Hx) as (Ho & Hp & How & Hz); rewrite Hsl1_out with (s' := s') by assumption.
                   repeat (match goal with |- _ /\ _ => split end); try assumption.
                   unfold owner_eq_wgmma in How |- *; intros r0 Hr0; rewrite (Hocc_other s' r0 x Hs' Hneq' ltac:(unfold pcrp in Hr0; cbn [pcr_n_cons pp_as_pc_rp] in Hr0; lia) Hx); exact (How r0 Hr0).
                ** destruct Hcase as [(B1 & B2 & B3 & B4 & B5 & B6 & B7 & cvc_f & we & Hcf & Hwe & Hwenv & Hxall)
                                    |(B1 & _ & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10)].
                   --- left; repeat (match goal with |- _ /\ _ => split end); try assumption.
                       exists cvc_f, we; split; [exact Hcf | split; [exact Hwe | split; [rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite (proj2 (Nat.eqb_neq pp_env_role c) ltac:(unfold pp_env_role; lia)); exact Hwenv|]]].
                       intros x Hx; destruct (Hxall x Hx) as (Hw & Hp & Ho & Hrd).
                       rewrite Hsl1_out with (s' := s') by assumption; repeat (match goal with |- _ /\ _ => split end); try assumption.
                       +++ eapply owner_eq_wgmma_ext; [|exact Ho]; intros r0 Hr0; rewrite (Hocc_other s' r0 x Hs' Hneq' ltac:(unfold pcrp in Hr0; cbn [pcr_n_cons pp_as_pc_rp] in Hr0; lia) Hx); reflexivity.
                       +++ intros _; apply Hrd; rewrite Hrets; cbn [pp_act_ret_s]; discriminate.
                   --- right; repeat (match goal with |- _ /\ _ => split end); try assumption; [congruence| |].
                       +++ destruct (match ppc with PPTma gp rem => if s' =? gp mod R then Some rem else None | _ => None end) as [rem|].
                           *** destruct B9 as (C1 & C2 & C3 & C4 & C5); repeat (match goal with |- _ /\ _ => split end); try assumption.
                               intros x Hx; rewrite Hsl1_out with (s' := s') by assumption;
                                 rewrite Ro1; unfold st1_base; cbn [es_roles upd_role];
                                 rewrite (proj2 (Nat.eqb_neq pp_prod c) ltac:(unfold pp_prod; lia)); exact (C5 x Hx).
                           *** destruct B9 as [C1 C2]; split; [exact C1 | intros x Hx; rewrite Hsl1_out with (s' := s') by assumption; exact (C2 x Hx)].
                       +++ intros r0 x Hr0 Hx; rewrite (Hocc_other s' r0 x Hs' Hneq' Hr0 Hx); exact (B10 r0 x Hr0 Hx).
        * rewrite (proj2 (Nat.ltb_lt turn (2 * T)) Hturn).
          exists CADrainArrEmpty, ipc.
          cbn [pp_act_g_arr pp_act_ret_s] in Hgca, Hrets |- *.
          split; [exact Hgca | split; [reflexivity | split; [unfold pp_act_pc_inv; fold c t base_g; repeat (match goal with |- _ /\ _ => split end); try assumption; try reflexivity |]]].
          -- intros grp0 Hin; rewrite Ro1 in Hin; unfold st1_base in Hin; cbn [es_roles upd_role rs_wgmma_queue rs1] in Hin;
               rewrite Nat.eqb_refl in Hin; destruct Hin.
          -- intros rg Hin; rewrite Ro1 in Hin; unfold st1_base in Hin; cbn [es_roles upd_role rs_wgmma_pending_regs rs1] in Hin;
               rewrite Nat.eqb_refl in Hin; destruct Hin.
          -- rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity.
          -- rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity.
          -- rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; reflexivity.
          -- exists mbfl; rewrite Mb1; split; assumption.
          -- intros x Hx; rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc rs1]; exact (Hsl_wr1 x Hx).
          -- unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
          -- eapply pp_idle_pc_preserve_other; [rewrite Ro1; unfold st1_base; cbn [es_roles upd_role]; fold c ci; rewrite (proj2 (Nat.eqb_neq ci c) ltac:(lia)); reflexivity
               |unfold set_prog; fold c ci; rewrite (proj2 (Nat.eqb_neq ci c) ltac:(lia)); reflexivity | exact Hipc].
    - (* 9. CADrainArrEmpty -> ActMbarArrive c (pp_mempty R slast) 1 false -> CADrainArrPing *)
      destruct Hapc_body as (Hcq & Hcps & Hcpr & Hrevl & [mbfl [Embfl Hphl]] & Hwrl & Hpc).
      cbn [app] in Hpc; rewrite Hpc in Hpc_eq; inversion Hpc_eq; subst a rest; clear Hpc_eq.
      set (gl := base_g + C - 1) in *. set (sl := gl mod R) in *. set (ql := gl / R) in *.
      assert (Hsl : sl < R) by (unfold sl; apply Nat.mod_upper_bound; lia).
      assert (Hgca_eq : g_c_arr = gl) by (rewrite Hgca; reflexivity).
      assert (Hsl_qc : rev_of R g_c_arr sl = ql) by (rewrite Hgca_eq; unfold sl, ql; apply rev_of_at; lia).
      pose proof (Hstages sl Hsl) as Hsl_inv.
      unfold pp_safe_stage_inv in Hsl_inv; rewrite Hrevl, Hsl_qc, (proj2 (Nat.eqb_neq (S ql) ql) ltac:(lia)) in Hsl_inv.
      destruct Hsl_inv as (_&_& mbf' & mbe & Em' & Embe & Hiaf & Hiae & Hirf & Hire & Hfnf & Hfne &
                          Hivc & Hpe & Hae & Htxe & Hise & Hce & Hpse & Hcvce & Hcase).
      rewrite Embfl in Em'; inversion Em'; subst mbf'.
      destruct Hcase as [(Hph' & Hiss_none & B2 & B3 & B4 & B5 & B6 & cvc_f & we & Hcf & Hwe & Hwenv & Hxall)|(Hph' & _)]; [|lia].
      assert (Hwf_a : act_wf st (ActMbarArrive c (pp_mempty R sl) 1 false) = true)
        by (apply (pp_act_wf_mbar_op st _ Hnr Hth); simpl; lia).
      assert (Hvis : mbar_visible_to (rs_vc (es_roles st c)) c mbe = true).
      { unfold mbar_visible_to; rewrite Hire, Hfne, (proj2 (Nat.eqb_neq c pp_prod) ltac:(unfold pp_prod; lia)); cbn [andb]; unfold vc_happens_after; apply Nat.leb_le; apply Hivc; lia. }
      assert (Hth_c : es_role_threads st c * 1 = 128) by (rewrite Hth; unfold pp_threads; lia).
      assert (Hcond : negb (Nat.eqb (es_role_threads st c * 1) 0) && mbar_visible_to (rs_vc (es_roles st c)) c mbe &&
                      (mb_arrived mbe + es_role_threads st c * 1 <=? mb_init_arrivals mbe) = true)
        by (rewrite Hth_c, Hvis, Hae, Hiae; reflexivity).
      set (vc_c := rs_vc (es_roles st c)).
      set (mb1 := mk_mbar_record (mb_init_arrivals mbe) (mb_init_role mbe) (mb_init_vc mbe) (mb_fenced_init mbe)
                    (mb_phase mbe) (mb_arrived mbe + es_role_threads st c * 1) (mb_pending_tx mbe) (mb_issued_tmas mbe)
                    (mb_completed_tmas mbe) (vc_join (mb_phase_vc mbe) vc_c) (mb_phase_slots mbe) (mb_completed_vcs mbe)).
      assert (Hmc_true : (mb_arrived mb1 =? mb_init_arrivals mb1) && (mb_pending_tx mb1 =? 0) &&
                         (mb_completed_tmas mb1 =? mb_issued_tmas mb1) = true)
        by (unfold mb1; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas];
            rewrite Hth_c, Hae, Hiae, Htxe, Hce, Hise; reflexivity).
      set (env_r := role_env st).
      set (env_ep := S (rs_vc (es_roles st env_r) env_r)).
      set (cvc_e := vc_set env_r env_ep (mb_phase_vc mb1)).
      set (mb_done := mk_mbar_record (mb_init_arrivals mb1) (mb_init_role mb1) (mb_init_vc mb1) (mb_fenced_init mb1)
                        (S (mb_phase mb1)) 0 0 0 0 vc_empty []
                        (fun p' => if Nat.eqb p' (mb_phase mb1) then Some cvc_e else mb_completed_vcs mb1 p')).
      set (st1 := upd_mbar (upd_role st env_r (set_role_vc (es_roles st env_r) (vc_set env_r env_ep (rs_vc (es_roles st env_r)))))
                    (pp_mempty R sl) mb_done).
      assert (Hstep : epoch_step st (ActMbarArrive c (pp_mempty R sl) 1 false) = Some st1).
      { rewrite epoch_step_unfold_wf by exact Hwf_a; unfold epoch_step_core; cbv zeta.
        rewrite Embe, Hcond; fold vc_c; fold mb1; unfold mbar_maybe_complete; rewrite Hmc_true.
        unfold mb1; rewrite Hpse; reflexivity. }
      split; [eapply pp_step_outcome_of_step; exact Hstep|].
      intros st' Hst'; rewrite Hstep in Hst'; inversion Hst'; subst st'; clear Hst'.
      assert (Henv_eq : env_r = pp_env_role) by (unfold env_r, role_env, pp_env_role; lia).
      assert (Hroles_user : forall r0, r0 < 3 -> es_roles st1 r0 = es_roles st r0).
      { intros r0 Hr0; unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq r0 env_r) ltac:(unfold pp_env_role in *; lia)); reflexivity. }
      assert (Henv_le : rs_vc (es_roles st pp_env_role) pp_env_role <= rs_vc (es_roles st1 pp_env_role) pp_env_role).
      { unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite <- Henv_eq, Nat.eqb_refl; cbn [rs_vc set_role_vc];
          unfold vc_set; rewrite Nat.eqb_refl; unfold env_ep; lia. }
      assert (HSgl : S gl = base_g + C) by (unfold gl; lia).
      assert (Hgl_le_gp : base_g + C <= g_p) by (pose proof (pp_rev_of_S_le_g gl g_p Hrevl); lia).
      assert (Hsl_rev_new : rev_of R (base_g + C) sl = S ql) by (rewrite <- HSgl; unfold sl, ql; apply pp_rev_of_at_same).
      assert (Hwr_cvce : forall x, In x (ppr_stage_slots rp sl) -> slot_writable_by cvc_e (es_slots st x) = true).
      { intros x Hx. destruct (Hwrl x Hx) as [Ho Hrd]. destruct (Hxall x Hx) as (Hw & _).
        unfold slot_writable_by, slot_owner_is_none, slot_writer_happens_before, slot_readers_happen_before.
        rewrite Ho, Hw; cbn [andb]; rewrite andb_true_iff; split.
        - unfold vc_happens_after, cvc_e, vc_set; rewrite Henv_eq, Nat.eqb_refl; apply Nat.leb_le; unfold env_ep; rewrite Henv_eq; lia.
        - apply forallb_forall; intros [rr re] Hin. destruct (Hrd rr re Hin) as [-> Hle].
          unfold vc_happens_after, cvc_e, vc_set, mb1; cbn [mb_phase_vc].
          rewrite (proj2 (Nat.eqb_neq c env_r) ltac:(unfold pp_env_role in *; lia)); unfold vc_join; apply Nat.leb_le; unfold vc_c; lia. }
      unfold pp_main_inv; repeat (match goal with |- _ /\ _ => split end);
        try (unfold st1; cbn [es_n_roles es_n_slots es_role_threads es_unfenced es_bars upd_mbar upd_role]; assumption);
        try (rewrite Hroles_user by (unfold pp_prod; lia); assumption).
      + intros q0 Hq0; unfold set_prog; destruct (Nat.eqb_spec q0 c); [lia | apply Hge3; exact Hq0].
      + exists turn, ppc, (base_g + C), None; repeat (match goal with |- _ /\ _ => split end); try lia; try assumption.
        * eapply pp_safe_ping_preserve; [unfold st1; cbn [es_mbars upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq (pp_mping0 R) (pp_mempty R sl)) ltac:(unfold pp_mping0, pp_mempty; lia)); reflexivity
            | intros q0 Hq0; rewrite Hroles_user by exact Hq0; lia | exact Hping0].
        * eapply pp_safe_ping_preserve; [unfold st1; cbn [es_mbars upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq (pp_mping1 R) (pp_mempty R sl)) ltac:(unfold pp_mping1, pp_mempty; lia)); reflexivity
            | intros q0 Hq0; rewrite Hroles_user by exact Hq0; lia | exact Hping1].
        * intros m0 H1 H2 H3; unfold st1; cbn [es_mbars upd_mbar upd_role]; destruct (H1 sl Hsl) as [_ Hne_e]; rewrite (proj2 (Nat.eqb_neq m0 (pp_mempty R sl)) Hne_e); apply Hmb_none; assumption.
        * eapply pp_prod_pc_preserve_other; [rewrite Hroles_user by (unfold pp_prod; lia); reflexivity
            | unfold set_prog, pp_prod; rewrite (proj2 (Nat.eqb_neq 2 c) ltac:(lia)); reflexivity | | exact Hppc].
          intros gp mid Heq; subst ppc.
          assert (Hgp_neq_sl : gp mod R <> sl).
          { intro Heq_gp; destruct Hppc as (_&_&Hrev0&_). rewrite Heq_gp, Hsl_qc in Hrev0.
            cbn [pp_prod_g_end] in Hrevl; rewrite <- Heq_gp, rev_of_at in Hrevl by lia. lia. }
          destruct Hppc as (_&_&Hrev0&_). split; [|intros; reflexivity].
          rewrite <- HSgl, pp_rev_of_at_other by (try (apply Nat.mod_upper_bound; lia); exact Hgp_neq_sl); rewrite <- Hgca_eq; exact Hrev0.
        * intros s' Hs'. destruct (Nat.eqb_spec s' sl) as [->|Hneq'].
          -- unfold pp_safe_stage_inv; fold g_p; rewrite Hrevl, Hsl_rev_new, Nat.eqb_refl.
             split; [lia | split; [lia|]].
             exists mbfl, mb_done; unfold st1; cbn [es_mbars upd_mbar upd_role].
             rewrite (proj2 (Nat.eqb_neq (pp_mfull sl) (pp_mempty R sl)) ltac:(unfold pp_mfull, pp_mempty; lia)), Nat.eqb_refl, Embfl; fold st1.
             unfold mb_done, mb1; cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_slots mb_completed_vcs].
             rewrite Hpe.
             repeat (match goal with |- _ /\ _ => split end); try assumption; try reflexivity; try discriminate; try lia.
             ++ intros q0 Hq0; rewrite Hroles_user by exact Hq0; apply Hivc; exact Hq0.
             ++ intros _; exists cvc_e; replace (S ql - 1) with ql by lia; rewrite Nat.eqb_refl; split; [reflexivity|].
                intros _ x Hx; exact (Hwr_cvce x Hx).
             ++ intros _; exists cvc_f; replace (S ql - 1) with ql by lia; exact Hcf.
             ++ intros x Hx; destruct (Hwrl x Hx) as [Ho _]; destruct (Hxall x Hx) as (_ & Hp & How & _).
                change (es_slots st1 x) with (es_slots st x).
                repeat (match goal with |- _ /\ _ => split end); [exact Ho | rewrite Hp; discriminate | | lia].
                rewrite <- Ho. unfold owner_eq_wgmma in How |- *; rewrite Ho in How |- *.
                intros r0 Hr0; rewrite Hroles_user by (unfold pcrp in Hr0; cbn [pcr_n_cons pp_as_pc_rp] in Hr0; lia); exact (How r0 Hr0).
          -- assert (Hs'_rev : rev_of R (base_g + C) s' = rev_of R g_c_arr s')
               by (rewrite <- HSgl, Hgca_eq; apply pp_rev_of_at_other; assumption).
             pose proof (Hstages s' Hs') as Hs'_inv.
             unfold pp_safe_stage_inv in Hs'_inv |- *; fold g_p; rewrite Hs'_rev.
             destruct Hs'_inv as (Hl1 & Hl2 & mbf0 & mbe0 & Em0 & Eme0 & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & Hcase0).
             split; [exact Hl1 | split; [exact Hl2|]].
             exists mbf0, mbe0; unfold st1; cbn [es_mbars upd_mbar upd_role].
             rewrite (proj2 (Nat.eqb_neq (pp_mfull s') (pp_mempty R sl)) ltac:(unfold pp_mfull, pp_mempty; lia)),
                     (proj2 (Nat.eqb_neq (pp_mempty R s') (pp_mempty R sl)) ltac:(unfold pp_mempty; lia)), Em0, Eme0; fold st1.
             repeat (match goal with |- _ /\ _ => split end); try assumption; try reflexivity.
             ++ intros q0 Hq0; rewrite Hroles_user by exact Hq0; apply A7; exact Hq0.
             ++ fold g_p; change (es_slots st1) with (es_slots st); destruct (rev_of R g_p s' =? rev_of R g_c_arr s').
                ** destruct Hcase0 as (C1 & _ & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10).
                   repeat (match goal with |- _ /\ _ => split end); try assumption; [discriminate|].
                   intros x Hx; destruct (C10 x Hx) as (Ho & Hp & How & Hz); repeat (match goal with |- _ /\ _ => split end); try assumption.
                   unfold owner_eq_wgmma in How |- *; intros r0 Hr0; rewrite Hroles_user by (unfold pcrp in Hr0; cbn [pcr_n_cons pp_as_pc_rp] in Hr0; lia); exact (How r0 Hr0).
                ** destruct Hcase0 as [(C1 & C2 & C3 & C4 & C5 & C6 & C7 & cvc0 & we0 & Hcf0 & Hwe0 & Hwenv0 & Hx0)
                                      |(C1 & _ & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10)].
                   --- left; repeat (match goal with |- _ /\ _ => split end); try assumption.
                       exists cvc0, we0; repeat (match goal with |- _ /\ _ => split end); [exact Hcf0 | exact Hwe0 | lia|].
                       intros x Hx; destruct (Hx0 x Hx) as (Hw & Hp & How & Hrd); repeat (match goal with |- _ /\ _ => split end); try assumption.
                       +++ eapply owner_eq_wgmma_ext; [|exact How]; intros r0 Hr0; rewrite Hroles_user by (unfold pcrp in Hr0; cbn [pcr_n_cons pp_as_pc_rp] in Hr0; lia); reflexivity.
                       +++ intros _; apply Hrd; rewrite Hrets; cbn [pp_act_ret_s]; fold gl sl; congruence.
                   --- right; repeat (match goal with |- _ /\ _ => split end); try assumption; [discriminate| |].
                       +++ destruct (match ppc with PPTma gp rem => if s' =? gp mod R then Some rem else None | _ => None end);
                             [destruct C9 as (D1&D2&D3&D4&D5); repeat (match goal with |- _ /\ _ => split end); try assumption; intros x Hx; rewrite Hroles_user by (unfold pp_prod; lia); exact (D5 x Hx)
                             |exact C9].
                       +++ intros r0 x Hr0 Hx; rewrite Hroles_user by lia; exact (C10 r0 x Hr0 Hx).
        * rewrite (proj2 (Nat.ltb_lt turn (2 * T)) Hturn).
          exists CADrainArrPing, ipc; cbn [pp_act_g_arr pp_act_ret_s].
          split; [reflexivity | split; [reflexivity | split; [unfold pp_act_pc_inv; fold c t base_g; repeat (match goal with |- _ /\ _ => split end); try (rewrite Hroles_user by lia; assumption) |]]].
          -- unfold set_prog; rewrite Nat.eqb_refl; reflexivity.
          -- eapply pp_idle_pc_preserve_other; [apply Hroles_user; lia | unfold set_prog; fold c ci; rewrite (proj2 (Nat.eqb_neq ci c) ltac:(lia)); reflexivity | exact Hipc].
    - (* 10. CADrainArrPing -> ActMbarArrive c (pp_ping_of c) 1 false -> turn := S turn! *)
      destruct Hapc_body as (Hcq & Hcps & Hcpr & Hpc).
      cbn [app] in Hpc; rewrite Hpc in Hpc_eq; inversion Hpc_eq; subst a rest; clear Hpc_eq.
      (* Extract ping mbarrier for c *)
      assert (Hping_c : exists mb,
        es_mbars st (pp_ping_of c) = Some mb /\
        mb_init_arrivals mb = 128 /\ mb_init_role mb = pp_prod /\ mb_fenced_init mb = true /\
        (forall r0, r0 < 3 -> mb_init_vc mb pp_prod <= rs_vc (es_roles st r0) pp_prod) /\
        mb_phase mb = (if c =? 0 then (turn + 1) / 2 else turn / 2) /\
        mb_arrived mb = 0 /\ mb_pending_tx mb = 0 /\
        mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\ mb_phase_slots mb = []).
      { destruct (Nat.eqb_spec c 0) as [Hc0|Hc1]; [unfold pp_ping_of; rewrite Hc0; cbn [Nat.eqb]; destruct Hping0 as [mb Hmb]; exists mb; tauto
        |assert (Hc_eq1 : c = 1) by lia; unfold pp_ping_of; rewrite Hc_eq1; cbn [Nat.eqb]; destruct Hping1 as [mb Hmb]; exists mb; tauto]. }
      destruct Hping_c as [mb (Emb & Hia & Hir & Hfn & Hivc & Hph & Har & Htx & His & Hcm & Hpsl)].
      assert (Hwf_a : act_wf st (ActMbarArrive c (pp_ping_of c) 1 false) = true)
        by (apply (pp_act_wf_mbar_op st _ Hnr Hth); simpl; lia).
      assert (Hvis : mbar_visible_to (rs_vc (es_roles st c)) c mb = true).
      { unfold mbar_visible_to; rewrite Hir, Hfn, (proj2 (Nat.eqb_neq c pp_prod) ltac:(unfold pp_prod; lia)); cbn [andb]; unfold vc_happens_after; apply Nat.leb_le; apply Hivc; lia. }
      assert (Hth_c : es_role_threads st c * 1 = 128) by (rewrite Hth; unfold pp_threads; lia).
      assert (Hcond : negb (Nat.eqb (es_role_threads st c * 1) 0) && mbar_visible_to (rs_vc (es_roles st c)) c mb &&
                      (mb_arrived mb + es_role_threads st c * 1 <=? mb_init_arrivals mb) = true)
        by (rewrite Hth_c, Hvis, Har, Hia; reflexivity).
      set (mb1 := mk_mbar_record (mb_init_arrivals mb) (mb_init_role mb) (mb_init_vc mb) (mb_fenced_init mb)
                    (mb_phase mb) (mb_arrived mb + es_role_threads st c * 1) (mb_pending_tx mb) (mb_issued_tmas mb)
                    (mb_completed_tmas mb) (vc_join (mb_phase_vc mb) (rs_vc (es_roles st c))) (mb_phase_slots mb) (mb_completed_vcs mb)).
      assert (Hmc_true : (mb_arrived mb1 =? mb_init_arrivals mb1) && (mb_pending_tx mb1 =? 0) &&
                         (mb_completed_tmas mb1 =? mb_issued_tmas mb1) = true)
        by (unfold mb1; cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas mb_issued_tmas];
            rewrite Hth_c, Har, Hia, Htx, Hcm, His; reflexivity).
      set (env_r := role_env st).
      set (env_ep := S (rs_vc (es_roles st env_r) env_r)).
      set (cvc_p := vc_set env_r env_ep (mb_phase_vc mb1)).
      set (mb_done := mk_mbar_record (mb_init_arrivals mb1) (mb_init_role mb1) (mb_init_vc mb1) (mb_fenced_init mb1)
                        (S (mb_phase mb1)) 0 0 0 0 vc_empty []
                        (fun p' => if Nat.eqb p' (mb_phase mb1) then Some cvc_p else mb_completed_vcs mb1 p')).
      set (st1 := upd_mbar (upd_role st env_r (set_role_vc (es_roles st env_r) (vc_set env_r env_ep (rs_vc (es_roles st env_r)))))
                    (pp_ping_of c) mb_done).
      assert (Hstep : epoch_step st (ActMbarArrive c (pp_ping_of c) 1 false) = Some st1).
      { rewrite epoch_step_unfold_wf by exact Hwf_a; unfold epoch_step_core; cbv zeta.
        rewrite Emb, Hcond; fold mb1; unfold mbar_maybe_complete; rewrite Hmc_true.
        unfold mb1; rewrite Hpsl; reflexivity. }
      split; [eapply pp_step_outcome_of_step; exact Hstep|].
      intros st' Hst'; rewrite Hstep in Hst'; inversion Hst'; subst st'; clear Hst'.
      assert (Henv_eq : env_r = pp_env_role) by (unfold env_r, role_env, pp_env_role; lia).
      assert (Hroles_user : forall r0, r0 < 3 -> es_roles st1 r0 = es_roles st r0).
      { intros r0 Hr0; unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq r0 env_r) ltac:(unfold pp_env_role in *; lia)); reflexivity. }
      assert (Henv_le : rs_vc (es_roles st pp_env_role) pp_env_role <= rs_vc (es_roles st1 pp_env_role) pp_env_role).
      { unfold st1; cbn [es_roles upd_mbar upd_role]; rewrite <- Henv_eq, Nat.eqb_refl; cbn [rs_vc set_role_vc];
          unfold vc_set; rewrite Nat.eqb_refl; unfold env_ep; lia. }
      assert (Hturn_div :
        (c = 0 -> (S turn + 1) / 2 = S ((turn + 1) / 2) /\ S turn / 2 = turn / 2 /\ (turn + 1) / 2 = t) /\
        (c = 1 -> (S turn + 1) / 2 = (turn + 1) / 2 /\ S turn / 2 = S (turn / 2) /\ (turn + 1) / 2 = S t)).
      { pose proof (Nat.div_mod turn 2 ltac:(lia)) as Hdm; fold c t in Hdm. split; intro Hce.
        - assert (H1 : (turn + 1) / 2 = t) by (symmetry; eapply Nat.div_unique with (r := 1); lia).
          assert (H2 : (S turn + 1) / 2 = S t) by (symmetry; eapply Nat.div_unique with (r := 0); lia).
          assert (H3 : S turn / 2 = t) by (symmetry; eapply Nat.div_unique with (r := 1); lia). lia.
        - assert (H1 : (turn + 1) / 2 = S t) by (symmetry; eapply Nat.div_unique with (r := 0); lia).
          assert (H2 : (S turn + 1) / 2 = S t) by (symmetry; eapply Nat.div_unique with (r := 1); lia).
          assert (H3 : S turn / 2 = S t) by (symmetry; eapply Nat.div_unique with (r := 0); lia). lia. }
      destruct Hturn_div as [Hd0 Hd1].
      (* New idle PC for consumer c at S t *)
      assert (Hnew_idle_c : exists ipc_c,
        pp_idle_pc_inv st1 (set_prog p c (ppt_epi (pp_tile P c t) ++ pp_cons_tiles_from c (S t) ++ pp_role_tail rp P c)) c (S t) ipc_c).
      { destruct (le_lt_dec T (S t)) as [Htdone|Htmore].
        - assert (Hst_T : S t = T) by lia. rewrite Hst_T.
          apply (pp_idle_after_tail_pre st1 _ c (ppt_epi (pp_tile P c t) ++ pp_tail_pre P c));
            try (rewrite Hroles_user by lia; assumption); try exact Hc2.
          + rewrite forallb_app, andb_true_iff; split.
            * destruct (Htl_ok c t Hc2 HtT) as (_&Hepi&_); exact Hepi.
            * apply Htpre_ok; lia.
          + unfold set_prog; rewrite Nat.eqb_refl, pp_cons_tiles_from_done. unfold pp_role_tail; rewrite <- !app_assoc; reflexivity.
        - exists (CIWait (ppt_epi (pp_tile P c t) ++ ppt_pre (pp_tile P c (S t)))).
          unfold pp_idle_pc_inv; repeat (match goal with |- _ /\ _ => split end); try (rewrite Hroles_user by lia; assumption); try exact Htmore; try lia.
          + rewrite forallb_app, andb_true_iff; split.
            * destruct (Htl_ok c t Hc2 HtT) as (_&Hepi&_); exact Hepi.
            * destruct (Htl_ok c (S t) Hc2 Htmore) as [Hpre' _]; exact Hpre'.
          + unfold set_prog; rewrite Nat.eqb_refl, pp_cons_tiles_from_unfold by exact Htmore.
            unfold pp_cons_tile_acts; cbv zeta; fold R C.
            destruct (Nat.eqb_spec c 0) as [Hc0|Hc1]; [rewrite Hc0 | assert (Hc_eq1 : c = 1) by lia; rewrite Hc_eq1];
              unfold pp_ping_of; cbn [Nat.sub Nat.eqb Nat.ltb]; rewrite <- !app_assoc; reflexivity. }
      destruct Hnew_idle_c as [ipc_c Hipc_c].
      unfold pp_main_inv; repeat (match goal with |- _ /\ _ => split end);
        try (unfold st1; cbn [es_n_roles es_n_slots es_role_threads es_unfenced es_bars upd_mbar upd_role]; assumption);
        try (rewrite Hroles_user by (unfold pp_prod; lia); assumption).
      + intros q0 Hq0; unfold set_prog; destruct (Nat.eqb_spec q0 c); [lia | apply Hge3; exact Hq0].
      + exists (S turn), ppc, g_c_arr, None.
        repeat (match goal with |- _ /\ _ => split end); try lia; try assumption.
        * (* ping0 at (S turn + 1)/2 *)
          destruct (Nat.eqb_spec c 0) as [Hc0|Hc1].
          -- destruct (Hd0 Hc0) as (Ha & _ & _); rewrite Ha.
             assert (Hmb_st1 : es_mbars st1 (pp_mping0 R) = Some mb_done)
               by (unfold st1; cbn [es_mbars upd_mbar upd_role]; unfold pp_ping_of; rewrite Hc0; cbn [Nat.eqb]; rewrite Nat.eqb_refl; reflexivity).
             exists mb_done; rewrite Hmb_st1.
             unfold mb_done, mb1; cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_slots mb_completed_vcs].
             rewrite Hph.
             repeat (match goal with |- _ /\ _ => split end); try assumption; try reflexivity; try lia.
             ++ intros q0 Hq0; rewrite Hroles_user by exact Hq0; apply Hivc; exact Hq0.
             ++ intros _; exists cvc_p; replace (S ((turn + 1) / 2) - 1) with ((turn + 1) / 2) by lia; rewrite Nat.eqb_refl; reflexivity.
          -- assert (Hc_eq1 : c = 1) by lia; destruct (Hd1 Hc_eq1) as (Ha & _ & _); rewrite Ha.
             eapply pp_safe_ping_preserve; [unfold st1; cbn [es_mbars upd_mbar upd_role]; unfold pp_ping_of; rewrite Hc_eq1; cbn [Nat.eqb];
               rewrite (proj2 (Nat.eqb_neq (pp_mping0 R) (pp_mping1 R)) ltac:(unfold pp_mping0, pp_mping1; lia)); reflexivity
               | intros q0 Hq0; rewrite Hroles_user by exact Hq0; lia | exact Hping0].
        * (* ping1 at S turn / 2 *)
          destruct (Nat.eqb_spec c 0) as [Hc0|Hc1].
          -- destruct (Hd0 Hc0) as (_ & Hb & _); rewrite Hb.
             eapply pp_safe_ping_preserve; [unfold st1; cbn [es_mbars upd_mbar upd_role]; unfold pp_ping_of; rewrite Hc0; cbn [Nat.eqb];
               rewrite (proj2 (Nat.eqb_neq (pp_mping1 R) (pp_mping0 R)) ltac:(unfold pp_mping0, pp_mping1; lia)); reflexivity
               | intros q0 Hq0; rewrite Hroles_user by exact Hq0; lia | exact Hping1].
          -- assert (Hc_eq1 : c = 1) by lia; destruct (Hd1 Hc_eq1) as (_ & Hb & _); rewrite Hb.
             assert (Hmb_st1 : es_mbars st1 (pp_mping1 R) = Some mb_done)
               by (unfold st1; cbn [es_mbars upd_mbar upd_role]; unfold pp_ping_of; rewrite Hc_eq1; cbn [Nat.eqb]; rewrite Nat.eqb_refl; reflexivity).
             exists mb_done; rewrite Hmb_st1.
             unfold mb_done, mb1; cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_slots mb_completed_vcs].
             rewrite Hph.
             repeat (match goal with |- _ /\ _ => split end); try assumption; try reflexivity; try lia.
             ++ intros q0 Hq0; rewrite Hroles_user by exact Hq0; apply Hivc; exact Hq0.
             ++ intros _; exists cvc_p; replace (S (turn / 2) - 1) with (turn / 2) by lia; rewrite Nat.eqb_refl; reflexivity.
        * intros m0 H1 H2 H3; unfold st1; cbn [es_mbars upd_mbar upd_role].
          assert (Hneq_p : m0 <> pp_ping_of c) by (unfold pp_ping_of; destruct (c =? 0); assumption).
          rewrite (proj2 (Nat.eqb_neq m0 (pp_ping_of c)) Hneq_p); apply Hmb_none; assumption.
        * eapply pp_prod_pc_preserve_other; [rewrite Hroles_user by (unfold pp_prod; lia); reflexivity
            | unfold set_prog, pp_prod; rewrite (proj2 (Nat.eqb_neq 2 c) ltac:(lia)); reflexivity | | exact Hppc].
          intros gp mid Heq; subst ppc; destruct Hppc as (_&_&Hrev0&_); split; [exact Hrev0 | intros; reflexivity].
        * intros s' Hs'.
          eapply (pp_safe_stage_preserve st); [ | | intros; reflexivity | intros q0 Hq0; rewrite Hroles_user by exact Hq0; lia
            | intros q0; rewrite Hroles_user by (unfold pp_prod; lia); lia | exact Henv_le
            | intros r0 x Hr0 _; rewrite Hroles_user by lia; reflexivity | cbn [pp_act_ret_s] in Hrets; rewrite <- Hrets; exact (Hstages s' Hs')].
          -- unfold st1; cbn [es_mbars upd_mbar upd_role]; unfold pp_ping_of; destruct (c =? 0);
               [rewrite (proj2 (Nat.eqb_neq (pp_mfull s') (pp_mping0 R)) ltac:(unfold pp_mfull, pp_mping0; lia)); reflexivity
               |rewrite (proj2 (Nat.eqb_neq (pp_mfull s') (pp_mping1 R)) ltac:(unfold pp_mfull, pp_mping1; lia)); reflexivity].
          -- unfold st1; cbn [es_mbars upd_mbar upd_role]; unfold pp_ping_of; destruct (c =? 0);
               [rewrite (proj2 (Nat.eqb_neq (pp_mempty R s') (pp_mping0 R)) ltac:(unfold pp_mempty, pp_mping0; lia)); reflexivity
               |rewrite (proj2 (Nat.eqb_neq (pp_mempty R s') (pp_mping1 R)) ltac:(unfold pp_mempty, pp_mping1; lia)); reflexivity].
        * destruct (Nat.ltb_spec (S turn) (2 * T)) as [Hst_lt|Hst_done].
          -- (* Next turn S turn < 2*T: ci becomes active at CAWait, c becomes idle at S t! *)
             assert (Hst_mod : S turn mod 2 = ci).
             { pose proof (Nat.div_mod turn 2 ltac:(lia)) as Hdm; fold c t in Hdm.
               destruct (Nat.eqb_spec c 0) as [Hc0|Hc1].
               - assert (Hci1 : ci = 1) by lia; rewrite Hci1; symmetry; eapply Nat.mod_unique with (q := t); lia.
               - assert (Hc_eq1 : c = 1) by lia; assert (Hci0 : ci = 0) by lia; rewrite Hci0; symmetry; eapply Nat.mod_unique with (q := S t); lia. }
             assert (Hst_c_next : 1 - S turn mod 2 = c) by (rewrite Hst_mod; lia).
             assert (Hti_eq : (if ci =? 0 then (turn + 1) / 2 else turn / 2) = S turn / 2).
             { destruct (Nat.eqb_spec c 0) as [Hc0|Hc1];
                 [assert (Hci1 : ci = 1) by lia; rewrite Hci1; cbn [Nat.eqb]; destruct (Hd0 Hc0) as (_&Hb&_); lia
                 |assert (Hc_eq1 : c = 1) by lia; assert (Hci0 : ci = 0) by lia; rewrite Hci0; cbn [Nat.eqb]; destruct (Hd1 Hc_eq1) as (_&Hb&Hst); lia]. }
             assert (Htc_next : (if c =? 0 then (S turn + 1) / 2 else S turn / 2) = S t).
             { destruct (Nat.eqb_spec c 0) as [Hc0|Hc1];
                 [destruct (Hd0 Hc0) as (Ha&_&Ht0); lia
                 |assert (Hc_eq1 : c = 1) by lia; destruct (Hd1 Hc_eq1) as (_&Hb&_); lia]. }
             (* Since S turn < 2*T, S turn / 2 < T, so ipc MUST be CIWait pre_i! *)
             assert (Hti_lt : S turn / 2 < T) by (apply Nat.Div0.div_lt_upper_bound; lia).
             fold t in Hti_eq; rewrite Hti_eq in Hipc.
             destruct ipc as [pre_i|pre_i| |post_i];
               try (destruct Hipc as (_&_&_&Habs&_); lia).
             destruct Hipc as (Hiq & Hisp & Hipr & _ & Hsc_i & _ & Hpi).
             exists (CAWait pre_i), ipc_c.
             split; [rewrite Hgca; cbn [pp_act_g_arr]; unfold base_g; lia | split; [reflexivity | split; [unfold pp_act_pc_inv; rewrite Hst_mod; repeat (match goal with |- _ /\ _ => split end) | rewrite Hst_c_next, Htc_next; exact Hipc_c]]].
             ++ intros grp0 Hin; rewrite Hroles_user in Hin by lia; rewrite Hiq in Hin; destruct Hin.
             ++ intros rg Hin; rewrite Hroles_user in Hin by lia; rewrite Hipr in Hin; destruct Hin.
             ++ lia.
             ++ exact Hsc_i.
             ++ rewrite Hroles_user by lia; exact Hiq.
             ++ rewrite Hroles_user by lia; exact Hisp.
             ++ rewrite Hroles_user by lia; exact Hipr.
             ++ unfold set_prog; fold c ci; rewrite (proj2 (Nat.eqb_neq ci c) ltac:(lia)); rewrite Hpi.
                assert (Hbg_eq : (2 * (S turn / 2) + ci) * C = S turn * C).
                { pose proof (Nat.div_mod (S turn) 2 ltac:(lia)); rewrite Hst_mod in *; lia. }
                rewrite Hbg_eq, Nat.sub_0_r. reflexivity.
          -- (* S turn = 2*T: both consumers are now idle at T! *)
             assert (Hst_2T : S turn = 2 * T) by lia.
             assert (Hc_eq1 : c = 1).
             { pose proof (Nat.div_mod turn 2 ltac:(lia)) as Hdm; fold c t in Hdm; lia. }
             assert (Hci_eq0 : ci = 0) by lia.
             assert (Hst_T : S t = T).
             { pose proof (Nat.div_mod turn 2 ltac:(lia)) as Hdm; fold c t in Hdm; lia. }
             assert (Hgca_N : g_c_arr = N) by (rewrite Hgca; cbn [pp_act_g_arr]; unfold base_g, N, pp_total_chunks; lia).
             split; [exact Hgca_N | split; [reflexivity|]].
             exists ipc, ipc_c.
             rewrite Hci_eq0 in Hipc; cbn [Nat.eqb] in Hipc.
             assert (Hti0_T : (turn + 1) / 2 = T) by (destruct (Hd1 Hc_eq1) as (_&_&Ha); lia).
             rewrite Hti0_T in Hipc.
             split.
             ++ eapply pp_idle_pc_preserve_other; [apply Hroles_user; lia | unfold set_prog; rewrite (proj2 (Nat.eqb_neq 0 c) ltac:(lia)); reflexivity | exact Hipc].
             ++ rewrite Hc_eq1, Hst_T in Hipc_c |- *; exact Hipc_c.
  Qed.

  Lemma pp_main_step : forall st p a p',
    pp_main_inv st p ->
    bridge_ready st p a p' ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> pp_main_inv st' p').
  Proof.
    intros st p a p' Hinv Hrd.
    inversion Hrd as [r ? rest H H0|b ps nt H H0|ps nt H H0|m mb H H0]; subst.
    - (* ReadyRole *)
      destruct (le_lt_dec 3 r) as [Hr3|Hrlt3].
      + destruct Hinv as (_&_&_&_&_&Hge3&_). rewrite (Hge3 r Hr3) in H; discriminate.
      + destruct (le_lt_dec 2 r) as [Hr2|Hrc].
        * assert (Hr : r = pp_prod) by (unfold pp_prod; lia); subst r.
          exact (pp_main_step_prod st p a rest Hinv H H0).
        * (* Consumer r < 2: active or idle? *)
          destruct Hinv as (Hnr & Hns & Hth & Hunf & Hbar0 & Hge3 & Hpq & Hps & Hpr &
                            turn & ppc & g_c_arr & ret_s & Hturn & Hgc_le & Hgp_le & Hping0 & Hping1 & Hmb_none & Hppc & Hstages & Hcons).
          assert (Hinv_re : pp_main_inv st p).
          { unfold pp_main_inv; repeat (match goal with |- _ /\ _ => split end); try assumption.
            exists turn, ppc, g_c_arr, ret_s; repeat (match goal with |- _ /\ _ => split end); assumption. }
          destruct (Nat.ltb_spec turn (2 * T)) as [HltT|HdoneT].
          -- destruct Hcons as (apc & ipc & Hgca & Hrets & Hapc & Hipc).
             destruct (Nat.eqb_spec r (turn mod 2)) as [->|Hneq_c].
             ++ eapply pp_main_step_act; eassumption.
             ++ assert (Hr_ci : r = 1 - turn mod 2) by (pose proof (Nat.mod_upper_bound turn 2 ltac:(lia)); lia).
                eapply pp_main_step_idle; [exact Hinv_re | exact Hrc | exact H | exact H0|].
                exists turn, ppc, g_c_arr, ret_s; repeat (match goal with |- _ /\ _ => split end); try assumption.
                rewrite (proj2 (Nat.ltb_lt turn (2 * T)) HltT); split; [exact Hr_ci|].
                exists apc, ipc; repeat (match goal with |- _ /\ _ => split end); try assumption. rewrite Hr_ci; exact Hipc.
          -- destruct Hcons as (Hgca & Hrets & ipc0 & ipc1 & Hipc0 & Hipc1).
             eapply pp_main_step_idle; [exact Hinv_re | exact Hrc | exact H | exact H0|].
             exists turn, ppc, g_c_arr, ret_s; repeat (match goal with |- _ /\ _ => split end); try assumption.
             rewrite (proj2 (Nat.ltb_ge turn (2 * T)) HdoneT); repeat (match goal with |- _ /\ _ => split end); try assumption.
             exists ipc0, ipc1; split; assumption.
    - (* ReadyBar *)
      exact (pp_main_step_bar st p b ps nt Hinv H H0).
    - (* ReadyCluster: impossible because no role ever has head ActClusterSync *)
      destruct Hinv as (_&_&_&_&_&Hge3&_&_&_& turn & ppc & g_c_arr & ret_s & _&_&_&_&_&_& Hppc & _ & Hcons).
      destruct ps as [|r0 ps']; [contradiction|].
      destruct (H0 r0 (or_introl eq_refl)) as [rest Hr].
      destruct (le_lt_dec 3 r0) as [H3|Hlt3]; [rewrite Hge3 in Hr by exact H3; discriminate|].
      destruct (le_lt_dec 2 r0) as [H2|Hrc].
      + assert (r0 = pp_prod) by (unfold pp_prod; lia); subst r0.
        destruct ppc as [gp pre|gp mid|gp rem|gp post|pre| |post]; unfold pp_prod_pc_inv in Hppc.
        * destruct Hppc as (_ & Hsc & Hpp); destruct pre as [|a0 r']; [rewrite Hpp in Hr; discriminate|];
            rewrite Hpp in Hr; inversion Hr; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
        * destruct Hppc as (_ & Hsc & _ & _ & Hpp); destruct mid as [|a0 r']; [rewrite Hpp in Hr; discriminate|];
            rewrite Hpp in Hr; inversion Hr; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
        * destruct Hppc as (_ & Hne & Hpp); destruct rem; [contradiction | rewrite Hpp in Hr; discriminate].
        * destruct Hppc as (_ & Hne & Hsc & Hpp); destruct post as [|a0 r']; [contradiction|];
            rewrite Hpp in Hr; inversion Hr; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
        * destruct Hppc as (Hne & Hsc & Hpp); destruct pre as [|a0 r']; [contradiction|];
            rewrite Hpp in Hr; inversion Hr; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
        * destruct Hppc as (_ & Hpp); rewrite Hpp in Hr; discriminate.
        * destruct Hppc as (Hsc & Hpp); destruct post as [|a0 r']; [rewrite Hpp in Hr; discriminate|];
            rewrite Hpp in Hr; inversion Hr; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
      + assert (Hidle_nc : forall c ti ipc, pp_idle_pc_inv st p c ti ipc -> p c = ActClusterSync (r0 :: ps') nt :: rest -> False).
        { intros c ti ipc (_&_&_&Hi) Hpc; destruct ipc as [pre|pre| |post].
          - destruct Hi as (_ & Hsc & _ & Hp); destruct pre as [|a0 r']; [rewrite Hp in Hpc; discriminate|];
              rewrite Hp in Hpc; inversion Hpc; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
          - destruct Hi as (_ & Hne & Hsc & Hp); destruct pre as [|a0 r']; [contradiction|];
              rewrite Hp in Hpc; inversion Hpc; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
          - destruct Hi as (_ & _ & Hp); rewrite Hp in Hpc; discriminate.
          - destruct Hi as (_ & Hsc & Hp); destruct post as [|a0 r']; [rewrite Hp in Hpc; discriminate|];
              rewrite Hp in Hpc; inversion Hpc; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate. }
        exfalso; destruct (turn <? 2 * T).
        * destruct Hcons as (apc & ipc & _ & _ & (_&_&Hapc) & Hipc).
          destruct (Nat.eqb_spec r0 (turn mod 2)) as [Heqc|Hneqc].
          -- rewrite <- Heqc in Hapc. destruct apc as [pre|ck pre|ck|ck iss|ck mid|ck|ck| | |].
             ++ destruct Hapc as (_ & Hsc & _&_&_&Hp); destruct pre as [|a0 r']; [rewrite Hp in Hr; discriminate|];
                  rewrite Hp in Hr; inversion Hr; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
             ++ destruct Hapc as (_ & Hsc & _&_&_&Hp); destruct pre as [|a0 r']; [rewrite Hp in Hr; discriminate|];
                  rewrite Hp in Hr; inversion Hr; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; destruct (ck =? 0); discriminate.
             ++ destruct Hapc as (_&_&_&_&_&_&_&Hp); rewrite Hp in Hr; discriminate.
             ++ destruct Hapc as (_ & Hiss & _&_&_&_&_&_&Hp); destruct iss as [|a0 r']; [rewrite Hp in Hr; discriminate|];
                  rewrite Hp in Hr; inversion Hr; subst a0; cbn [forallb] in Hiss; apply andb_prop in Hiss as [Ha _]; discriminate.
             ++ destruct Hapc as (_ & Hne & Hsc & _&_&_&_&_&_&Hp); destruct mid as [|a0 r']; [contradiction|];
                  rewrite Hp in Hr; inversion Hr; subst a0; cbn [forallb] in Hsc; apply andb_prop in Hsc as [Ha _]; discriminate.
             ++ destruct Hapc as (_&_&_&_&_&_&_&_&_&_&_&Hp); rewrite Hp in Hr; discriminate.
             ++ destruct Hapc as (_&_&_&_&_&_&_&_&_&_&_&Hp); rewrite Hp in Hr; discriminate.
             ++ destruct Hapc as (_&_&_&_&_&_&Hp); rewrite Hp in Hr; discriminate.
             ++ destruct Hapc as (_&_&_&_&_&_&Hp); rewrite Hp in Hr; discriminate.
             ++ destruct Hapc as (_&_&_&Hp); rewrite Hp in Hr; discriminate.
          -- assert (Hr0_ci : r0 = 1 - turn mod 2) by (pose proof (Nat.mod_upper_bound turn 2 ltac:(lia)); lia).
             rewrite <- Hr0_ci in Hipc. exact (Hidle_nc _ _ _ Hipc Hr).
        * destruct Hcons as (_ & _ & ipc0 & ipc1 & Hipc0 & Hipc1).
          destruct r0 as [|[|r0']]; [exact (Hidle_nc _ _ _ Hipc0 Hr) | exact (Hidle_nc _ _ _ Hipc1 Hr) | lia].
    - (* ReadyTma *)
      exact (pp_main_step_tma st p' m mb Hinv H H0).
  Qed.

  Lemma pp_safe_step : forall st p a p',
    pp_safe_inv st p ->
    bridge_ready st p a p' ->
    epoch_step_outcome st a <> StepErr /\
    (forall st', epoch_step st a = Some st' -> pp_safe_inv st' p').
  Proof.
    intros st p a p' [Hi|Hm] Hrd.
    - exact (pp_init_step st p a p' Hi Hrd).
    - destruct (pp_main_step st p a p' Hm Hrd) as [Hok Hnxt].
      split; [exact Hok | intros st' Hst'; right; exact (Hnxt st' Hst')].
  Qed.

  Lemma pp_safe_inv_sched : forall acts st p,
    bridge_sched (pp_st0 rp) (pp_progs rp P) acts st p ->
    pp_safe_inv st p.
  Proof.
    intros acts st p Hsc.
    assert (Hgen : forall st0 p0 acts0 st1 p1,
      bridge_sched st0 p0 acts0 st1 p1 -> pp_safe_inv st0 p0 -> pp_safe_inv st1 p1).
    { induction 1 as [st0 p0 | st0 p0 a st1 p1 acts0 st2 p2 Hrd Hst Hsc' IH]; intros Hinv; [exact Hinv|].
      apply IH. destruct (pp_safe_step st0 p0 a p1 Hinv Hrd) as [_ Hnxt]. exact (Hnxt st1 Hst). }
    eapply Hgen; [exact Hsc | left; exact pp_init_inv_0].
  Qed.

  (** Arbitrary-interleaving safety: no reachable schedule ever hits [StepErr]. *)
  Theorem pp_program_safe : bridge_safe (pp_st0 rp) (pp_progs rp P).
  Proof.
    intros acts st p a p' Hsc Hrd.
    pose proof (pp_safe_inv_sched acts st p Hsc) as Hinv.
    destruct (pp_safe_step st p a p' Hinv Hrd) as [Hok _]. exact Hok.
  Qed.

  (** Combined protocol soundness: arbitrary-interleaving safety AND thread-phased liveness. *)
  Theorem pp_program_sound :
    bridge_safe (pp_st0 rp) (pp_progs rp P) /\
    thread_phased (pp_st0 rp) (pp_progs rp P).
  Proof.
    split; [exact pp_program_safe | exact pp_program_phased].
  Qed.

End PPProof.

(** ** 7. Statement-Level 2-Consumer Ping-Pong Kernel ADT, Decidable Gate, Soundness, and MLIR Printer *)

Record pingpong_kernel : Type := mk_pingpong_kernel {
  ppk_init : async_mlir_stmt;
  ppk_init_lead : string;
  ppk_init_one : string;
  ppk_init_cons : string;
  ppk_is_cons : string;
  ppk_is_cons0 : string;
  ppk_prod_lead : string;
  ppk_prod_regs : nat;
  ppk_cons_regs : nat;
  ppk_ctiv : string;
  ppk_ptiv : string;
  ppk_ptlo : string;
  ppk_ptup : string;
  ppk_ptst : string;
  ppk_ctlo : string;
  ppk_ctup : string;
  ppk_ctst : string;
  ppk_c_init : string;
  ppk_rpar : string;
  ppk_ctg : string;
  ppk_cg : string;
  ppk_ptg : string;
  ppk_pg : string;
  ppk_pk : string;
  ppk_ck : string;
  ppk_chunks : string;
  ppk_ticks : string;
  ppk_prod_par : string;
  ppk_cons_par : string;
  ppk_ping0_par : string;
  ppk_ping1_par : string;
  ppk_has_prev_round : string;
  ppk_prev_tok : string;
  ppk_last_tok : string;
  ppk_ping0_tok : string;
  ppk_ping1_tok : string;
  ppk_tx_ssa : string;
  ppk_tx_bytes : nat;
  ppk_prod_pre : async_mlir_stmt;
  ppk_prod_tile_pre : async_mlir_stmt;
  ppk_prod_chunk_pre : async_mlir_stmt;
  ppk_prod_chunk_mid : async_mlir_stmt;
  ppk_prod_tmas : list nvvm_op;
  ppk_prod_chunk_post : async_mlir_stmt;
  ppk_cons_pre : async_mlir_stmt;
  ppk_cons_tile_pre : async_mlir_stmt;
  ppk_cons_accs : list loop_arg;
  ppk_cons_chunk_pre : async_mlir_stmt;
  ppk_cons_chunk_iss : async_mlir_stmt;
  ppk_cons_chunk_mid : async_mlir_stmt;
  ppk_pending_cond : string;
  ppk_cons_tile_epi : async_mlir_stmt;
  ppk_tail_pre : async_mlir_stmt;
  ppk_tail_post : async_mlir_stmt
}.

Section PpkStmt.
  Variable R : nat.
  Variable trailing_bar : bool.

  Definition ppk_mbar_inits (k : pingpong_kernel) : async_mlir_stmt :=
    AsyncRoleIf (ppk_init_lead k) [pp_prod] true
      (AsyncSeq
         (async_seq
            (flat_map (fun s =>
               [AsyncNvvm (NvvmMbarInit (mk_mbar_ref s) (ppk_init_one k) 1);
                AsyncNvvm (NvvmMbarInit (mk_mbar_ref (R + s)) (ppk_init_cons k) 128)]) (seq 0 R) ++
             [AsyncNvvm (NvvmMbarInit (mk_mbar_ref (2 * R)) (ppk_init_cons k) 128);
              AsyncNvvm (NvvmMbarInit (mk_mbar_ref (2 * R + 1)) (ppk_init_cons k) 128)]))
         (AsyncNvvm NvvmFenceMbarInit))
      None.

  Definition ppk_prod_inner (k : pingpong_kernel) : async_mlir_stmt :=
    AsyncSeq (ppk_prod_chunk_pre k)
      (AsyncSeq (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref R) (ppk_prod_par k) (ppk_ticks k)))
        (AsyncSeq (ppk_prod_chunk_mid k)
          (AsyncSeq
            (AsyncSeq (AsyncNvvm (NvvmMbarArriveExpectTx (mk_mbar_ref 0) (ppk_tx_ssa k) (ppk_tx_bytes k)))
                      (async_seq (map AsyncNvvm (ppk_prod_tmas k))))
            (ppk_prod_chunk_post k)))).

  Definition ppk_cons_inner (k : pingpong_kernel) : async_mlir_stmt :=
    AsyncSeq (ppk_cons_chunk_pre k)
      (AsyncSeq (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref 0) (ppk_cons_par k) (ppk_ticks k)))
        (AsyncSeq (AsyncNvvm NvvmWgmmaFenceAligned)
          (AsyncSeq (ppk_cons_chunk_iss k)
            (AsyncSeq (AsyncNvvm NvvmWgmmaCommitGroup)
              (AsyncSeq (ppk_cons_chunk_mid k)
                (AsyncBranchIf (ppk_pending_cond k)
                   (AsyncSeq (AsyncNvvm (NvvmWgmmaWaitGroup 1))
                             (AsyncNvvm (NvvmMbarArriveStage (ppk_prev_tok k) (mk_mbar_ref R) (R - 1) None)))
                   None)))))).

  Definition ppk_prod_arm (ptlo ptst : string) (k : pingpong_kernel) : async_mlir_stmt :=
    AsyncSeq (AsyncNvvm (NvvmSetMaxRegister "decrease"%string (ppk_prod_regs k)))
      (AsyncSeq (ppk_prod_pre k)
        (AsyncRoleIf (ppk_prod_lead k) [pp_prod] true
          (AsyncFor (ppk_ptiv k) ptlo (ppk_ptup k) ptst [LaCounter (ppk_ptg k) "%c0"%string]
            (AsyncSeq (ppk_prod_tile_pre k)
              (AsyncFor (ppk_pk k) "%c0"%string (ppk_chunks k) "%c1"%string
                 [LaCounter (ppk_pg k) (ppk_ptg k)] (ppk_prod_inner k))))
          None)).

  Definition ppk_cons_arm (ctlo ctst cinit : string) (k : pingpong_kernel) : async_mlir_stmt :=
    AsyncSeq (AsyncNvvm (NvvmSetMaxRegister "increase"%string (ppk_cons_regs k)))
      (AsyncSeq (ppk_cons_pre k)
        (AsyncFor (ppk_ctiv k) ctlo (ppk_ctup k) ctst [LaCounter (ppk_ctg k) cinit]
          (AsyncSeq (ppk_cons_tile_pre k)
            (AsyncSeq
              (AsyncRoleIf (ppk_is_cons0 k) [pp_cons0] false
                 (AsyncBranchIf (ppk_has_prev_round k)
                    (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref (2 * R + 1)) (ppk_ping1_par k) (ppk_ticks k)))
                    None)
                 (Some (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref (2 * R)) (ppk_ping0_par k) (ppk_ticks k)))))
              (AsyncSeq
                (AsyncFor (ppk_ck k) "%c0"%string (ppk_chunks k) "%c1"%string
                   (LaCounter (ppk_cg k) (ppk_ctg k) :: ppk_cons_accs k) (ppk_cons_inner k))
                (AsyncSeq (AsyncNvvm (NvvmWgmmaWaitGroup 0))
                  (AsyncSeq (AsyncNvvm (NvvmMbarArriveStage (ppk_last_tok k) (mk_mbar_ref R) (R - 1) None))
                    (AsyncSeq
                      (AsyncRoleIf (ppk_is_cons0 k) [pp_cons0] false
                         (AsyncNvvm (NvvmMbarArrive (ppk_ping0_tok k) (mk_mbar_ref (2 * R)) None))
                         (Some (AsyncNvvm (NvvmMbarArrive (ppk_ping1_tok k) (mk_mbar_ref (2 * R + 1)) None))))
                      (ppk_cons_tile_epi k))))))))).

  Definition ppk_body_with (ptlo ptst ctlo ctst cinit : string) (k : pingpong_kernel) : async_mlir_stmt :=
    AsyncSeq (ppk_init k)
      (AsyncSeq (ppk_mbar_inits k)
        (AsyncSeq (AsyncBarrier 0%N)
          (AsyncSeq (AsyncRoleIf (ppk_is_cons k) [pp_cons0; pp_cons1] false
                       (ppk_cons_arm ctlo ctst cinit k) (Some (ppk_prod_arm ptlo ptst k)))
            (AsyncSeq (ppk_tail_pre k)
              (AsyncSeq (if trailing_bar then AsyncBarrier 0%N else AsyncSkip)
                        (ppk_tail_post k)))))).

  Definition ppk_print_prog (k : pingpong_kernel) : async_mlir_stmt :=
    ppk_body_with (ppk_ptlo k) (ppk_ptst k) (ppk_ctlo k) (ppk_ctst k) (ppk_c_init k) k.
  Definition ppk_prog (k : pingpong_kernel) : async_mlir_stmt :=
    ppk_body_with "%c0"%string "%c1"%string "%c0"%string "%c1"%string "%c0"%string k.
End PpkStmt.

Section PpkCheck.
  Variable rs : ring_spec.
  Variable R : nat.
  Variable trailing_bar : bool.
  Variable ob : list nat.
  Variable AR : list reg_id.

  Definition ppk_rp : pp_ring_params :=
    mk_pp_ring_params R
      (S (list_max (map (fun b => rs_slot_base rs b + R - 1) ob)))
      (fun s => map (fun b => rs_slot_base rs b + s) ob)
      AR trailing_bar.

  (** Hopper SM90a 3-warpgroup [setmaxnreg] budget check (multiples of 8 in [24..256], <= 65536 regs/CTA = 512 per warpgroup-sum). *)
  Definition ppk_regs_okb (prod_regs cons_regs : nat) : bool :=
    (24 <=? prod_regs) && (prod_regs <=? 256) && Nat.eqb (prod_regs mod 8) 0 &&
    (24 <=? cons_regs) && (cons_regs <=? 256) && Nat.eqb (cons_regs mod 8) 0 &&
    (prod_regs + 2 * cons_regs <=? 512).

  (** Ring layout + ping-pong mbarrier initial parity check (both [m_ping_0] and [m_ping_1] start at phase 0). *)
  Definition ppk_lay_okb : bool :=
    pck_lay_okb rs 2 128 R ob &&
    negb (rs_parity_flip rs (2 * R)) &&
    negb (rs_parity_flip rs (2 * R + 1)).

  Definition pingpong_okb (k : pingpong_kernel) : bool :=
    ppk_lay_okb &&
    ppk_regs_okb (ppk_prod_regs k) (ppk_cons_regs k) &&
    pck_sc_okb (ppk_init k) &&
    pck_sc_okb (ppk_prod_pre k) &&
    pck_sc_okb (ppk_prod_tile_pre k) &&
    pck_sc_okb (ppk_prod_chunk_pre k) &&
    pck_sc_okb (ppk_prod_chunk_mid k) &&
    pck_tmas_okb ob (ppk_prod_tmas k) &&
    pck_sc_okb (ppk_prod_chunk_post k) &&
    pck_sc_okb (ppk_cons_pre k) &&
    pck_sc_okb (ppk_cons_tile_pre k) &&
    pck_scx_okb AR (ppk_cons_chunk_pre k) &&
    pck_iss_okb ob AR (ppk_cons_chunk_iss k) &&
    pck_scx_okb AR (ppk_cons_chunk_mid k) &&
    pck_sc_okb (ppk_cons_tile_epi k) &&
    pck_sc_okb (ppk_tail_pre k) &&
    pck_sc_okb (ppk_tail_post k).

  (** ** Multi-role epoch trace projection for [pingpong_kernel] *)
  Section PpkTrace.
    Variable bo : list nat -> bool.
    Variable tc : list nat -> nat.
    Variables T C : nat.

    Definition ppk_str (r : role_id) (el : bool) (it : nat) (p : list nat) (s : async_mlir_stmt) : list epoch_action :=
      pck_str rs 2 128 bo tc r el it p s.

    Definition ppk_prod_tile_trace (t : nat) (k : pingpong_kernel) : list epoch_action :=
      ppk_str pp_prod true (t * C) [1; 0; t] (ppk_prod_tile_pre k) ++
      flat_map (fun pk =>
        let g := t * C + pk in
        ppk_str pp_prod true g [1; 1; t; pk] (ppk_prod_chunk_pre k) ++
        ppk_str pp_prod true g [1; 2; t; pk]
          (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref R) (ppk_prod_par k) (ppk_ticks k))) ++
        ppk_str pp_prod true g [1; 3; t; pk] (ppk_prod_chunk_mid k) ++
        ppk_str pp_prod true g [1; 4; t; pk]
          (AsyncSeq (AsyncNvvm (NvvmMbarArriveExpectTx (mk_mbar_ref 0) (ppk_tx_ssa k) (ppk_tx_bytes k)))
                    (async_seq (map AsyncNvvm (ppk_prod_tmas k)))) ++
        ppk_str pp_prod true g [1; 5; t; pk] (ppk_prod_chunk_post k))
        (seq 0 C).

    Definition ppk_cons_tile_trace (c t : nat) (k : pingpong_kernel) : list epoch_action :=
      let base_g := (2 * t + c) * C in
      ppk_str c false base_g [2; 0; t] (ppk_cons_tile_pre k) ++
      (if c =? 0 then
         if 0 <? t then
           ppk_str 0 false ((t - 1) * R) [2; 9; t]
             (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref (2 * R + 1)) (ppk_ping1_par k) (ppk_ticks k)))
         else []
       else
         ppk_str 1 false (t * R) [2; 9; t]
           (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref (2 * R)) (ppk_ping0_par k) (ppk_ticks k)))) ++
      flat_map (fun ck =>
        let g := base_g + ck in
        ppk_str c false g [2; 1; t; ck] (ppk_cons_chunk_pre k) ++
        ppk_str c false g [2; 2; t; ck]
          (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref 0) (ppk_cons_par k) (ppk_ticks k))) ++
        [ActWgmmaFence c] ++
        ppk_str c false g [2; 4; t; ck] (ppk_cons_chunk_iss k) ++
        [ActWgmmaCommit c] ++
        ppk_str c false g [2; 5; t; ck] (ppk_cons_chunk_mid k) ++
        (if negb (ck =? 0) then
           [ActWgmmaWait c 1] ++
           ppk_str c false g [2; 6; t; ck]
             (AsyncNvvm (NvvmMbarArriveStage (ppk_prev_tok k) (mk_mbar_ref R) (R - 1) None))
         else []))
        (seq 0 C) ++
      [ActWgmmaWait c 0] ++
      ppk_str c false (base_g + C) [2; 7; t]
        (AsyncNvvm (NvvmMbarArriveStage (ppk_last_tok k) (mk_mbar_ref R) (R - 1) None)) ++
      ppk_str c false 0 [2; 10; t]
        (AsyncNvvm (NvvmMbarArrive (if c =? 0 then ppk_ping0_tok k else ppk_ping1_tok k)
                                   (mk_mbar_ref (if c =? 0 then 2 * R else 2 * R + 1)) None)) ++
      ppk_str c false (base_g + C) [2; 8; t] (ppk_cons_tile_epi k).

    Definition pingpong_trace (k : pingpong_kernel) : role_progs :=
      fun r =>
        if r <? 3 then
          ppk_str r false 0 [0; 0] (ppk_init k) ++
          (if r =? pp_prod then pp_mbar_init_acts R else []) ++
          [pp_bar0] ++
          (if r <? 2 then
             ppk_str r false 0 [2] (ppk_cons_pre k) ++
             flat_map (fun t => ppk_cons_tile_trace r t k) (seq 0 T)
           else
             ppk_str pp_prod false 0 [1] (ppk_prod_pre k) ++
             flat_map (fun t => ppk_prod_tile_trace t k) (seq 0 (2 * T))) ++
          ppk_str r false 0 [3; 0] (ppk_tail_pre k) ++
          (if trailing_bar then [pp_bar0] else []) ++
          ppk_str r false 0 [3; 1] (ppk_tail_post k)
        else [].
  End PpkTrace.

  (** ** Soundness of [pingpong_okb] and [pingpong_gate] *)
  Section PpkSound.
    Hypothesis Hlay : ppk_lay_okb = true.

    Lemma ppk_lay_pck : pck_lay_okb rs 2 128 R ob = true.
    Proof. unfold ppk_lay_okb in Hlay; repeat rewrite andb_true_iff in Hlay; tauto. Qed.

    Lemma ppk_lay_ping_flips :
      rs_parity_flip rs (2 * R) = false /\ rs_parity_flip rs (2 * R + 1) = false.
    Proof.
      unfold ppk_lay_okb in Hlay; repeat rewrite andb_true_iff in Hlay.
      destruct Hlay as [[_ H0] H1]. split; apply negb_true_iff; assumption.
    Qed.

    Lemma ppk_rp_wf : pp_ring_wf ppk_rp.
    Proof.
      pose proof (pck_rp_wf rs 2 128 R false trailing_bar ob AR ppk_lay_pck) as Hpc.
      destruct Hpc. constructor; assumption.
    Qed.

    Lemma ppk_ping_mbar_index : forall m k,
      acc_mbar_index (pck_cfg rs) (mk_mbar_ref m) (k * R) = m.
    Proof.
      intros m k.
      destruct (pck_lay_parts rs 2 128 R ob ppk_lay_pck) as (_ & _ & _ & HR & _ & _ & _ & _ & Hmd & _).
      cbn [acc_mbar_index pck_cfg ring_spec_cfg]. unfold rs_mbar_index, mk_mbar_ref; cbn [mr_id].
      rewrite Hmd, Nat.Div0.mod_mul; lia.
    Qed.

    Lemma ppk_ping_parity : forall m k,
      rs_parity_flip rs m = false ->
      acc_mbar_parity (pck_cfg rs) (mk_mbar_ref m) (k * R) = Nat.odd k.
    Proof.
      intros m k Hfl.
      destruct (pck_lay_parts rs 2 128 R ob ppk_lay_pck) as (_ & _ & _ & HR & _ & _ & _ & _ & Hmd & Hph & _).
      cbn [acc_mbar_parity pck_cfg ring_spec_cfg]. unfold rs_parity, mk_mbar_ref; cbn [mr_id].
      rewrite Hph, Hmd, Hfl, Nat.div_mul by lia. destruct (Nat.odd k); reflexivity.
    Qed.

    Lemma ppk_prod_tiles_eq : forall k bo tc T C,
      1 <= C -> pck_tmas_okb ob (ppk_prod_tmas k) = true ->
      let mk_prod := fun g =>
        let t := g / C in let pk := g mod C in
        mk_pp_prod_chunk
          ((if g =? 0 then ppk_str bo tc pp_prod false 0 [1] (ppk_prod_pre k) else []) ++
           (if pk =? 0 then ppk_str bo tc pp_prod true (t * C) [1; 0; t] (ppk_prod_tile_pre k) else []) ++
           ppk_str bo tc pp_prod true g [1; 1; t; pk] (ppk_prod_chunk_pre k))
          (ppk_str bo tc pp_prod true g [1; 3; t; pk] (ppk_prod_chunk_mid k))
          (ppk_str bo tc pp_prod true g [1; 5; t; pk] (ppk_prod_chunk_post k)) in
      1 <= T ->
      flat_map (fun g => pp_prod_chunk_acts ppk_rp g (mk_prod g)) (seq 0 (2 * T * C)) =
      ppk_str bo tc pp_prod false 0 [1] (ppk_prod_pre k) ++
      flat_map (fun t => ppk_prod_tile_trace bo tc C t k) (seq 0 (2 * T)).
    Proof.
      intros k bo tc T C HC Hptmas mk_prod HT.
      rewrite <- flat_map_grid.
      rewrite (flat_map_absorb_head _ (ppk_str bo tc pp_prod false 0 [1] (ppk_prod_pre k)) _ (2 * T) ltac:(lia)).
      apply flat_map_ext_in. intros t Ht.
      unfold ppk_prod_tile_trace. rewrite app_assoc.
      rewrite (flat_map_absorb_head _
        ((if t =? 0 then ppk_str bo tc pp_prod false 0 [1] (ppk_prod_pre k) else []) ++
         ppk_str bo tc pp_prod true (t * C) [1; 0; t] (ppk_prod_tile_pre k)) _ C HC).
      apply flat_map_ext_in. intros pk Hpk. apply in_seq in Hpk.
      set (g := t * C + pk).
      assert (Hdiv : g / C = t /\ g mod C = pk).
      { unfold g. replace (t * C + pk) with (pk + t * C) by lia.
        rewrite Nat.div_add, Nat.Div0.mod_add, Nat.div_small, Nat.mod_small by lia. lia. }
      destruct Hdiv as [Hgt Hgpk].
      unfold pp_prod_chunk_acts, mk_prod. rewrite Hgt, Hgpk.
      cbn [ppp_pre ppp_mid ppp_post ppr_R ppk_rp].
      assert (Hg0eq : (g =? 0) = (t =? 0) && (pk =? 0)).
      { clear Hgt Hgpk. destruct (Nat.eqb_spec t 0), (Nat.eqb_spec pk 0); unfold g;
          try (replace (t * C + pk) with 0 by nia; reflexivity);
          apply Nat.eqb_neq; nia. }
      rewrite Hg0eq.
      assert (Htw :
        ppk_str bo tc pp_prod true g [1; 2; t; pk]
          (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref R) (ppk_prod_par k) (ppk_ticks k))) =
        [ActMbarTryWait pp_prod (pp_mempty R (g mod R)) (negb (Nat.odd (g / R))) true]).
      { unfold ppk_str, pck_str. cbn [stmt_trace lower_nvvm_op map].
        rewrite (pck_mbar_index_empty rs 2 128 R false trailing_bar ob AR ppk_lay_pck),
                (pck_parity_empty rs 2 128 R ob ppk_lay_pck). reflexivity. }
      assert (Htx :
        ppk_str bo tc pp_prod true g [1; 4; t; pk]
          (AsyncSeq (AsyncNvvm (NvvmMbarArriveExpectTx (mk_mbar_ref 0) (ppk_tx_ssa k) (ppk_tx_bytes k)))
                    (async_seq (map AsyncNvvm (ppk_prod_tmas k)))) =
        [ActMbarExpectTx pp_prod (pp_mfull (g mod R)) (length (ppr_stage_slots ppk_rp (g mod R))) true] ++
        map (fun x => ActMbarTmaIssue pp_prod (pp_mfull (g mod R)) [x]) (ppr_stage_slots ppk_rp (g mod R))).
      { unfold ppk_str, pck_str. cbn [stmt_trace lower_nvvm_op map].
        rewrite (pck_mbar_index_full rs 2 128 R ob ppk_lay_pck),
                (pck_tokens_full rs 2 128 R false trailing_bar ob AR ppk_lay_pck). f_equal.
        change (stmt_trace (pck_threads 2 128) bo tc (pck_cfg rs) [pp_prod] true g ([1; 4; t; pk] ++ [1])
                  (async_seq (map AsyncNvvm (ppk_prod_tmas k))))
          with (pck_str rs 2 128 bo tc pp_prod true g ([1; 4; t; pk] ++ [1])
                  (async_seq (map AsyncNvvm (ppk_prod_tmas k)))).
        rewrite (pck_tmas_trace_eq rs 2 128 R false trailing_bar ob AR ppk_lay_pck bo tc g _ _ Hptmas).
        change (ppr_stage_slots ppk_rp (g mod R)) with (pcr_stage_slots (pck_rp rs 2 128 R false trailing_bar ob AR) (g mod R)).
        clear. induction (pcr_stage_slots (pck_rp rs 2 128 R false trailing_bar ob AR) (g mod R)) as [|x xs IH];
          [reflexivity | cbn [flat_map map app]; f_equal; exact IH]. }
      rewrite Htw, Htx.
      destruct (pk =? 0); rewrite ?andb_true_r, ?andb_false_r; rewrite <- !app_assoc; reflexivity.
    Qed.

    Lemma ppk_cons_tiles_eq : forall k bo tc T C c,
      1 <= C -> c < 2 -> 1 <= T ->
      let mk_tile := fun c0 t =>
        let base_g := (2 * t + c0) * C in
        mk_pp_cons_tile
          ((if t =? 0 then ppk_str bo tc c0 false 0 [2] (ppk_cons_pre k) else []) ++
           ppk_str bo tc c0 false base_g [2; 0; t] (ppk_cons_tile_pre k))
          (fun ck =>
            let g := base_g + ck in
            mk_pp_cons_chunk
              (ppk_str bo tc c0 false g [2; 1; t; ck] (ppk_cons_chunk_pre k))
              (ppk_str bo tc c0 false g [2; 4; t; ck] (ppk_cons_chunk_iss k))
              (ppk_str bo tc c0 false g [2; 5; t; ck] (ppk_cons_chunk_mid k)))
          (ppk_str bo tc c0 false (base_g + C) [2; 8; t] (ppk_cons_tile_epi k)) in
      flat_map (fun t => pp_cons_tile_acts ppk_rp C c t (mk_tile c t)) (seq 0 T) =
      ppk_str bo tc c false 0 [2] (ppk_cons_pre k) ++
      flat_map (fun t => ppk_cons_tile_trace bo tc C c t k) (seq 0 T).
    Proof.
      intros k bo tc T C c HC Hc HT mk_tile.
      rewrite (flat_map_absorb_head _ (ppk_str bo tc c false 0 [2] (ppk_cons_pre k)) _ T HT).
      apply flat_map_ext_in. intros t Ht.
      unfold pp_cons_tile_acts, ppk_cons_tile_trace, mk_tile.
      cbn [ppt_pre ppt_chunks ppt_epi ppr_R ppk_rp].
      set (base_g := (2 * t + c) * C).
      rewrite <- !app_assoc. f_equal. f_equal.
      destruct ppk_lay_ping_flips as [Hfl0 Hfl1].
      assert (Hpw :
        (if c =? 0 then
           if 0 <? t then [ActMbarTryWait 0 (pp_mping1 R) (Nat.odd (t - 1)) false] else []
         else [ActMbarTryWait 1 (pp_mping0 R) (Nat.odd t) false]) =
        (if c =? 0 then
           if 0 <? t then
             ppk_str bo tc 0 false ((t - 1) * R) [2; 9; t]
               (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref (2 * R + 1)) (ppk_ping1_par k) (ppk_ticks k)))
           else []
         else
           ppk_str bo tc 1 false (t * R) [2; 9; t]
             (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref (2 * R)) (ppk_ping0_par k) (ppk_ticks k))))).
      { destruct (c =? 0).
        - destruct (0 <? t); [|reflexivity].
          unfold ppk_str, pck_str; cbn [stmt_trace lower_nvvm_op map].
          rewrite ppk_ping_mbar_index, ppk_ping_parity by exact Hfl1. reflexivity.
        - unfold ppk_str, pck_str; cbn [stmt_trace lower_nvvm_op map].
          rewrite ppk_ping_mbar_index, ppk_ping_parity by exact Hfl0. reflexivity. }
      rewrite Hpw. f_equal.
      assert (Hch :
        flat_map (fun ck =>
          pp_cons_chunk_acts ppk_rp c (base_g + ck) (negb (ck =? 0))
            (mk_pp_cons_chunk
               (ppk_str bo tc c false (base_g + ck) [2; 1; t; ck] (ppk_cons_chunk_pre k))
               (ppk_str bo tc c false (base_g + ck) [2; 4; t; ck] (ppk_cons_chunk_iss k))
               (ppk_str bo tc c false (base_g + ck) [2; 5; t; ck] (ppk_cons_chunk_mid k)))) (seq 0 C) =
        flat_map (fun ck =>
          let g := base_g + ck in
          ppk_str bo tc c false g [2; 1; t; ck] (ppk_cons_chunk_pre k) ++
          ppk_str bo tc c false g [2; 2; t; ck]
            (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref 0) (ppk_cons_par k) (ppk_ticks k))) ++
          [ActWgmmaFence c] ++
          ppk_str bo tc c false g [2; 4; t; ck] (ppk_cons_chunk_iss k) ++
          [ActWgmmaCommit c] ++
          ppk_str bo tc c false g [2; 5; t; ck] (ppk_cons_chunk_mid k) ++
          (if negb (ck =? 0) then
             [ActWgmmaWait c 1] ++
             ppk_str bo tc c false g [2; 6; t; ck]
               (AsyncNvvm (NvvmMbarArriveStage (ppk_prev_tok k) (mk_mbar_ref R) (R - 1) None))
           else [])) (seq 0 C)).
      { apply flat_map_ext_in. intros ck Hck. apply in_seq in Hck.
        unfold pp_cons_chunk_acts; cbn [ppc_c_pre ppc_c_iss ppc_c_mid ppr_R ppk_rp].
        set (g := base_g + ck).
        assert (Htw :
          ppk_str bo tc c false g [2; 2; t; ck]
            (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref 0) (ppk_cons_par k) (ppk_ticks k))) =
          [ActMbarTryWait c (pp_mfull (g mod R)) (Nat.odd (g / R)) false]).
        { unfold ppk_str, pck_str; cbn [stmt_trace lower_nvvm_op map].
          rewrite (pck_mbar_index_full rs 2 128 R ob ppk_lay_pck),
                  (pck_parity_full rs 2 128 R ob ppk_lay_pck). reflexivity. }
        rewrite Htw. f_equal. cbn [app]. f_equal. f_equal. f_equal. f_equal. f_equal.
        destruct (Nat.eqb_spec ck 0) as [->|Hcknz]; [reflexivity|].
        cbn [negb app]. f_equal.
        unfold ppk_str, pck_str; cbn [stmt_trace lower_nvvm_op map].
        rewrite (pck_mbar_index_empty rs 2 128 R false trailing_bar ob AR ppk_lay_pck),
                (pck_stage_prev_mod rs 2 128 R ob ppk_lay_pck) by (unfold g; lia).
        reflexivity. }
      rewrite Hch. f_equal. cbn [app]. f_equal.
      assert (Hlast :
        ppk_str bo tc c false (base_g + C) [2; 7; t]
          (AsyncNvvm (NvvmMbarArriveStage (ppk_last_tok k) (mk_mbar_ref R) (R - 1) None)) =
        [ActMbarArrive c (pp_mempty R ((base_g + C - 1) mod R)) 1 false]).
      { unfold ppk_str, pck_str; cbn [stmt_trace lower_nvvm_op map].
        rewrite (pck_mbar_index_empty rs 2 128 R false trailing_bar ob AR ppk_lay_pck),
                (pck_stage_prev_mod rs 2 128 R ob ppk_lay_pck) by lia. reflexivity. }
      assert (Hpa :
        ppk_str bo tc c false 0 [2; 10; t]
          (AsyncNvvm (NvvmMbarArrive (if c =? 0 then ppk_ping0_tok k else ppk_ping1_tok k)
                                     (mk_mbar_ref (if c =? 0 then 2 * R else 2 * R + 1)) None)) =
        [ActMbarArrive c (if c =? 0 then pp_mping0 R else pp_mping1 R) 1 false]).
      { unfold ppk_str, pck_str; cbn [stmt_trace lower_nvvm_op map].
        replace 0 with (0 * R) by lia.
        rewrite ppk_ping_mbar_index. destruct (c =? 0); reflexivity. }
      rewrite Hlast, Hpa. reflexivity.
    Qed.

    Theorem pingpong_okb_sound : forall k, pingpong_okb k = true ->
      forall bo tc T C, 1 <= C ->
        bridge_safe (pp_st0 ppk_rp) (pingpong_trace bo tc T C k) /\
        thread_phased (pp_st0 ppk_rp) (pingpong_trace bo tc T C k).
    Proof.
      intros k Hok bo tc T C HC.
      unfold pingpong_okb in Hok. repeat rewrite andb_true_iff in Hok.
      destruct Hok as ((((((((((((((((Hlay' & Hregs) & Hini) & Hppre) & Hptpre) & Hpcpre) & Hpcmid) &
                        Hptmas) & Hpcpost) & Hcpre) & Hctpre) & Hccpre) & Hcciss) & Hccmid) &
                        Hctepi) & Htpre) & Htpost).
      set (mk_prod := fun g =>
        let t := g / C in let pk := g mod C in
        mk_pp_prod_chunk
          ((if g =? 0 then ppk_str bo tc pp_prod false 0 [1] (ppk_prod_pre k) else []) ++
           (if pk =? 0 then ppk_str bo tc pp_prod true (t * C) [1; 0; t] (ppk_prod_tile_pre k) else []) ++
           ppk_str bo tc pp_prod true g [1; 1; t; pk] (ppk_prod_chunk_pre k))
          (ppk_str bo tc pp_prod true g [1; 3; t; pk] (ppk_prod_chunk_mid k))
          (ppk_str bo tc pp_prod true g [1; 5; t; pk] (ppk_prod_chunk_post k))).
      set (mk_tile := fun c0 t =>
        let base_g := (2 * t + c0) * C in
        mk_pp_cons_tile
          ((if t =? 0 then ppk_str bo tc c0 false 0 [2] (ppk_cons_pre k) else []) ++
           ppk_str bo tc c0 false base_g [2; 0; t] (ppk_cons_tile_pre k))
          (fun ck =>
            let g := base_g + ck in
            mk_pp_cons_chunk
              (ppk_str bo tc c0 false g [2; 1; t; ck] (ppk_cons_chunk_pre k))
              (ppk_str bo tc c0 false g [2; 4; t; ck] (ppk_cons_chunk_iss k))
              (ppk_str bo tc c0 false g [2; 5; t; ck] (ppk_cons_chunk_mid k)))
          (ppk_str bo tc c0 false (base_g + C) [2; 8; t] (ppk_cons_tile_epi k))).
      set (P := mk_pp_program
        T C
        (fun r => ppk_str bo tc r false 0 [0; 0] (ppk_init k))
        mk_prod mk_tile
        (fun r =>
          (if T =? 0 then
             (if r <? 2 then ppk_str bo tc r false 0 [2] (ppk_cons_pre k)
              else ppk_str bo tc pp_prod false 0 [1] (ppk_prod_pre k))
           else []) ++
          ppk_str bo tc r false 0 [3; 0] (ppk_tail_pre k))
        (fun r => ppk_str bo tc r false 0 [3; 1] (ppk_tail_post k))).
      assert (HPok : pp_program_ok ppk_rp P).
      { unfold pp_program_ok, P; cbn [pp_rounds pp_chunks pp_init_pre pp_prod_ch pp_tile pp_tail_pre pp_tail_post].
        repeat (match goal with |- _ /\ _ => split end).
        - exact HC.
        - intros r _. apply pck_sc_trace_ok; exact Hini.
        - intros g _. unfold mk_prod; cbn [ppp_pre ppp_mid ppp_post].
          repeat (match goal with |- _ /\ _ => split end).
          + rewrite !forallb_app, !andb_true_iff. repeat (match goal with |- _ /\ _ => split end).
            * destruct (g =? 0); [apply pck_sc_trace_ok; exact Hppre | reflexivity].
            * destruct (g mod C =? 0); [apply pck_sc_trace_ok; exact Hptpre | reflexivity].
            * apply pck_sc_trace_ok; exact Hpcpre.
          + apply pck_sc_trace_ok; exact Hpcmid.
          + apply pck_sc_trace_ok; exact Hpcpost.
        - intros c t Hc Ht. unfold mk_tile; cbn [ppt_pre ppt_chunks ppt_epi].
          repeat (match goal with |- _ /\ _ => split end).
          + rewrite forallb_app, andb_true_iff. split.
            * destruct (t =? 0); [apply pck_sc_trace_ok; exact Hcpre | reflexivity].
            * apply pck_sc_trace_ok; exact Hctpre.
          + apply pck_sc_trace_ok; exact Hctepi.
          + intros ck Hck. cbn [ppc_c_pre ppc_c_iss ppc_c_mid].
            repeat (match goal with |- _ /\ _ => split end).
            * destruct (ck =? 0).
              -- pose proof (pck_scx_trace_ok rs 2 128 AR bo tc c false ((2 * t + c) * C + ck) [2; 1; t; ck] _ Hccpre) as Hx.
                 apply forallb_forall; intros a Ha; rewrite forallb_forall in Hx; specialize (Hx a Ha).
                 destruct a; cbn [is_scx_r is_sc_r] in Hx |- *; try discriminate; apply andb_prop in Hx; tauto.
              -- apply pck_scx_trace_ok; exact Hccpre.
            * exact (pck_iss_trace_ok rs 2 128 R false trailing_bar ob AR ppk_lay_pck
                       bo tc c false ((2 * t + c) * C + ck) [2; 4; t; ck] _ Hcciss).
            * apply pck_scx_trace_ok; exact Hccmid.
        - intros r Hr. rewrite forallb_app, andb_true_iff. split.
          + destruct (T =? 0); [|reflexivity].
            destruct (Nat.ltb_spec r 2); [apply pck_sc_trace_ok; exact Hcpre|].
            assert (r = pp_prod) by (unfold pp_prod; lia); subst r.
            apply pck_sc_trace_ok; exact Hppre.
          + apply pck_sc_trace_ok; exact Htpre.
        - intros r _. apply pck_sc_trace_ok; exact Htpost. }
      assert (Hext : forall r, pp_progs ppk_rp P r = pingpong_trace bo tc T C k r).
      { intros r. unfold pp_progs, pingpong_trace, pp_role_main, pp_role_tail, pp_total_chunks, P;
          cbn [ppr_R ppr_trailing_bar ppk_rp pp_rounds pp_chunks pp_init_pre pp_prod_ch pp_tile pp_tail_pre pp_tail_post].
        destruct (Nat.ltb_spec r 3) as [Hr|Hr]; [|reflexivity].
        f_equal. f_equal. f_equal.
        destruct (Nat.eqb_spec T 0) as [->|HTnz].
        - cbn [Nat.mul seq flat_map app]. destruct (r <? 2); rewrite !app_assoc, ?app_nil_r; reflexivity.
        - destruct (Nat.ltb_spec r 2) as [Hrc|Hrp].
          + unfold mk_tile; cbn beta.
            pose proof (ppk_cons_tiles_eq k bo tc T C r HC Hrc ltac:(lia)) as Hc'. cbn zeta beta in Hc'.
            rewrite Hc', <- !app_assoc. reflexivity.
          + unfold mk_prod; cbn beta.
            pose proof (ppk_prod_tiles_eq k bo tc T C HC Hptmas ltac:(lia)) as Hp'. cbn zeta beta in Hp'.
            rewrite Hp', <- !app_assoc. reflexivity. }
      destruct (pp_program_sound ppk_rp P ppk_rp_wf HPok) as [Hsafe Hph].
      split; [eapply bridge_safe_ext; [exact Hext | exact Hsafe]
             |eapply thread_phased_ext; [exact Hext | exact Hph]].
    Qed.
  End PpkSound.

  (** ** Full decidable gate + soundness theorem *)
  Definition pingpong_gate (uc : list string) (sig : list (string * string))
      (plan : smem_plan) (k : pingpong_kernel) : bool :=
    pingpong_okb k &&
    vk_ext_okb rs pp_threads uc sig plan (ppk_prog R trailing_bar k).

  Theorem pingpong_gate_sound : forall uc sig plan k,
    pingpong_gate uc sig plan k = true ->
    forall bo tc T C, 1 <= C ->
      bridge_safe (pp_st0 ppk_rp) (pingpong_trace bo tc T C k) /\
      thread_phased (pp_st0 ppk_rp) (pingpong_trace bo tc T C k).
  Proof.
    intros uc sig plan k H bo tc T C HC. apply andb_prop in H as [Hk _].
    assert (Hlay : ppk_lay_okb = true)
      by (unfold pingpong_okb in Hk; repeat rewrite andb_true_iff in Hk; tauto).
    exact (pingpong_okb_sound Hlay k Hk bo tc T C HC).
  Qed.

  (** ** Printed MLIR body *)
  Definition ppk_mbar (ctx : option string) (m : mbar_ref) : string :=
    if 2 * R <=? mr_id m then mr_ptr_ssa m else kmbar ctx m.

  Definition ppk_op_pre (k : pingpong_kernel) (ind : string) (ctx : option string) (op : nvvm_op) : string :=
    match op with
    | NvvmMbarTryWaitParity m par _ =>
        if Nat.eqb (mr_id m) (2 * R) then
          (ind ++ par ++ " = arith.xori " ++ ppk_rpar k ++ ", " ++ ppk_rpar k ++ "_zero : i32" ++ nvvm_newline)%string
        else if Nat.eqb (mr_id m) (2 * R + 1) then
          (ind ++ par ++ " = arith.xori " ++ ppk_rpar k ++ ", " ++ ppk_rpar k ++ "_one : i32" ++ nvvm_newline)%string
        else kernel_op_pre rs ind ctx op
    | NvvmMbarArriveStage tok _ _ _ =>
        if String.eqb tok (ppk_last_tok k) then
          kernel_op_pre rs ind (Some (ppk_cg k ++ "_out")%string) op
        else kernel_op_pre rs ind ctx op
    | _ => kernel_op_pre rs ind ctx op
    end.

  Definition ppk_kernel_hook (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
      (k : pingpong_kernel) : async_print_hook :=
    let h := ext_kernel_hook rp rt rs in
    mk_async_print_hook (aph_slot h) (aph_slot_cl h) ppk_mbar
      (ppk_op_pre k) (aph_loop_pre h) (aph_prim h) (aph_ty h) (aph_elem_gep h).

  Definition ppk_print_cons_arm (la : string -> string) (h : async_print_hook) (ind : string)
      (k : pingpong_kernel) : string :=
    let ind2 := (ind ++ "  ")%string in
    let ctg := ppk_ctg k in
    let rpar := ppk_rpar k in
    let rpar_zero := (rpar ++ "_zero")%string in
    let rpar_one := (rpar ++ "_one")%string in
    let wait_stmt :=
      AsyncRoleIf (ppk_is_cons0 k) [pp_cons0] false
        (AsyncBranchIf (ppk_has_prev_round k)
           (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref (2 * R + 1)) (ppk_ping1_par k) (ppk_ticks k)))
           None)
        (Some (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref (2 * R)) (ppk_ping0_par k) (ppk_ticks k)))) in
    let inner_loop :=
      AsyncFor (ppk_ck k) "%c0"%string (ppk_chunks k) "%c1"%string
        (LaCounter (ppk_cg k) ctg :: ppk_cons_accs k) (ppk_cons_inner R k) in
    let post_stmt :=
      AsyncSeq (AsyncNvvm (NvvmWgmmaWaitGroup 0))
        (AsyncSeq (AsyncNvvm (NvvmMbarArriveStage (ppk_last_tok k) (mk_mbar_ref R) (R - 1) None))
          (AsyncSeq
            (AsyncRoleIf (ppk_is_cons0 k) [pp_cons0] false
               (AsyncNvvm (NvvmMbarArrive (ppk_ping0_tok k) (mk_mbar_ref (2 * R)) None))
               (Some (AsyncNvvm (NvvmMbarArrive (ppk_ping1_tok k) (mk_mbar_ref (2 * R + 1)) None))))
            (ppk_cons_tile_epi k))) in
    (print_async_mlir_stmt_with_la la h None ind
       (AsyncSeq (AsyncNvvm (NvvmSetMaxRegister "increase"%string (ppk_cons_regs k))) (ppk_cons_pre k)) ++
     ind ++ ppk_c_init k ++ " = arith.select " ++ ppk_is_cons0 k ++ ", %c0, " ++ ppk_chunks k ++ " : index" ++ nvvm_newline ++
     ind ++ rpar_zero ++ " = arith.constant 0 : i32" ++ nvvm_newline ++
     ind ++ rpar_one ++ " = arith.constant 1 : i32" ++ nvvm_newline ++
     ind ++ ctg ++ "_out, " ++ rpar ++ "_out = scf.for " ++ ppk_ctiv k ++
       " = " ++ ppk_ctlo k ++ " to " ++ ppk_ctup k ++ " step " ++ ppk_ctst k ++
       " iter_args(" ++ ctg ++ " = " ++ ppk_c_init k ++ ", " ++ rpar ++ " = " ++ rpar_zero ++ ") -> (index, i32) {" ++ nvvm_newline ++
     print_async_mlir_stmt_with_la la h (Some ctg) ind2 (ppk_cons_tile_pre k) ++
     print_async_mlir_stmt_with_la la h (Some ctg) ind2 wait_stmt ++
     print_async_mlir_stmt_with_la la h (Some ctg) ind2 inner_loop ++
     print_async_mlir_stmt_with_la la h (Some ctg) ind2 post_stmt ++
     ind2 ++ ctg ++ "_next = arith.addi " ++ ppk_cg k ++ "_out, " ++ ppk_chunks k ++ " : index" ++ nvvm_newline ++
     ind2 ++ rpar ++ "_next = arith.xori " ++ rpar ++ ", " ++ rpar_one ++ " : i32" ++ nvvm_newline ++
     ind2 ++ "scf.yield " ++ ctg ++ "_next, " ++ rpar ++ "_next : index, i32" ++ nvvm_newline ++
     ind ++ "}" ++ la (ppk_ctiv k) ++ nvvm_newline)%string.

  Definition ppk_print_body_la (la : string -> string) (rp : normalized_primitive -> option string)
      (rt : normalized_type -> option string) (plan : smem_plan) (ind : string) (k : pingpong_kernel) : string :=
    let prog := ppk_print_prog R trailing_bar k in
    let vp := ext_validator_prog (ppk_prog R trailing_bar k) in
    let h := ppk_kernel_hook rp rt k in
    (ext_preamble rs pp_threads plan ind vp prog ++
     print_async_mlir_stmt_with_la la h None ind
       (AsyncSeq (ppk_init k) (AsyncSeq (ppk_mbar_inits R k) (AsyncBarrier 0%N))) ++
     ind ++ "scf.if " ++ ppk_is_cons k ++ " {" ++ nvvm_newline ++
     ppk_print_cons_arm la h (ind ++ "  ")%string k ++
     ind ++ "} else {" ++ nvvm_newline ++
     print_async_mlir_stmt_with_la la h None (ind ++ "  ")%string
       (ppk_prod_arm R (ppk_ptlo k) (ppk_ptst k) k) ++
     ind ++ "}" ++ nvvm_role_if_attr [pp_cons0; pp_cons1] false ++ nvvm_newline ++
     print_async_mlir_stmt_with_la la h None ind
       (AsyncSeq (ppk_tail_pre k)
         (AsyncSeq (if trailing_bar then AsyncBarrier 0%N else AsyncSkip) (ppk_tail_post k))))%string.

  Definition ppk_print_body (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
      (plan : smem_plan) (ind : string) (k : pingpong_kernel) : string :=
    ppk_print_body_la (fun _ => ""%string) rp rt plan ind k.

  Definition ppk_print_kernel (rp : normalized_primitive -> option string)
      (rt : normalized_type -> option string) (name : string)
      (sig : list (string * string)) (plan : smem_plan) (k : pingpong_kernel) : string :=
    let vp := ext_validator_prog (ppk_prog R trailing_bar k) in
    ("module attributes {gpu.container_module} {" ++ nvvm_newline ++
     "  gpu.module @kcert_async {" ++ nvvm_newline ++
     "    gpu.func @" ++ name ++ "(" ++
       nvvm_join ", " (map (fun a => (fst a ++ ": " ++ snd a)%string) (ext_kernel_args sig vp)) ++
       ") kernel attributes {known_block_size = array<i32: 384, 1, 1>, kcert.dynamic_smem_bytes = " ++
       nvvm_nat (sp_smem_bytes plan) ++ " : i64} {" ++ nvvm_newline ++
     ppk_print_body rp rt plan "      "%string k ++
     "      gpu.return" ++ nvvm_newline ++
     "    }" ++ nvvm_newline ++
     "  }" ++ nvvm_newline ++
     "}" ++ nvvm_newline)%string.
End PpkCheck.

(** ** 8. Concrete Representative 128x128 4-Stage 2-Consumer Ping-Pong Kernel *)

Section PPExample128x128.
  Definition pp_ex_R : nat := 4.
  Definition pp_ex_ob : list nat := [0; 1].
  Definition pp_ex_AR : list reg_id := [10; 11].

  (* 128x64 f16 tile = 16384B per operand per stage; 4 stages x 2 operands = 131072B + mbarriers *)
  Definition pp_ex_a_bytes : nat := 128 * 64 * 2.
  Definition pp_ex_b_bytes : nat := 128 * 64 * 2.
  Definition pp_ex_tx_bytes : nat := 128 * 128 * 2.

  Definition pp_ex_rs : ring_spec :=
    mk_ring_spec
      [0; 1; 2]
      pp_ex_R
      (fun _ => pp_ex_R)
      (fun b => pp_ex_R * b)
      pp_ex_R
      true
      (fun m => (pp_ex_R <=? m) && (m <? 2 * pp_ex_R))
      (fun _ => 2).

  Definition pp_ex_plan : smem_plan :=
    let a_total := pp_ex_R * pp_ex_a_bytes in
    let mbar_off := a_total + pp_ex_R * pp_ex_b_bytes in
    mk_smem_plan
      [mk_smem_region 0 0 pp_ex_a_bytes;
       mk_smem_region 1 a_total pp_ex_b_bytes]
      mbar_off
      (mbar_off + 2048).

  Definition pp_ex_sig : list (string * string) :=
    [("%tma_a"%string, "!llvm.ptr"%string);
     ("%tma_b"%string, "!llvm.ptr"%string);
     ("%coord_x"%string, "i32"%string);
     ("%coord_y"%string, "i32"%string);
     ("%ptlo"%string, "index"%string);
     ("%ptup"%string, "index"%string);
     ("%ptst"%string, "index"%string);
     ("%ctlo"%string, "index"%string);
     ("%ctup"%string, "index"%string);
     ("%ctst"%string, "index"%string);
     ("%chunks"%string, "index"%string);
     ("%ticks"%string, "i32"%string);
     ("%pend"%string, "i1"%string);
     ("%has_prev"%string, "i1"%string)].

  Definition pp_example_128x128_4stage : pingpong_kernel :=
    mk_pingpong_kernel
      AsyncSkip
      "%pp_init_lead"%string "%pp_init_one"%string "%pp_init_cons"%string
      "%pp_is_cons"%string "%pp_is_cons0"%string "%pp_prod_lead"%string
      pp_prod_reg_count pp_cons_reg_count
      "%pp_ctiv"%string "%pp_ptiv"%string
      "%ptlo"%string "%ptup"%string "%ptst"%string
      "%ctlo"%string "%ctup"%string "%ctst"%string
      "%pp_c_init"%string "%pp_rpar"%string
      "%pp_ctg"%string "%pp_cg"%string "%pp_ptg"%string "%pp_pg"%string
      "%pp_pk"%string "%pp_ck"%string
      "%chunks"%string "%ticks"%string
      "%pp_prod_par"%string "%pp_cons_par"%string
      "%pp_ping0_par"%string "%pp_ping1_par"%string
      "%has_prev"%string
      "%pp_prev_tok"%string "%pp_last_tok"%string
      "%pp_ping0_tok"%string "%pp_ping1_tok"%string
      "%pp_tx_bytes"%string pp_ex_tx_bytes
      AsyncSkip AsyncSkip AsyncSkip AsyncSkip
      [NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 0 0) "%tma_a"%string (mk_mbar_ref 0)
         ["%coord_x"%string; "%coord_y"%string] None pp_ex_a_bytes;
       NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 1 0) "%tma_b"%string (mk_mbar_ref 0)
         ["%coord_x"%string; "%coord_y"%string] None pp_ex_b_bytes]
      AsyncSkip
      AsyncSkip
      (AsyncSeq
         (AsyncNvvm (NvvmWgmmaAccZero "%pp_acc0_10"%string 128 10))
         (AsyncNvvm (NvvmWgmmaAccZero "%pp_acc0_11"%string 128 11)))
      [LaWgAcc "%pp_acca_10"%string "%pp_acc0_10"%string "%pp_accn_10"%string "%pp_acco_10"%string 128 10;
       LaWgAcc "%pp_acca_11"%string "%pp_acc0_11"%string "%pp_accn_11"%string "%pp_acco_11"%string 128 11]
      AsyncSkip
      (AsyncSeq
         (AsyncNvvm (NvvmWgmmaMmaAsyncFp16 (mk_acc_reg_ref_raw "%pp_accn_10"%string "%pp_acca_10"%string 10)
            (mk_wgmma_desc_ref 0 0) (mk_wgmma_desc_ref 1 0) 64 128 16 1%Z 1%Z 1%Z))
         (AsyncNvvm (NvvmWgmmaMmaAsyncFp16 (mk_acc_reg_ref_raw "%pp_accn_11"%string "%pp_acca_11"%string 11)
            (mk_wgmma_desc_ref 0 0) (mk_wgmma_desc_ref 1 0) 64 128 16 1%Z 1%Z 1%Z)))
      AsyncSkip
      "%pend"%string
      AsyncSkip
      AsyncSkip AsyncSkip.

  Definition pp_ex_uc : list string :=
    stmt_branch_conds (ppk_prog pp_ex_R true pp_example_128x128_4stage).

  Theorem pp_example_128x128_4stage_accepted :
    pingpong_gate pp_ex_rs pp_ex_R true pp_ex_ob pp_ex_AR pp_ex_uc pp_ex_sig pp_ex_plan
      pp_example_128x128_4stage = true.
  Proof. vm_compute; reflexivity. Qed.

  Theorem pp_example_128x128_4stage_sound :
    forall bo tc T C, 1 <= C ->
      bridge_safe (pp_st0 (ppk_rp pp_ex_rs pp_ex_R true pp_ex_ob pp_ex_AR))
        (pingpong_trace pp_ex_rs pp_ex_R true bo tc T C pp_example_128x128_4stage) /\
      thread_phased (pp_st0 (ppk_rp pp_ex_rs pp_ex_R true pp_ex_ob pp_ex_AR))
        (pingpong_trace pp_ex_rs pp_ex_R true bo tc T C pp_example_128x128_4stage).
  Proof.
    exact (pingpong_gate_sound pp_ex_rs pp_ex_R true pp_ex_ob pp_ex_AR
             pp_ex_uc pp_ex_sig pp_ex_plan pp_example_128x128_4stage
             pp_example_128x128_4stage_accepted).
  Qed.
End PPExample128x128.
