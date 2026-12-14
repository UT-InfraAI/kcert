(** * Fused FP32 Winograd F(2x2, 3x3) async-sync-proved composite term
      (#1697, #1706 Wave 2 Slice 5)

    Builds the fused FP32 Winograd F(2x2, 3x3) convolution kernel of
    emit/WinogradConvPrinter.v as a verified 2-stage [cp.async] input-patch ring +
    dual-scratch kernel ([wg_kernel]) with [nt = 256] threads (8 warps) and 4 SMEM slots:
    - Buffer 0 (depth 2, slots 0..1): 2-stage [cp.async.cg] input-patch ring,
      [COPIES * 4096] bytes per slot;
    - Buffer 1 (depth 1, slot 2): 16,640-byte scratch holding transformed weights [U = G g G^T]
      during the channel-chunk loop and epilogue transpose half [h = 0] ([jj in {0, 1}]) during
      the output-transform rounds;
    - Buffer 2 (depth 1, slot 3): 16,640-byte scratch holding transformed patches [V = B^T d B]
      during the channel-chunk loop and epilogue transpose half [h = 1] ([jj in {2, 3}]) during
      the output-transform rounds.

    Part 1 proves one-role [bridge_safe /\ thread_settled] directly over [AsyncRingOneRole.arun]
    and [PtxEpochBridge.settle_run] for every branch oracle [bo] and every trip-count oracle
    [tc] ([wg_gate_one_role]).
    Part 2 builds [wgc_kernel cfg] with the exact FP32 Winograd operation order of
    emit/WinogradConvPrinter.v and exports [wgc_gate_one_role]. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingOps FloatingConversions
  NormalizedFloating NormalizedTypes NormalizedPrimitive ScalarOps.
From Kcert.Spec.machine Require Import Memref LaunchContext EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency AsyncPrimGuard
  AsyncKernelExt AsyncProjection AsyncEpochBridge AsyncRingOneRole AsyncSchedBlock AsyncVxKernel
  AsyncGenMonad.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

(** ============================================================================ *)
(** ** Part 1: 2-Stage Input Ring + Dual-Scratch Trail Protocol ([wg_kernel])    *)
(** ============================================================================ *)

Definition wg_nt : nat := 256.
Definition wg_nslot : nat := 4.

Definition wg_rs : ring_spec :=
  mk_ring_spec [0] 2
    (fun b => if Nat.eqb b 0 then 2 else 1)
    (fun b => match b with 0 => 0 | 1 => 2 | 2 => 3 | _ => 4 end)
    1 false (fun _ => false) (fun _ => 1).

Definition wg_rcfg : async_check_cfg := ring_spec_cfg wg_rs.

Record wg_kernel : Type := mk_wg_kernel {
  wk_single : bool;
  wk_init : async_mlir_stmt;
  wk_first : async_mlir_stmt;
  wk_item_iv : string; wk_item_lo : string; wk_item_up : string; wk_item_st : string;
  wk_item_pre : async_mlir_stmt;
  wk_ch_iv : string; wk_ch_up : string; wk_ch_args : list loop_arg;
  wk_ch_wload : async_mlir_stmt;
  wk_ch_next : async_mlir_stmt;
  wk_ch_u : async_mlir_stmt;
  wk_ch_v : async_mlir_stmt;
  wk_ch_fma : async_mlir_stmt;
  wk_next : async_mlir_stmt;
  wk_ep_pre : async_mlir_stmt;
  wk_r0_st : async_mlir_stmt;
  wk_r0_rd : async_mlir_stmt;
  wk_r1_st : async_mlir_stmt;
  wk_r1_rd : async_mlir_stmt }.

Section WinogradProof.

Local Notation tr bo tc it p s := (stmt_trace (fun _ => wg_nt) bo tc wg_rcfg [0] false it p s).
Local Notation rbar := (AsyncRingOneRole.rbar (wg_nt + 0)).
Local Notation arun := (AsyncRingOneRole.arun wg_nslot wg_nslot (wg_nt + 0)).

Local Lemma Hwg_nt : layout_okb 1 (fun _ => wg_nt) = true.
Proof. reflexivity. Qed.

Local Lemma Hwg_nt0 : layout_okb 1 (fun _ => wg_nt + 0) = true.
Proof. reflexivity. Qed.

(** *** Decidable shape predicates for [wg_kernel] *)

Fixpoint wg_sc_okb (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncSkip | AsyncPrim _ | AsyncNvvm (NvvmGlobalPtr _ _ _ _ _)
  | AsyncNvvm (NvvmGlobalVecStore _ _ _ _ _ _ _) => true
  | AsyncSeq x y => wg_sc_okb x && wg_sc_okb y
  | AsyncLocalIf _ b => wg_sc_okb b
  | AsyncBranchIf _ x eo => wg_sc_okb x && match eo with Some y => wg_sc_okb y | None => true end
  | _ => false
  end.

Fixpoint wg_store_one_okb (buf stg : nat) (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncSmemStore _ _ r _ | AsyncNvvm (NvvmSmemStoreN _ r _ _) =>
      Nat.eqb (ssr_buf r) buf && Nat.eqb (ssr_stage r) stg
  | AsyncSeq x y =>
      (wg_sc_okb x && wg_store_one_okb buf stg y) || (wg_store_one_okb buf stg x && wg_sc_okb y)
  | _ => false
  end.

Fixpoint wg_cp_body_okb (stg : nat) (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncNvvm (NvvmCpAsyncSharedGlobalN _ r _ _) | AsyncNvvm (NvvmCpAsyncSharedGlobal r _ _ _ _) =>
      Nat.eqb (ssr_buf r) 0 && Nat.eqb (ssr_stage r) stg
  | AsyncSeq x y =>
      (wg_sc_okb x && wg_cp_body_okb stg y) || (wg_cp_body_okb stg x && wg_sc_okb y)
  | _ => false
  end.

Definition wg_cp_grp_okb (stg : nat) (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncSeq body (AsyncNvvm NvvmCpAsyncCommitGroup) => wg_cp_body_okb stg body
  | _ => false
  end.

Fixpoint wg_first_okb (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncBranchIf _ tb (Some eb) => wg_cp_grp_okb 0 tb && wg_store_one_okb 0 0 eb
  | AsyncSeq x y => wg_sc_okb x && wg_first_okb y
  | _ => false
  end.

Fixpoint wg_opt_grp_okb (stg : nat) (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncBranchIf _ tb None => wg_cp_grp_okb stg tb
  | AsyncSeq x y => wg_sc_okb x && wg_opt_grp_okb stg y
  | _ => false
  end.

Fixpoint wg_rd0_okb (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncSkip | AsyncPrim _ | AsyncNvvm (NvvmGlobalPtr _ _ _ _ _)
  | AsyncNvvm (NvvmGlobalVecStore _ _ _ _ _ _ _) => true
  | AsyncNvvm (NvvmSmemLoadAt _ _ r _) | AsyncSmemLoad _ _ r _ =>
      Nat.eqb (ssr_buf r) 0 && Nat.eqb (ssr_stage r) 0
  | AsyncSeq x y => wg_rd0_okb x && wg_rd0_okb y
  | AsyncLocalIf _ b => wg_sc_okb b
  | AsyncBranchIf _ x eo => wg_rd0_okb x && match eo with Some y => wg_rd0_okb y | None => true end
  | _ => false
  end.

Definition wg_v_okb (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncSeq x y => wg_rd0_okb x && wg_store_one_okb 2 0 y
  | _ => false
  end.

Fixpoint wg_rd12_okb (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncSkip | AsyncPrim _ | AsyncNvvm (NvvmGlobalPtr _ _ _ _ _)
  | AsyncNvvm (NvvmGlobalVecStore _ _ _ _ _ _ _) => true
  | AsyncNvvm (NvvmSmemLoadAt _ _ r _) | AsyncSmemLoad _ _ r _ =>
      (Nat.eqb (ssr_buf r) 1 || Nat.eqb (ssr_buf r) 2) && Nat.eqb (ssr_stage r) 0
  | AsyncSeq x y => wg_rd12_okb x && wg_rd12_okb y
  | AsyncLocalIf _ b => wg_sc_okb b
  | AsyncBranchIf _ x eo => wg_rd12_okb x && match eo with Some y => wg_rd12_okb y | None => true end
  | _ => false
  end.

Definition wg_ep_st_okb (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncSeq x y => wg_store_one_okb 1 0 x && wg_store_one_okb 2 0 y
  | _ => false
  end.

Definition wg_okb (k : wg_kernel) : bool :=
  wg_store_one_okb 0 1 (wk_init k) &&
  wg_first_okb (wk_first k) &&
  wg_sc_okb (wk_item_pre k) &&
  wg_sc_okb (wk_ch_wload k) &&
  (if wk_single k then wg_sc_okb (wk_ch_next k) else wg_opt_grp_okb 1 (wk_ch_next k)) &&
  wg_store_one_okb 1 0 (wk_ch_u k) &&
  wg_v_okb (wk_ch_v k) &&
  wg_rd12_okb (wk_ch_fma k) &&
  wg_opt_grp_okb 0 (wk_next k) &&
  wg_sc_okb (wk_ep_pre k) &&
  wg_ep_st_okb (wk_r0_st k) &&
  wg_rd12_okb (wk_r0_rd k) &&
  wg_ep_st_okb (wk_r1_st k) &&
  wg_rd12_okb (wk_r1_rd k).

(** *** Action trace of [wg_kernel] *)
Section Trace.
Variable bo : list nat -> bool.
Variable tc : list nat -> nat.

Definition wg_ch_trace (p : list nat) (k : wg_kernel) (ch : nat) : list epoch_action :=
  tr bo tc ch (p ++ [ch; 0]) (wk_ch_wload k) ++
  [ActCpAsyncWait 0 0; rbar] ++
  tr bo tc ch (p ++ [ch; 1]) (wk_ch_next k) ++
  tr bo tc ch (p ++ [ch; 2]) (wk_ch_u k) ++
  tr bo tc ch (p ++ [ch; 3]) (wk_ch_v k) ++
  [rbar] ++
  tr bo tc ch (p ++ [ch; 4]) (wk_ch_fma k).

Definition wg_item_trace (p : list nat) (k : wg_kernel) (it : nat) : list epoch_action :=
  tr bo tc 0 (p ++ [it; 0]) (wk_item_pre k) ++
  (if wk_single k then
     wg_ch_trace (p ++ [it; 1]) k 0 ++ [rbar]
   else
     concat (map (wg_ch_trace (p ++ [it; 1]) k) (seq 0 (tc (p ++ [it; 1])))) ++
     [ActCpAsyncWait 0 0; rbar]) ++
  tr bo tc 0 (p ++ [it; 2]) (wk_next k) ++
  tr bo tc 0 (p ++ [it; 3]) (wk_ep_pre k) ++
  tr bo tc 0 (p ++ [it; 4]) (wk_r0_st k) ++
  [rbar] ++
  tr bo tc 0 (p ++ [it; 5]) (wk_r0_rd k) ++
  [rbar] ++
  tr bo tc 0 (p ++ [it; 6]) (wk_r1_st k) ++
  [rbar] ++
  tr bo tc 0 (p ++ [it; 7]) (wk_r1_rd k) ++
  [rbar].

Definition wg_trace (k : wg_kernel) : list epoch_action :=
  tr bo tc 0 [0] (wk_init k) ++
  tr bo tc 0 [1] (wk_first k) ++
  concat (map (wg_item_trace [2] k) (seq 0 (tc [2]))).

(** *** Abstract-machine helpers *)
Lemma arun_app_wg : forall xs ys a,
  arun a (xs ++ ys) = match arun a xs with Some a' => arun a' ys | None => None end.
Proof. exact (arun_app wg_nslot wg_nslot (wg_nt + 0)). Qed.

Lemma prim_sc_wg : forall pr, forallb is_sc (lower_prim_actions [0] pr) = true.
Proof.
  intros pr. unfold lower_prim_actions. cbn. rewrite app_nil_r, forallb_app.
  apply andb_true_intro. split; apply forallb_forall; intros x Hx;
    apply in_map_iff in Hx as (y & <- & _); reflexivity.
Qed.

Lemma arun_all_sc_wg : forall l a, forallb is_sc l = true -> arun a l = Some a.
Proof.
  induction l as [|x l IH]; intros a H; [reflexivity|].
  cbn [forallb] in H. apply andb_prop in H as [Hx Hl].
  cbn [AsyncRingOneRole.arun].
  destruct x; try discriminate Hx; cbn [astep]; destruct r; try discriminate Hx; exact (IH a Hl).
Qed.

Lemma settle_all_sc_wg : forall l t, forallb is_sc l = true -> settle_run t l = Some t.
Proof.
  induction l as [|x l IH]; intros t H; [reflexivity|].
  cbn [forallb] in H. apply andb_prop in H as [Hx Hl].
  cbn [settle_run]. destruct t. destruct x; try discriminate Hx; cbn [settle_step]; exact (IH _ Hl).
Qed.

Lemma wg_tr_sc : forall s it path, wg_sc_okb s = true -> forallb is_sc (tr bo tc it path s) = true.
Proof.
  intro s. induction s as [pr|op|dst pt sl w|v pt sl w|bn|iv lo up st ia b IHb|rp act el tb eo IHt IHe|c tb eo IHt IHe|s1 s2 IHs1 IHs2| |c b IHb|c rs tb eb IHt IHe] using sb_stmt_ind;
    intros it path Hok; cbn [wg_sc_okb] in Hok; try discriminate; cbn [stmt_trace].
  - apply prim_sc_wg.
  - destruct op; try discriminate; cbn [lower_nvvm_op flat_map app]; rewrite ?app_nil_r;
      apply forallb_forall; intros x Hx;
      try (destruct Hx as [<-|[<-|[<-|[]]]]; reflexivity);
      try (apply in_map_iff in Hx as (y & <- & _); reflexivity).
  - apply andb_prop in Hok as [H1 H2]. destruct (bo path); [exact (IHt _ _ H1)|].
    destruct eo as [eb|]; [exact (IHe _ _ H2)|reflexivity].
  - apply andb_prop in Hok as [H1 H2]. rewrite forallb_app, (IHs1 _ _ H1), (IHs2 _ _ H2). reflexivity.
  - reflexivity.
  - exact (IHb _ _ Hok).
Qed.

Definition wg_target_slot (buf stg it : nat) : nat :=
  match buf with
  | 0 => (it + stg) mod 2
  | 1 => 2
  | 2 => 3
  | _ => 4
  end.

Lemma wg_slot_index_eq : forall r buf stg it,
  ssr_buf r = buf -> ssr_stage r = stg -> buf < 3 ->
  acc_slot_index wg_rcfg r it = wg_target_slot buf stg it.
Proof.
  intros [ptr rb rs] buf stg it Hb Hs Hlt. cbn [ssr_buf ssr_stage] in Hb, Hs. subst rb rs.
  unfold wg_rcfg, ring_spec_cfg, wg_rs, wg_target_slot. cbn.
  destruct buf as [|[|[|b']]]; [reflexivity| | |lia]; rewrite Nat.mod_1_r; lia.
Qed.

Lemma wg_target_slot_lt : forall buf stg it, buf < 3 -> wg_target_slot buf stg it < wg_nslot.
Proof.
  intros [|[|[|b']]] stg it Hlt; try lia; unfold wg_target_slot, wg_nslot.
  - pose proof (Nat.mod_upper_bound (it + stg) 2 ltac:(lia)). lia.
  - lia.
  - lia.
Qed.

Lemma wg_store_one_run : forall s buf stg it path,
  wg_store_one_okb buf stg s = true -> buf < 3 ->
  let sl := wg_target_slot buf stg it in
  (forall a, nat_in_list sl (ainf a) = false ->
     arun a (tr bo tc it path s) = Some (mk_astate (aq a) (ap a) (set_av (aav a) sl) (av a))) /\
  (forall t, ts_l t = false -> nat_in_list sl (ts_w t) = false -> nat_in_list sl (ts_r t) = false ->
     settle_run t (tr bo tc it path s) =
     Some (mk_thread_sync (sl :: ts_w t) (ts_r t) (ts_m t) (ts_f t) (ts_fm t) (ts_a t) (ts_e t) false (ts_cp t) (ts_wg t) (ts_bulk t))).
Proof.
  intro s. induction s as [pr|op|dst pt r w|v pt r w|bn|iv lo up st ia b IHb|rp act el tb eo IHt IHe|c tb eo IHt IHe|s1 s2 IHs1 IHs2| |c b IHb|c rs tb eb IHt IHe] using sb_stmt_ind;
    intros buf stg it path Hok Hlt; cbn [wg_store_one_okb] in Hok; try discriminate.
  - destruct op; try discriminate.
    apply andb_prop in Hok as [Hb Hs]. apply Nat.eqb_eq in Hb, Hs.
    assert (Esl : acc_slot_index wg_rcfg dst_slot it = wg_target_slot buf stg it)
      by (apply wg_slot_index_eq; assumption).
    assert (Hsl : wg_target_slot buf stg it < wg_nslot) by (apply wg_target_slot_lt; exact Hlt).
    assert (Hsc : forallb is_sc (map (ActScalarRegRead 0) (map fst (smem_store_words w0 ws))) = true).
    { clear. induction (map fst (smem_store_words w0 ws)) as [|x l IH]; [reflexivity|exact IH]. }
    split.
    + intros a Hnf. cbn [stmt_trace lower_nvvm_op flat_map]. rewrite app_nil_r, Esl, arun_app_wg, (arun_all_sc_wg _ a Hsc).
      cbn [AsyncRingOneRole.arun astep]. rewrite (proj2 (Nat.ltb_lt _ _) Hsl), Hnf. reflexivity.
    + intros t Hl Hnw Hnr. cbn [stmt_trace lower_nvvm_op flat_map]. rewrite app_nil_r, Esl, settle_run_app, (settle_all_sc_wg _ t Hsc).
      destruct t as [tw trd tmb tf tfm tar tae tl tcp twg tbk]; cbn [ts_l ts_w ts_r] in *.
      subst tl. cbn [settle_run settle_step no_slot_of forallb negb]. rewrite Hnw, Hnr. reflexivity.
  - apply andb_prop in Hok as [Hb Hs]. apply Nat.eqb_eq in Hb, Hs.
    assert (Esl : acc_slot_index wg_rcfg r it = wg_target_slot buf stg it)
      by (apply wg_slot_index_eq; assumption).
    assert (Hsl : wg_target_slot buf stg it < wg_nslot) by (apply wg_target_slot_lt; exact Hlt).
    split.
    + intros a Hnf. cbn [stmt_trace map]. rewrite Esl.
      cbn [AsyncRingOneRole.arun astep]. rewrite (proj2 (Nat.ltb_lt _ _) Hsl), Hnf. reflexivity.
    + intros t Hl Hnw Hnr. cbn [stmt_trace map]. rewrite Esl.
      destruct t as [tw trd tmb tf tfm tar tae tl tcp twg tbk]; cbn [ts_l ts_w ts_r] in *.
      subst tl. cbn [settle_run settle_step no_slot_of forallb negb]. rewrite Hnw, Hnr. reflexivity.
  - apply orb_prop in Hok as [H|H]; apply andb_prop in H as [H1 H2].
    + destruct (IHs2 buf stg it (path ++ [1]) H2 Hlt) as [Ha2 Ht2].
      split.
      * intros a Hnf. cbn [stmt_trace]. rewrite arun_app_wg, (arun_all_sc_wg _ a (wg_tr_sc _ _ _ H1)). exact (Ha2 a Hnf).
      * intros t Hl Hnw Hnr. cbn [stmt_trace]. rewrite settle_run_app, (settle_all_sc_wg _ t (wg_tr_sc _ _ _ H1)). exact (Ht2 t Hl Hnw Hnr).
    + destruct (IHs1 buf stg it (path ++ [0]) H1 Hlt) as [Ha1 Ht1].
      split.
      * intros a Hnf. cbn [stmt_trace]. rewrite arun_app_wg, (Ha1 a Hnf), (arun_all_sc_wg _ _ (wg_tr_sc _ _ _ H2)). reflexivity.
      * intros t Hl Hnw Hnr. cbn [stmt_trace]. rewrite settle_run_app, (Ht1 t Hl Hnw Hnr), (settle_all_sc_wg _ _ (wg_tr_sc _ _ _ H2)). reflexivity.
Qed.

Lemma wg_cp_body_run : forall s stg it path,
  wg_cp_body_okb stg s = true ->
  let sl := (it + stg) mod 2 in
  (forall a, nat_in_list sl (ainf a) = false ->
     arun a (tr bo tc it path s) = Some (mk_astate (aq a) (sl :: ap a) (aav a) (av a))) /\
  (forall t, ts_l t = false -> nat_in_list sl (ts_w t) = false -> nat_in_list sl (ts_r t) = false ->
     settle_run t (tr bo tc it path s) =
     Some (mk_thread_sync (ts_w t) (ts_r t) (ts_m t) (ts_f t) (ts_fm t) (ts_a t) (ts_e t) false (gq_issue [sl] (ts_cp t)) (ts_wg t) (ts_bulk t))).
Proof.
  intro s. induction s as [pr|op|dst pt r w|v pt r w|bn|iv lo up st ia b IHb|rp act el tb eo IHt IHe|c tb eo IHt IHe|s1 s2 IHs1 IHs2| |c b IHb|c rs tb eb IHt IHe] using sb_stmt_ind;
    intros stg it path Hok; cbn [wg_cp_body_okb] in Hok; try discriminate.
  - destruct op; try discriminate; apply andb_prop in Hok as [Hb Hs]; apply Nat.eqb_eq in Hb, Hs;
      assert (Esl : acc_slot_index wg_rcfg dst_slot it = (it + stg) mod 2)
        by (exact (wg_slot_index_eq dst_slot 0 stg it Hb Hs ltac:(lia)));
      assert (Hsl : (it + stg) mod 2 < wg_nslot) by (pose proof (Nat.mod_upper_bound (it + stg) 2 ltac:(lia)); unfold wg_nslot; lia).
    + split.
      * intros a Hnf. cbn [stmt_trace lower_nvvm_op flat_map map]. rewrite ?app_nil_r, Esl.
        cbn [AsyncRingOneRole.arun astep]. rewrite (proj2 (Nat.ltb_lt _ _) Hsl), Hnf. reflexivity.
      * intros t Hl Hnw Hnr. cbn [stmt_trace lower_nvvm_op flat_map map]. rewrite ?app_nil_r, Esl.
        destruct t as [tw trd tmb tf tfm tar tae tl tcp twg tbk]; cbn [ts_l ts_w ts_r] in *.
        subst tl. cbn [settle_run settle_step no_slot_of forallb negb]. rewrite Hnw, Hnr. reflexivity.
    + split.
      * intros a Hnf. cbn [stmt_trace lower_nvvm_op flat_map map]. rewrite ?app_nil_r, Esl.
        cbn [AsyncRingOneRole.arun astep]. rewrite (proj2 (Nat.ltb_lt _ _) Hsl), Hnf. reflexivity.
      * intros t Hl Hnw Hnr. cbn [stmt_trace lower_nvvm_op flat_map map]. rewrite ?app_nil_r, Esl.
        destruct t as [tw trd tmb tf tfm tar tae tl tcp twg tbk]; cbn [ts_l ts_w ts_r] in *.
        subst tl. cbn [settle_run settle_step no_slot_of forallb negb]. rewrite Hnw, Hnr. reflexivity.
  - apply orb_prop in Hok as [H|H]; apply andb_prop in H as [H1 H2].
    + destruct (IHs2 stg it (path ++ [1]) H2) as [Ha2 Ht2].
      split.
      * intros a Hnf. cbn [stmt_trace]. rewrite arun_app_wg, (arun_all_sc_wg _ a (wg_tr_sc _ _ _ H1)). exact (Ha2 a Hnf).
      * intros t Hl Hnw Hnr. cbn [stmt_trace]. rewrite settle_run_app, (settle_all_sc_wg _ t (wg_tr_sc _ _ _ H1)). exact (Ht2 t Hl Hnw Hnr).
    + destruct (IHs1 stg it (path ++ [0]) H1) as [Ha1 Ht1].
      split.
      * intros a Hnf. cbn [stmt_trace]. rewrite arun_app_wg, (Ha1 a Hnf), (arun_all_sc_wg _ _ (wg_tr_sc _ _ _ H2)). reflexivity.
      * intros t Hl Hnw Hnr. cbn [stmt_trace]. rewrite settle_run_app, (Ht1 t Hl Hnw Hnr), (settle_all_sc_wg _ _ (wg_tr_sc _ _ _ H2)). reflexivity.
Qed.

Lemma wg_cp_grp_run : forall s stg it path,
  wg_cp_grp_okb stg s = true ->
  let sl := (it + stg) mod 2 in
  (forall a, ap a = [] -> nat_in_list sl (ainf a) = false ->
     arun a (tr bo tc it path s) = Some (mk_astate (aq a ++ [[sl]]) [] (aav a) (av a))) /\
  (forall t, ts_l t = false -> nat_in_list sl (ts_w t) = false -> nat_in_list sl (ts_r t) = false ->
     settle_run t (tr bo tc it path s) =
     Some (mk_thread_sync (ts_w t) (ts_r t) (ts_m t) (ts_f t) (ts_fm t) (ts_a t) (ts_e t) false (gq_commit (gq_issue [sl] (ts_cp t))) (ts_wg t) (ts_bulk t))).
Proof.
  intros s stg it path Hok. unfold wg_cp_grp_okb in Hok.
  destruct s as [| | | | | | | |body c| | |]; try discriminate.
  destruct c as [|op| | | | | | | | | |]; try discriminate.
  destruct op; try discriminate.
  destruct (wg_cp_body_run body stg it (path ++ [0]) Hok) as [Ha Ht].
  split.
  - intros a Hap Hnf. cbn [stmt_trace]. rewrite arun_app_wg, (Ha a Hnf).
    cbn [lower_nvvm_op flat_map app AsyncRingOneRole.arun astep]. rewrite Hap. reflexivity.
  - intros t Hl Hnw Hnr. cbn [stmt_trace]. rewrite settle_run_app, (Ht t Hl Hnw Hnr).
    cbn [lower_nvvm_op flat_map app settle_run settle_step]. reflexivity.
Qed.

Lemma wg_opt_grp_run : forall s stg it path,
  wg_opt_grp_okb stg s = true ->
  let sl := (it + stg) mod 2 in
  (forall a, aq a = [] -> ap a = [] ->
     exists a', arun a (tr bo tc it path s) = Some a' /\ ap a' = [] /\ aav a' = aav a /\
       (aq a' = [] \/ aq a' = [[sl]])) /\
  (forall t, settled_at t ->
     exists t', settle_run t (tr bo tc it path s) = Some t' /\ settled_at t').
Proof.
  intro s. induction s as [pr|op|dst pt r w|v pt r w|bn|iv lo up st ia b IHb|rp act el tb eo IHt IHe|c tb eo IHt IHe|s1 s2 IHs1 IHs2| |c b IHb|c rs tb eb IHt IHe] using sb_stmt_ind;
    intros stg it path Hok; cbn [wg_opt_grp_okb] in Hok; try discriminate.
  - destruct eo; [discriminate|].
    destruct (wg_cp_grp_run tb stg it (path ++ [0]) Hok) as [Ha Ht].
    split.
    + intros a Haq Hap. cbn [stmt_trace]. destruct (bo path).
      * assert (Hnf : nat_in_list ((it + stg) mod 2) (ainf a) = false) by (unfold ainf; rewrite Haq, Hap; reflexivity).
        rewrite (Ha a Hap Hnf). eexists. repeat split; [right; rewrite Haq; reflexivity].
      * exists a. repeat split; [exact Hap | left; exact Haq].
    + intros t Hset. destruct Hset as (Hw & Hr & Hm & Hf & Hfm & Har & Hae & Hl).
      cbn [stmt_trace]. destruct (bo path).
      * rewrite (Ht t Hl ltac:(rewrite Hw; reflexivity) ltac:(rewrite Hr; reflexivity)).
        eexists. split; [reflexivity|]. rewrite Hw, Hr, Hm, Hf, Hfm, Har, Hae. repeat split.
      * exists t. split; [reflexivity|]. repeat split; assumption.
  - apply andb_prop in Hok as [H1 H2].
    destruct (IHs2 stg it (path ++ [1]) H2) as [Ha2 Ht2].
    split.
    + intros a Haq Hap. cbn [stmt_trace]. rewrite arun_app_wg, (arun_all_sc_wg _ a (wg_tr_sc _ _ _ H1)). exact (Ha2 a Haq Hap).
    + intros t Hset. cbn [stmt_trace]. rewrite settle_run_app, (settle_all_sc_wg _ t (wg_tr_sc _ _ _ H1)). exact (Ht2 t Hset).
Qed.

Lemma wg_tr_rd0 : forall s it path,
  wg_rd0_okb s = true ->
  forall x, In x (tr bo tc it path s) -> is_sc x = true \/ x = ActGenericRead 0 (it mod 2).
Proof.
  intro s. induction s as [pr|op|dst pt r w|v pt r w|bn|iv lo up st ia b IHb|rp act el tb eo IHt IHe|c tb eo IHt IHe|s1 s2 IHs1 IHs2| |c b IHb|c rs tb eb IHt IHe] using sb_stmt_ind;
    intros it path Hok x Hx; cbn [wg_rd0_okb] in Hok; try discriminate; cbn [stmt_trace] in Hx.
  - left. pose proof (prim_sc_wg pr) as Hp. rewrite forallb_forall in Hp. exact (Hp x Hx).
  - destruct op; try discriminate; cbn [lower_nvvm_op flat_map app] in Hx; rewrite ?app_nil_r in Hx.
    + left. destruct Hx as [<-|[<-|[<-|[]]]]; reflexivity.
    + left. apply in_map_iff in Hx as (y & <- & _); reflexivity.
    + apply andb_prop in Hok as [Hb Hs]. apply Nat.eqb_eq in Hb, Hs.
      rewrite (wg_slot_index_eq src_slot 0 0 it Hb Hs ltac:(lia)) in Hx.
      unfold wg_target_slot in Hx. rewrite Nat.add_0_r in Hx.
      destruct Hx as [<-|[<-|[]]]; [right; reflexivity|left; reflexivity].
  - apply andb_prop in Hok as [Hb Hs]. apply Nat.eqb_eq in Hb, Hs.
    rewrite (wg_slot_index_eq r 0 0 it Hb Hs ltac:(lia)) in Hx.
    unfold wg_target_slot in Hx. rewrite Nat.add_0_r in Hx.
    destruct Hx as [<-|[]]. right; reflexivity.
  - apply andb_prop in Hok as [H1 H2]. destruct (bo path); [exact (IHt _ _ H1 _ Hx)|].
    destruct eo as [eb|]; [exact (IHe _ _ H2 _ Hx)|contradiction].
  - apply andb_prop in Hok as [H1 H2]. apply in_app_iff in Hx as [Hx|Hx]; [exact (IHs1 _ _ H1 _ Hx)|exact (IHs2 _ _ H2 _ Hx)].
  - contradiction.
  - left. pose proof (wg_tr_sc b it (path ++ [0]) Hok) as Hsc. rewrite forallb_forall in Hsc. exact (Hsc x Hx).
Qed.

Lemma wg_tr_rd12 : forall s it path,
  wg_rd12_okb s = true ->
  forall x, In x (tr bo tc it path s) -> is_sc x = true \/ x = ActGenericRead 0 2 \/ x = ActGenericRead 0 3.
Proof.
  intro s. induction s as [pr|op|dst pt r w|v pt r w|bn|iv lo up st ia b IHb|rp act el tb eo IHt IHe|c tb eo IHt IHe|s1 s2 IHs1 IHs2| |c b IHb|c rs tb eb IHt IHe] using sb_stmt_ind;
    intros it path Hok x Hx; cbn [wg_rd12_okb] in Hok; try discriminate; cbn [stmt_trace] in Hx.
  - left. pose proof (prim_sc_wg pr) as Hp. rewrite forallb_forall in Hp. exact (Hp x Hx).
  - destruct op; try discriminate; cbn [lower_nvvm_op flat_map app] in Hx; rewrite ?app_nil_r in Hx.
    + left. destruct Hx as [<-|[<-|[<-|[]]]]; reflexivity.
    + left. apply in_map_iff in Hx as (y & <- & _); reflexivity.
    + apply andb_prop in Hok as [Hb Hs]. apply Nat.eqb_eq in Hs.
      apply orb_prop in Hb as [Hb|Hb]; apply Nat.eqb_eq in Hb;
        [rewrite (wg_slot_index_eq src_slot 1 0 it Hb Hs ltac:(lia)) in Hx
        |rewrite (wg_slot_index_eq src_slot 2 0 it Hb Hs ltac:(lia)) in Hx];
        unfold wg_target_slot in Hx;
        destruct Hx as [<-|[<-|[]]]; [right; left; reflexivity|left; reflexivity|right; right; reflexivity|left; reflexivity].
  - apply andb_prop in Hok as [Hb Hs]. apply Nat.eqb_eq in Hs.
    apply orb_prop in Hb as [Hb|Hb]; apply Nat.eqb_eq in Hb;
      [rewrite (wg_slot_index_eq r 1 0 it Hb Hs ltac:(lia)) in Hx
      |rewrite (wg_slot_index_eq r 2 0 it Hb Hs ltac:(lia)) in Hx];
      unfold wg_target_slot in Hx; destruct Hx as [<-|[]]; [right; left; reflexivity|right; right; reflexivity].
  - apply andb_prop in Hok as [H1 H2]. destruct (bo path); [exact (IHt _ _ H1 _ Hx)|].
    destruct eo as [eb|]; [exact (IHe _ _ H2 _ Hx)|contradiction].
  - apply andb_prop in Hok as [H1 H2]. apply in_app_iff in Hx as [Hx|Hx]; [exact (IHs1 _ _ H1 _ Hx)|exact (IHs2 _ _ H2 _ Hx)].
  - contradiction.
  - left. pose proof (wg_tr_sc b it (path ++ [0]) Hok) as Hsc. rewrite forallb_forall in Hsc. exact (Hsc x Hx).
Qed.

Lemma wg_reads_run : forall l a,
  (forall x, In x l -> is_sc x = true \/
     exists sl, sl < wg_nslot /\ nat_in_list sl (ainf a) = false /\ nth sl (aav a) false = true /\ x = ActGenericRead 0 sl) ->
  arun a l = Some a.
Proof.
  induction l as [|x l IH]; intros a Hx; [reflexivity|].
  cbn [AsyncRingOneRole.arun].
  destruct (Hx x (or_introl eq_refl)) as [Hsc|(sl & Hlt & Hnf & Hav & ->)].
  - destruct x; try discriminate Hsc; cbn [astep]; destruct r; try discriminate Hsc;
      exact (IH a (fun y Hy => Hx y (or_intror Hy))).
  - cbn [astep]. rewrite (proj2 (Nat.ltb_lt _ _) Hlt), Hnf, Hav. cbn.
    exact (IH a (fun y Hy => Hx y (or_intror Hy))).
Qed.

Lemma wg_reads_settle : forall l t (P : nat -> Prop),
  ts_l t = false ->
  (forall sl, P sl -> nat_in_list sl (ts_w t) = false) ->
  (forall x, In x l -> is_sc x = true \/ exists sl, P sl /\ x = ActGenericRead 0 sl) ->
  exists t', settle_run t l = Some t' /\ ts_l t' = false /\ ts_w t' = ts_w t /\
    (forall y, nat_in_list y (ts_r t') = true -> nat_in_list y (ts_r t) = true \/ P y).
Proof.
  induction l as [|x l IH]; intros t P Hl Hnw Hx.
  - exists t. repeat split; [exact Hl|intros y Hy; left; exact Hy].
  - cbn [settle_run].
    destruct (Hx x (or_introl eq_refl)) as [Hsc|(sl & Hsl & ->)].
    + destruct t; destruct x; try discriminate Hsc; cbn [settle_step];
        exact (IH _ P Hl Hnw (fun y Hy => Hx y (or_intror Hy))).
    + destruct t as [tw trd tmb tf tfm tar tae tl tcp twg tbk]; cbn [ts_l ts_w ts_r] in *.
      subst tl. cbn [settle_step no_slot_of forallb negb]. rewrite (Hnw sl Hsl). cbn.
      destruct (IH (mk_thread_sync tw (sl :: trd) tmb tf tfm tar tae false tcp twg tbk) P eq_refl Hnw
                  (fun y Hy => Hx y (or_intror Hy))) as (t' & Et' & Hl' & Hw' & Hr').
      exists t'. repeat split; [exact Et'|exact Hl'|exact Hw'|].
      intros y Hy. destruct (Hr' y Hy) as [H1|H2]; [|right; exact H2].
      cbn [ts_r] in H1. unfold nat_in_list in H1 |- *. cbn in H1.
      apply orb_prop in H1 as [H1|H1]; [apply Nat.eqb_eq in H1; subst; right; exact Hsl|left; exact H1].
Qed.

(** *** Core invariants *)
Definition wg_ch_inv (ch : nat) (a : astate) (t : thread_sync) : Prop :=
  ap a = [] /\
  length (aav a) = wg_nslot /\
  nth ((ch + 1) mod 2) (aav a) false = true /\
  ((aq a = [] /\ nth (ch mod 2) (aav a) false = true) \/ aq a = [[ch mod 2]]) /\
  ts_l t = false.

Definition wg_item_inv (a : astate) (t : thread_sync) : Prop := wg_ch_inv 0 a t.

Lemma mod2_neq_succ : forall n, n mod 2 <> (n + 1) mod 2.
Proof.
  intros n. pose proof (Nat.mod_upper_bound n 2 ltac:(lia)) as H.
  assert (E : (n + 1) mod 2 = (n mod 2 + 1) mod 2) by (rewrite Nat.Div0.add_mod_idemp_l; reflexivity).
  rewrite E. destruct (n mod 2) as [|[|k]]; [discriminate|discriminate|lia].
Qed.

Lemma nth_set_av_same : forall l k, k < length l -> nth k (set_av l k) false = true.
Proof.
  intros l k Hk. rewrite nth_set_av. right. split; [reflexivity|exact Hk].
Qed.

Lemma nth_set_av_other : forall l j k, j <> k -> nth j (set_av l k) false = nth j l false.
Proof.
  intros l j k Hne.
  destruct (nth j (set_av l k) false) eqn:E1; destruct (nth j l false) eqn:E2; try reflexivity.
  - apply (proj1 (nth_set_av l k j)) in E1 as [A|[B _]]; congruence.
  - assert (H : nth j (set_av l k) false = true) by (apply (proj2 (nth_set_av l k j)); left; exact E2).
    congruence.
Qed.

Lemma wg_wait0_bar : forall ch a t,
  wg_ch_inv ch a t ->
  exists a' t',
    arun a [ActCpAsyncWait 0 0; rbar] = Some a' /\
    aq a' = [] /\ ap a' = [] /\ length (aav a') = wg_nslot /\
    nth 0 (aav a') false = true /\ nth 1 (aav a') false = true /\
    settle_run t [ActCpAsyncWait 0 0; rbar] = Some t' /\ settled_at t'.
Proof.
  intros ch a t (Hap & Hlen & Hav1 & Haq & _).
  assert (Hbits : forall v, length v = 4 -> nth (ch mod 2) v false = true -> nth ((ch + 1) mod 2) v false = true ->
            nth 0 v false = true /\ nth 1 v false = true).
  { intros v _ H0 H1. pose proof (Nat.mod_upper_bound ch 2 ltac:(lia)) as Hb.
    assert (Es : (ch + 1) mod 2 = (ch mod 2 + 1) mod 2) by (rewrite Nat.Div0.add_mod_idemp_l; reflexivity).
    rewrite Es in H1. destruct (ch mod 2) as [|[|k]]; [split; assumption|split; assumption|lia]. }
  destruct t as [tw trd tmb tf tfm tar tae tl tcp twg tbk].
  destruct Haq as [[Haq Hav0]|Haq].
  - set (a' := abar (mk_astate [] [] (aav a) (av a))).
    exists a', (mk_thread_sync [] [] [] false false [] [] false (gq_wait 0 tcp) twg tbk).
    destruct (Hbits (aav a) Hlen Hav0 Hav1) as [H0 H1].
    repeat split; try assumption.
    unfold a', AsyncRingOneRole.rbar. cbn [AsyncRingOneRole.arun astep].
    rewrite Haq, Hap. cbn. rewrite ?Nat.eqb_refl. reflexivity.
  - set (a' := abar (mk_astate [] [] (set_av (aav a) (ch mod 2)) (av a))).
    exists a', (mk_thread_sync [] [] [] false false [] [] false (gq_wait 0 tcp) twg tbk).
    assert (Hlen' : length (set_av (aav a) (ch mod 2)) = wg_nslot) by (rewrite length_set_av; exact Hlen).
    assert (Hm0 : ch mod 2 < wg_nslot) by (pose proof (Nat.mod_upper_bound ch 2 ltac:(lia)); unfold wg_nslot; lia).
    assert (Hv0 : nth (ch mod 2) (set_av (aav a) (ch mod 2)) false = true) by (apply nth_set_av_same; lia).
    assert (Hv1 : nth ((ch + 1) mod 2) (set_av (aav a) (ch mod 2)) false = true)
      by (rewrite nth_set_av_other by (symmetry; apply mod2_neq_succ); exact Hav1).
    destruct (Hbits _ Hlen' Hv0 Hv1) as [H0 H1].
    repeat split; try assumption.
    unfold a', AsyncRingOneRole.rbar. cbn [AsyncRingOneRole.arun astep].
    rewrite Haq, Hap. cbn. rewrite ?Nat.eqb_refl. reflexivity.
Qed.

Lemma wg_not_in_singleton : forall x y, x <> y -> nat_in_list x [y] = false.
Proof. intros x y H. unfold nat_in_list; cbn [existsb]. destruct (Nat.eqb_spec x y); [lia|reflexivity]. Qed.

Lemma wg_ch_step : forall p k ch a t,
  wg_okb k = true -> wg_ch_inv ch a t ->
  exists a' t',
    arun a (wg_ch_trace p k ch) = Some a' /\
    settle_run t (wg_ch_trace p k ch) = Some t' /\
    wg_ch_inv (S ch) a' t' /\
    (wk_single k = true -> aq a' = [] /\ nth 0 (aav a') false = true /\ nth 1 (aav a') false = true).
Proof.
  intros p k ch a t Hok Hinv.
  unfold wg_okb in Hok. rewrite !Bool.andb_true_iff in Hok.
  destruct Hok as (((((((((((((_ & _) & _) & Hwl) & Hnx) & Hu) & Hv) & Hfma) & _) & _) & _) & _) & _) & _).
  assert (Ewl : arun a (tr bo tc ch (p ++ [ch; 0]) (wk_ch_wload k)) = Some a)
    by (apply arun_all_sc_wg; exact (wg_tr_sc _ _ _ Hwl)).
  assert (Etwl : settle_run t (tr bo tc ch (p ++ [ch; 0]) (wk_ch_wload k)) = Some t)
    by (apply settle_all_sc_wg; exact (wg_tr_sc _ _ _ Hwl)).
  destruct (wg_wait0_bar ch a t Hinv) as (a1 & t1 & Ew1 & Hq1 & Hp1 & Hl1 & Hv10 & Hv11 & Etw1 & Hs1).
  assert (Hnx_run : exists a2 t2,
    arun a1 (tr bo tc ch (p ++ [ch; 1]) (wk_ch_next k)) = Some a2 /\
    ap a2 = [] /\ aav a2 = aav a1 /\
    (aq a2 = [] \/ aq a2 = [[(ch + 1) mod 2]]) /\
    (wk_single k = true -> aq a2 = []) /\
    settle_run t1 (tr bo tc ch (p ++ [ch; 1]) (wk_ch_next k)) = Some t2 /\
    settled_at t2).
  { destruct (wk_single k) eqn:Esing.
    - exists a1, t1.
      split; [apply arun_all_sc_wg; exact (wg_tr_sc _ _ _ Hnx)|].
      split; [exact Hp1|].
      split; [reflexivity|].
      split; [left; exact Hq1|].
      split; [intros _; exact Hq1|].
      split; [apply settle_all_sc_wg; exact (wg_tr_sc _ _ _ Hnx)|exact Hs1].
    - destruct (wg_opt_grp_run (wk_ch_next k) 1 ch (p ++ [ch; 1]) Hnx) as [Hna Hnt].
      destruct (Hna a1 Hq1 Hp1) as (a2 & Ea2 & Hp2 & Hav2 & Hq2).
      destruct (Hnt t1 Hs1) as (t2 & Et2 & Hs2).
      exists a2, t2.
      split; [exact Ea2|]. split; [exact Hp2|]. split; [exact Hav2|].
      split; [exact Hq2|]. split; [discriminate|]. split; [exact Et2|exact Hs2]. }
  destruct Hnx_run as (a2 & t2 & Ea2 & Hp2 & Hav2 & Hq2 & Hq2s & Et2 & Hs2).
  assert (Hinf2 : forall s, s <> (ch + 1) mod 2 -> nat_in_list s (ainf a2) = false).
  { intros s Hne. unfold ainf. rewrite Hp2, app_nil_r.
    destruct Hq2 as [->| ->]; [reflexivity|]. cbn [concat app]. apply wg_not_in_singleton; exact Hne. }
  assert (Hm1_lt2 : (ch + 1) mod 2 < 2) by (apply Nat.mod_upper_bound; lia).
  destruct (wg_store_one_run (wk_ch_u k) 1 0 ch (p ++ [ch; 2]) Hu ltac:(lia)) as [Hua Hut].
  unfold wg_target_slot in Hua, Hut.
  assert (Ea3 : arun a2 (tr bo tc ch (p ++ [ch; 2]) (wk_ch_u k)) = Some (mk_astate (aq a2) (ap a2) (set_av (aav a2) 2) (av a2)))
    by (apply Hua, Hinf2; lia).
  set (a3 := mk_astate (aq a2) (ap a2) (set_av (aav a2) 2) (av a2)).
  destruct Hs2 as (Hw2 & Hr2 & Hm2 & Hf2 & Hfm2 & Har2 & Hae2 & Hl2).
  assert (Et3 : settle_run t2 (tr bo tc ch (p ++ [ch; 2]) (wk_ch_u k)) =
                Some (mk_thread_sync (2 :: ts_w t2) (ts_r t2) (ts_m t2) (ts_f t2) (ts_fm t2) (ts_a t2) (ts_e t2) false (ts_cp t2) (ts_wg t2) (ts_bulk t2)))
    by (apply Hut; [exact Hl2|rewrite Hw2; reflexivity|rewrite Hr2; reflexivity]).
  set (t3 := mk_thread_sync (2 :: ts_w t2) (ts_r t2) (ts_m t2) (ts_f t2) (ts_fm t2) (ts_a t2) (ts_e t2) false (ts_cp t2) (ts_wg t2) (ts_bulk t2)).
  destruct (wk_ch_v k) as [| | | | | | | |vr vs| | |] eqn:Evk; cbn [wg_v_okb] in Hv; try discriminate.
  apply andb_prop in Hv as [Hvr Hvs].
  assert (Hvr_a : arun a3 (tr bo tc ch ((p ++ [ch; 3]) ++ [0]) vr) = Some a3).
  { apply wg_reads_run. intros x Hx.
    destruct (wg_tr_rd0 vr ch _ Hvr x Hx) as [Hsc| ->]; [left; exact Hsc|].
    right. exists (ch mod 2). repeat split.
    - pose proof (Nat.mod_upper_bound ch 2 ltac:(lia)); unfold wg_nslot; lia.
    - unfold a3, ainf; cbn [aq ap]. exact (Hinf2 _ (mod2_neq_succ ch)).
    - unfold a3; cbn [aav]. rewrite nth_set_av_other by (pose proof (Nat.mod_upper_bound ch 2 ltac:(lia)); lia).
      rewrite Hav2. pose proof (Nat.mod_upper_bound ch 2 ltac:(lia)).
      destruct (ch mod 2) as [|[|k']]; [exact Hv10|exact Hv11|lia]. }
  assert (Hvr_t : exists t4, settle_run t3 (tr bo tc ch ((p ++ [ch; 3]) ++ [0]) vr) = Some t4 /\
                    ts_l t4 = false /\ ts_w t4 = 2 :: ts_w t2 /\
                    (forall y, nat_in_list y (ts_r t4) = true -> y = ch mod 2)).
  { destruct (wg_reads_settle (tr bo tc ch ((p ++ [ch; 3]) ++ [0]) vr) t3 (fun sl => sl = ch mod 2) eq_refl) as (t4 & Et4 & Hl4 & Hw4 & Hr4).
    - intros sl ->. unfold t3; cbn [ts_w]. rewrite Hw2.
      pose proof (Nat.mod_upper_bound ch 2 ltac:(lia)). apply wg_not_in_singleton; lia.
    - intros x Hx. destruct (wg_tr_rd0 vr ch _ Hvr x Hx) as [Hsc| ->]; [left; exact Hsc|right; exists (ch mod 2); split; reflexivity].
    - exists t4. repeat split; [exact Et4|exact Hl4|exact Hw4|].
      intros y Hy. destruct (Hr4 y Hy) as [H1|H2]; [|exact H2].
      unfold t3 in H1; cbn [ts_r] in H1; rewrite Hr2 in H1; discriminate. }
  destruct Hvr_t as (t4 & Et4 & Hl4 & Hw4 & Hr4).
  destruct (wg_store_one_run vs 2 0 ch ((p ++ [ch; 3]) ++ [1]) Hvs ltac:(lia)) as [Hvsa Hvst].
  unfold wg_target_slot in Hvsa, Hvst.
  assert (Hvs_a : arun a3 (tr bo tc ch ((p ++ [ch; 3]) ++ [1]) vs) = Some (mk_astate (aq a3) (ap a3) (set_av (aav a3) 3) (av a3)))
    by (apply Hvsa; unfold a3, ainf; cbn [aq ap]; apply Hinf2; lia).
  set (a4 := mk_astate (aq a3) (ap a3) (set_av (aav a3) 3) (av a3)).
  assert (Hvs_t : settle_run t4 (tr bo tc ch ((p ++ [ch; 3]) ++ [1]) vs) =
                  Some (mk_thread_sync (3 :: ts_w t4) (ts_r t4) (ts_m t4) (ts_f t4) (ts_fm t4) (ts_a t4) (ts_e t4) false (ts_cp t4) (ts_wg t4) (ts_bulk t4))).
  { apply Hvst; [exact Hl4| |].
    - rewrite Hw4, Hw2. reflexivity.
    - destruct (nat_in_list 3 (ts_r t4)) eqn:E3; [|reflexivity].
      apply Hr4 in E3. pose proof (Nat.mod_upper_bound ch 2 ltac:(lia)). lia. }
  set (a5 := abar a4).
  assert (Ebar5 : arun a4 [rbar] = Some a5)
    by (unfold a5, AsyncRingOneRole.rbar; cbn [AsyncRingOneRole.arun astep]; rewrite ?Nat.eqb_refl; reflexivity).
  set (t5 := mk_thread_sync [] [] [] false false [] [] false (ts_cp t4) (ts_wg t4) (ts_bulk t4)).
  assert (Hfma_a : arun a5 (tr bo tc ch (p ++ [ch; 4]) (wk_ch_fma k)) = Some a5).
  { apply wg_reads_run. intros x Hx.
    destruct (wg_tr_rd12 _ ch _ Hfma x Hx) as [Hsc|[->| ->]]; [left; exact Hsc| |].
    - right. exists 2. repeat split; [unfold wg_nslot; lia|unfold a5, a4, a3, abar, ainf; cbn [aq ap]; apply Hinf2; lia|].
      unfold a5, a4, a3, abar; cbn [aav]. rewrite nth_set_av_other by lia. apply nth_set_av_same. rewrite Hav2, Hl1; unfold wg_nslot; lia.
    - right. exists 3. repeat split; [unfold wg_nslot; lia|unfold a5, a4, a3, abar, ainf; cbn [aq ap]; apply Hinf2; lia|].
      unfold a5, a4, a3, abar; cbn [aav]. apply nth_set_av_same. rewrite length_set_av, Hav2, Hl1; unfold wg_nslot; lia. }
  assert (Hfma_t : exists t6, settle_run t5 (tr bo tc ch (p ++ [ch; 4]) (wk_ch_fma k)) = Some t6 /\ ts_l t6 = false).
  { destruct (wg_reads_settle (tr bo tc ch (p ++ [ch; 4]) (wk_ch_fma k)) t5 (fun sl => sl = 2 \/ sl = 3) eq_refl) as (t6 & Et6 & Hl6 & _ & _).
    - intros sl _. reflexivity.
    - intros x Hx. destruct (wg_tr_rd12 _ ch _ Hfma x Hx) as [Hsc|[->| ->]];
        [left; exact Hsc|right; exists 2; split; [left; reflexivity|reflexivity]|right; exists 3; split; [right; reflexivity|reflexivity]].
    - exists t6; split; assumption. }
  destruct Hfma_t as (t6 & Et6 & Hl6).
  exists a5, t6.
  split; [|split; [|split]].
  - unfold wg_ch_trace.
    rewrite arun_app_wg, Ewl, arun_app_wg, Ew1, arun_app_wg, Ea2, arun_app_wg, Ea3. fold a3.
    rewrite arun_app_wg. rewrite Evk. cbn [stmt_trace].
    rewrite arun_app_wg, Hvr_a, Hvs_a. fold a4.
    rewrite arun_app_wg, Ebar5, Hfma_a. reflexivity.
  - unfold wg_ch_trace.
    rewrite settle_run_app, Etwl, settle_run_app, Etw1, settle_run_app, Et2, settle_run_app, Et3. fold t3.
    rewrite settle_run_app. rewrite Evk. cbn [stmt_trace].
    rewrite settle_run_app, Et4, Hvs_t.
    rewrite settle_run_app. unfold AsyncRingOneRole.rbar; cbn [settle_run settle_step]. fold t5.
    exact Et6.
  - unfold wg_ch_inv; repeat split.
    + unfold a5, a4, a3, abar; cbn [ap]; exact Hp2.
    + unfold a5, a4, a3, abar; cbn [aav]. rewrite !length_set_av, Hav2; exact Hl1.
    + unfold a5, a4, a3, abar; cbn [aav].
      assert (Hlt2 : (S ch + 1) mod 2 < 2) by (apply Nat.mod_upper_bound; lia).
      rewrite !nth_set_av_other by lia. rewrite Hav2.
      destruct ((S ch + 1) mod 2) as [|[|k']]; [exact Hv10|exact Hv11|lia].
    + unfold a5, a4, a3, abar; cbn [aq aav].
      replace (S ch) with (ch + 1) by lia.
      destruct Hq2 as [Hq2|Hq2]; [left|right; exact Hq2].
      split; [exact Hq2|].
      rewrite !nth_set_av_other by lia. rewrite Hav2.
      destruct ((ch + 1) mod 2) as [|[|k']]; [exact Hv10|exact Hv11|lia].
    + exact Hl6.
  - intros Hs. unfold a5, a4, a3, abar; cbn [aq aav].
    split; [exact (Hq2s Hs)|].
    split; rewrite !nth_set_av_other by lia; rewrite Hav2; [exact Hv10|exact Hv11].
Qed.

Lemma wg_chs_run : forall p k n a t,
  wg_okb k = true -> wg_ch_inv 0 a t ->
  exists a' t',
    arun a (concat (map (wg_ch_trace p k) (seq 0 n))) = Some a' /\
    settle_run t (concat (map (wg_ch_trace p k) (seq 0 n))) = Some t' /\
    wg_ch_inv n a' t'.
Proof.
  intros p k n. induction n as [|n IH]; intros a t Hok Hinv.
  - exists a, t. split; [reflexivity|split; [reflexivity|exact Hinv]].
  - destruct (IH a t Hok Hinv) as (a1 & t1 & Ea1 & Et1 & Hinv1).
    destruct (wg_ch_step p k n a1 t1 Hok Hinv1) as (a2 & t2 & Ea2 & Et2 & Hinv2 & _).
    exists a2, t2. rewrite seq_S, Nat.add_0_l, map_app, concat_app. cbn [map concat]. rewrite app_nil_r.
    rewrite arun_app_wg, Ea1, Ea2, settle_run_app, Et1, Et2.
    split; [reflexivity|split; [reflexivity|exact Hinv2]].
Qed.

Lemma wg_round_run : forall st_s rd_s p_st p_rd a t,
  wg_ep_st_okb st_s = true -> wg_rd12_okb rd_s = true ->
  ap a = [] -> length (aav a) = wg_nslot ->
  nth 0 (aav a) false = true -> nth 1 (aav a) false = true ->
  (aq a = [] \/ aq a = [[0]]) ->
  settled_at t ->
  exists a' t',
    arun a (tr bo tc 0 p_st st_s ++ [rbar] ++ tr bo tc 0 p_rd rd_s ++ [rbar]) = Some a' /\
    ap a' = [] /\ length (aav a') = wg_nslot /\
    nth 0 (aav a') false = true /\ nth 1 (aav a') false = true /\
    (aq a' = [] \/ aq a' = [[0]]) /\
    settle_run t (tr bo tc 0 p_st st_s ++ [rbar] ++ tr bo tc 0 p_rd rd_s ++ [rbar]) = Some t' /\
    settled_at t'.
Proof.
  intros st_s rd_s p_st p_rd a t Hst Hrd Hap Hlen Hv0 Hv1 Haq Hset.
  destruct st_s as [| | | | | | | |s1 s2| | |]; cbn [wg_ep_st_okb] in Hst; try discriminate.
  apply andb_prop in Hst as [Hs1 Hs2].
  assert (Hinf : forall s, s <> 0 -> nat_in_list s (ainf a) = false).
  { intros s Hne. unfold ainf. rewrite Hap, app_nil_r.
    destruct Haq as [->| ->]; [reflexivity|]. cbn [concat app]. apply wg_not_in_singleton; exact Hne. }
  destruct (wg_store_one_run s1 1 0 0 (p_st ++ [0]) Hs1 ltac:(lia)) as [H1a H1t].
  destruct (wg_store_one_run s2 2 0 0 (p_st ++ [1]) Hs2 ltac:(lia)) as [H2a H2t].
  unfold wg_target_slot in H1a, H1t, H2a, H2t.
  set (a1 := mk_astate (aq a) (ap a) (set_av (aav a) 2) (av a)).
  set (a2 := mk_astate (aq a) (ap a) (set_av (set_av (aav a) 2) 3) (av a)).
  assert (Ea1 : arun a (tr bo tc 0 (p_st ++ [0]) s1) = Some a1) by (apply H1a, Hinf; lia).
  assert (Ea2 : arun a1 (tr bo tc 0 (p_st ++ [1]) s2) = Some a2)
    by (apply H2a; unfold a1, ainf; cbn [aq ap]; apply Hinf; lia).
  set (a3 := abar a2).
  assert (Eb1 : arun a2 [rbar] = Some a3)
    by (unfold a3, AsyncRingOneRole.rbar; cbn [AsyncRingOneRole.arun astep]; rewrite ?Nat.eqb_refl; reflexivity).
  assert (Erd_a : arun a3 (tr bo tc 0 p_rd rd_s) = Some a3).
  { apply wg_reads_run. intros x Hx.
    destruct (wg_tr_rd12 rd_s 0 _ Hrd x Hx) as [Hsc|[->| ->]]; [left; exact Hsc| |].
    - right. exists 2. repeat split; [unfold wg_nslot; lia|unfold a3, a2, abar, ainf; cbn [aq ap]; apply Hinf; lia|].
      unfold a3, a2, abar; cbn [aav]. rewrite nth_set_av_other by lia. apply nth_set_av_same; unfold wg_nslot in *; lia.
    - right. exists 3. repeat split; [unfold wg_nslot; lia|unfold a3, a2, abar, ainf; cbn [aq ap]; apply Hinf; lia|].
      unfold a3, a2, abar; cbn [aav]. apply nth_set_av_same; rewrite length_set_av; unfold wg_nslot in *; lia. }
  set (a4 := abar a3).
  assert (Eb2 : arun a3 [rbar] = Some a4)
    by (unfold a4, AsyncRingOneRole.rbar; cbn [AsyncRingOneRole.arun astep]; rewrite ?Nat.eqb_refl; reflexivity).
  destruct Hset as (Hw & Hr & Hm & Hf & Hfm & Har & Hae & Hl).
  set (t1 := mk_thread_sync (2 :: ts_w t) (ts_r t) (ts_m t) (ts_f t) (ts_fm t) (ts_a t) (ts_e t) false (ts_cp t) (ts_wg t) (ts_bulk t)).
  assert (Et1 : settle_run t (tr bo tc 0 (p_st ++ [0]) s1) = Some t1)
    by (apply H1t; [exact Hl|rewrite Hw; reflexivity|rewrite Hr; reflexivity]).
  assert (Et2 : settle_run t1 (tr bo tc 0 (p_st ++ [1]) s2) =
                Some (mk_thread_sync (3 :: 2 :: ts_w t) (ts_r t) (ts_m t) (ts_f t) (ts_fm t) (ts_a t) (ts_e t) false (ts_cp t) (ts_wg t) (ts_bulk t)))
    by (exact (H2t t1 eq_refl ltac:(unfold t1; cbn [ts_w]; rewrite Hw; reflexivity) ltac:(unfold t1; cbn [ts_r]; rewrite Hr; reflexivity))).
  set (t3 := mk_thread_sync [] [] [] false false [] [] false (ts_cp t) (ts_wg t) (ts_bulk t)).
  assert (Erd_t : exists t4, settle_run t3 (tr bo tc 0 p_rd rd_s) = Some t4).
  { destruct (wg_reads_settle (tr bo tc 0 p_rd rd_s) t3 (fun sl => sl = 2 \/ sl = 3) eq_refl) as (t4 & Et4 & _ & _ & _).
    - intros sl _. reflexivity.
    - intros x Hx. destruct (wg_tr_rd12 rd_s 0 _ Hrd x Hx) as [Hsc|[->| ->]];
        [left; exact Hsc|right; exists 2; split; [left; reflexivity|reflexivity]|right; exists 3; split; [right; reflexivity|reflexivity]].
    - exists t4; exact Et4. }
  destruct Erd_t as (t4 & Et4).
  destruct t4 as [tw4 trd4 tmb4 tf4 tfm4 tar4 tae4 tl4 tcp4 twg4 tbk4].
  exists a4, (mk_thread_sync [] [] [] false false [] [] false tcp4 twg4 tbk4).
  repeat split.
  - cbn [stmt_trace]. rewrite arun_app_wg, arun_app_wg, Ea1, Ea2, arun_app_wg, Eb1, arun_app_wg, Erd_a, Eb2. reflexivity.
  - unfold a4, a3, a2, abar; cbn [ap]; exact Hap.
  - unfold a4, a3, a2, abar; cbn [aav]; rewrite !length_set_av; exact Hlen.
  - unfold a4, a3, a2, abar; cbn [aav]; rewrite !nth_set_av_other by lia; exact Hv0.
  - unfold a4, a3, a2, abar; cbn [aav]; rewrite !nth_set_av_other by lia; exact Hv1.
  - unfold a4, a3, a2, abar; cbn [aq]; exact Haq.
  - cbn [stmt_trace]. rewrite settle_run_app, settle_run_app, Et1, Et2, settle_run_app.
    unfold AsyncRingOneRole.rbar; cbn [settle_run settle_step]. fold t3.
    rewrite settle_run_app, Et4. cbn [settle_run settle_step]. reflexivity.
Qed.

Lemma wg_item_step : forall p k it a t,
  wg_okb k = true -> wg_item_inv a t ->
  exists a' t',
    arun a (wg_item_trace p k it) = Some a' /\
    settle_run t (wg_item_trace p k it) = Some t' /\
    wg_item_inv a' t'.
Proof.
  intros p k it a t Hok Hinv.
  pose proof Hok as Hok0.
  unfold wg_okb in Hok. rewrite !Bool.andb_true_iff in Hok.
  destruct Hok as (((((((((((((_ & _) & Hip) & _) & _) & _) & _) & _) & Hnx) & Hep) & Hr0s) & Hr0r) & Hr1s) & Hr1r).
  assert (Eip : arun a (tr bo tc 0 (p ++ [it; 0]) (wk_item_pre k)) = Some a)
    by (apply arun_all_sc_wg; exact (wg_tr_sc _ _ _ Hip)).
  assert (Etip : settle_run t (tr bo tc 0 (p ++ [it; 0]) (wk_item_pre k)) = Some t)
    by (apply settle_all_sc_wg; exact (wg_tr_sc _ _ _ Hip)).
  assert (Hchs : exists a2 t2,
    arun a (if wk_single k then wg_ch_trace (p ++ [it; 1]) k 0 ++ [rbar]
            else concat (map (wg_ch_trace (p ++ [it; 1]) k) (seq 0 (tc (p ++ [it; 1])))) ++ [ActCpAsyncWait 0 0; rbar]) = Some a2 /\
    aq a2 = [] /\ ap a2 = [] /\ length (aav a2) = wg_nslot /\
    nth 0 (aav a2) false = true /\ nth 1 (aav a2) false = true /\
    settle_run t (if wk_single k then wg_ch_trace (p ++ [it; 1]) k 0 ++ [rbar]
                  else concat (map (wg_ch_trace (p ++ [it; 1]) k) (seq 0 (tc (p ++ [it; 1])))) ++ [ActCpAsyncWait 0 0; rbar]) = Some t2 /\
    settled_at t2).
  { destruct (wk_single k) eqn:Esing.
    - destruct (wg_ch_step (p ++ [it; 1]) k 0 a t Hok0 Hinv) as (a1 & t1 & Ea1 & Et1 & (Hp1 & Hl1 & _ & _ & _) & Hs1).
      destruct (Hs1 Esing) as (Hq1 & Hv10 & Hv11).
      destruct t1 as [tw1 trd1 tmb1 tf1 tfm1 tar1 tae1 tl1 tcp1 twg1 tbk1].
      exists (abar a1), (mk_thread_sync [] [] [] false false [] [] false tcp1 twg1 tbk1).
      split; [rewrite arun_app_wg, Ea1; unfold abar, AsyncRingOneRole.rbar; cbn [AsyncRingOneRole.arun astep]; rewrite ?Nat.eqb_refl; reflexivity|].
      split; [exact Hq1|]. split; [exact Hp1|]. split; [exact Hl1|]. split; [exact Hv10|]. split; [exact Hv11|].
      split; [rewrite settle_run_app, Et1; unfold AsyncRingOneRole.rbar; cbn [settle_run settle_step]; reflexivity|].
      repeat split.
    - destruct (wg_chs_run (p ++ [it; 1]) k (tc (p ++ [it; 1])) a t Hok0 Hinv) as (a1 & t1 & Ea1 & Et1 & Hinv1).
      destruct (wg_wait0_bar _ a1 t1 Hinv1) as (a2 & t2 & Ew2 & Hq2 & Hp2 & Hl2 & Hv20 & Hv21 & Etw2 & Hs2).
      exists a2, t2.
      split; [rewrite arun_app_wg, Ea1, Ew2; reflexivity|].
      split; [exact Hq2|]. split; [exact Hp2|]. split; [exact Hl2|]. split; [exact Hv20|]. split; [exact Hv21|].
      split; [rewrite settle_run_app, Et1, Etw2; reflexivity|exact Hs2]. }
  destruct Hchs as (a2 & t2 & Echs_a & Hq2 & Hp2 & Hl2 & Hv20 & Hv21 & Echs_t & Hs2).
  destruct (wg_opt_grp_run (wk_next k) 0 0 (p ++ [it; 2]) Hnx) as [Hna Hnt].
  destruct (Hna a2 Hq2 Hp2) as (a3 & Ea3 & Hp3 & Hav3 & Hq3).
  destruct (Hnt t2 Hs2) as (t3 & Et3 & Hs3).
  assert (Eep : arun a3 (tr bo tc 0 (p ++ [it; 3]) (wk_ep_pre k)) = Some a3)
    by (apply arun_all_sc_wg; exact (wg_tr_sc _ _ _ Hep)).
  assert (Etep : settle_run t3 (tr bo tc 0 (p ++ [it; 3]) (wk_ep_pre k)) = Some t3)
    by (apply settle_all_sc_wg; exact (wg_tr_sc _ _ _ Hep)).
  rewrite <- Hav3 in Hl2, Hv20, Hv21.
  destruct (wg_round_run (wk_r0_st k) (wk_r0_rd k) (p ++ [it; 4]) (p ++ [it; 5]) a3 t3 Hr0s Hr0r Hp3 Hl2 Hv20 Hv21 Hq3 Hs3)
    as (a4 & t4 & Er0a & Hp4 & Hl4 & Hv40 & Hv41 & Hq4 & Er0t & Hs4).
  destruct (wg_round_run (wk_r1_st k) (wk_r1_rd k) (p ++ [it; 6]) (p ++ [it; 7]) a4 t4 Hr1s Hr1r Hp4 Hl4 Hv40 Hv41 Hq4 Hs4)
    as (a5 & t5 & Er1a & Hp5 & Hl5 & Hv50 & Hv51 & Hq5 & Er1t & Hs5).
  exists a5, t5.
  set (chs := if wk_single k then wg_ch_trace (p ++ [it; 1]) k 0 ++ [rbar]
              else concat (map (wg_ch_trace (p ++ [it; 1]) k) (seq 0 (tc (p ++ [it; 1])))) ++ [ActCpAsyncWait 0 0; rbar]) in *.
  repeat split.
  - unfold wg_item_trace. fold chs.
    replace (tr bo tc 0 (p ++ [it; 0]) (wk_item_pre k) ++
      chs ++
      tr bo tc 0 (p ++ [it; 2]) (wk_next k) ++
      tr bo tc 0 (p ++ [it; 3]) (wk_ep_pre k) ++
      tr bo tc 0 (p ++ [it; 4]) (wk_r0_st k) ++
      [rbar] ++
      tr bo tc 0 (p ++ [it; 5]) (wk_r0_rd k) ++
      [rbar] ++
      tr bo tc 0 (p ++ [it; 6]) (wk_r1_st k) ++
      [rbar] ++ tr bo tc 0 (p ++ [it; 7]) (wk_r1_rd k) ++ [rbar])
    with (((((tr bo tc 0 (p ++ [it; 0]) (wk_item_pre k) ++ chs) ++
      tr bo tc 0 (p ++ [it; 2]) (wk_next k)) ++
      tr bo tc 0 (p ++ [it; 3]) (wk_ep_pre k)) ++
      (tr bo tc 0 (p ++ [it; 4]) (wk_r0_st k) ++ [rbar] ++ tr bo tc 0 (p ++ [it; 5]) (wk_r0_rd k) ++ [rbar])) ++
      (tr bo tc 0 (p ++ [it; 6]) (wk_r1_st k) ++ [rbar] ++ tr bo tc 0 (p ++ [it; 7]) (wk_r1_rd k) ++ [rbar])) by (rewrite !app_assoc; reflexivity).
    rewrite arun_app_wg, arun_app_wg, arun_app_wg, arun_app_wg, arun_app_wg, Eip, Echs_a, Ea3, Eep, Er0a, Er1a. reflexivity.
  - unfold wg_item_trace. fold chs.
    replace (tr bo tc 0 (p ++ [it; 0]) (wk_item_pre k) ++
      chs ++
      tr bo tc 0 (p ++ [it; 2]) (wk_next k) ++
      tr bo tc 0 (p ++ [it; 3]) (wk_ep_pre k) ++
      tr bo tc 0 (p ++ [it; 4]) (wk_r0_st k) ++
      [rbar] ++
      tr bo tc 0 (p ++ [it; 5]) (wk_r0_rd k) ++
      [rbar] ++
      tr bo tc 0 (p ++ [it; 6]) (wk_r1_st k) ++
      [rbar] ++ tr bo tc 0 (p ++ [it; 7]) (wk_r1_rd k) ++ [rbar])
    with (((((tr bo tc 0 (p ++ [it; 0]) (wk_item_pre k) ++ chs) ++
      tr bo tc 0 (p ++ [it; 2]) (wk_next k)) ++
      tr bo tc 0 (p ++ [it; 3]) (wk_ep_pre k)) ++
      (tr bo tc 0 (p ++ [it; 4]) (wk_r0_st k) ++ [rbar] ++ tr bo tc 0 (p ++ [it; 5]) (wk_r0_rd k) ++ [rbar])) ++
      (tr bo tc 0 (p ++ [it; 6]) (wk_r1_st k) ++ [rbar] ++ tr bo tc 0 (p ++ [it; 7]) (wk_r1_rd k) ++ [rbar])) by (rewrite !app_assoc; reflexivity).
    rewrite settle_run_app, settle_run_app, settle_run_app, settle_run_app, settle_run_app, Etip, Echs_t, Et3, Etep, Er0t, Er1t. reflexivity.
  - exact Hp5.
  - exact Hl5.
  - exact Hv51.
  - destruct Hq5 as [Hq5|Hq5]; [left; split; assumption|right; exact Hq5].
  - exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hs5))))))).
Qed.

Lemma wg_items_run : forall p k n a t,
  wg_okb k = true -> wg_item_inv a t ->
  exists a' t',
    arun a (concat (map (wg_item_trace p k) (seq 0 n))) = Some a' /\
    settle_run t (concat (map (wg_item_trace p k) (seq 0 n))) = Some t' /\
    wg_item_inv a' t'.
Proof.
  intros p k n. induction n as [|n IH]; intros a t Hok Hinv.
  - exists a, t. split; [reflexivity|split; [reflexivity|exact Hinv]].
  - destruct (IH a t Hok Hinv) as (a1 & t1 & Ea1 & Et1 & Hinv1).
    destruct (wg_item_step p k n a1 t1 Hok Hinv1) as (a2 & t2 & Ea2 & Et2 & Hinv2).
    exists a2, t2. rewrite seq_S, Nat.add_0_l, map_app, concat_app. cbn [map concat]. rewrite app_nil_r.
    rewrite arun_app_wg, Ea1, Ea2, settle_run_app, Et1, Et2.
    split; [reflexivity|split; [reflexivity|exact Hinv2]].
Qed.

Lemma wg_first_run : forall s path,
  wg_first_okb s = true ->
  forall a t,
    aq a = [] -> ap a = [] -> length (aav a) = wg_nslot -> nth 1 (aav a) false = true ->
    ts_l t = false -> ts_w t = [1] -> ts_r t = [] ->
    exists a' t',
      arun a (tr bo tc 0 path s) = Some a' /\
      settle_run t (tr bo tc 0 path s) = Some t' /\
      wg_item_inv a' t'.
Proof.
  intro s. induction s as [pr|op|dst pt r w|v pt r w|bn|iv lo up st ia b IHb|rp act el tb eo IHt IHe|c tb eo IHt IHe|s1 s2 IHs1 IHs2| |c b IHb|c rs tb eb IHt IHe] using sb_stmt_ind;
    intros path Hok a t Haq Hap Hlen Hv1 Hl Hw Hr; cbn [wg_first_okb] in Hok; try discriminate.
  - destruct eo as [eb|]; [|discriminate].
    apply andb_prop in Hok as [Htb Heb].
    destruct (wg_cp_grp_run tb 0 0 (path ++ [0]) Htb) as [Hta Htt].
    destruct (wg_store_one_run eb 0 0 0 (path ++ [1]) Heb ltac:(lia)) as [Hea Het].
    unfold wg_target_slot in Hea, Het. change ((0 + 0) mod 2) with 0 in Hta, Htt, Hea, Het.
    cbn [stmt_trace]. destruct (bo path).
    + assert (Hnf : nat_in_list 0 (ainf a) = false) by (unfold ainf; rewrite Haq, Hap; reflexivity).
      rewrite (Hta a Hap Hnf), (Htt t Hl ltac:(rewrite Hw; reflexivity) ltac:(rewrite Hr; reflexivity)).
      eexists _, _. split; [reflexivity|split; [reflexivity|]].
      repeat split; [cbn [aav]; exact Hlen|cbn [aav]; exact Hv1|right; cbn [aq]; rewrite Haq; reflexivity].
    + assert (Hnf : nat_in_list 0 (ainf a) = false) by (unfold ainf; rewrite Haq, Hap; reflexivity).
      rewrite (Hea a Hnf), (Het t Hl ltac:(rewrite Hw; reflexivity) ltac:(rewrite Hr; reflexivity)).
      eexists _, _. split; [reflexivity|split; [reflexivity|]].
      repeat split.
      * cbn [ap]; exact Hap.
      * cbn [aav]; rewrite length_set_av; exact Hlen.
      * cbn [aav]; change ((0 + 1) mod 2) with 1; rewrite nth_set_av_other by lia; exact Hv1.
      * left; cbn [aq aav]; change (0 mod 2) with 0; split; [exact Haq|apply nth_set_av_same; rewrite Hlen; unfold wg_nslot; lia].
  - apply andb_prop in Hok as [H1 H2].
    cbn [stmt_trace]. rewrite arun_app_wg, (arun_all_sc_wg _ a (wg_tr_sc _ _ _ H1)).
    rewrite settle_run_app, (settle_all_sc_wg _ t (wg_tr_sc _ _ _ H1)).
    exact (IHs2 (path ++ [1]) H2 a t Haq Hap Hlen Hv1 Hl Hw Hr).
Qed.

Theorem wg_one_role : forall k, wg_okb k = true ->
  bridge_safe (ring_st0g wg_nslot wg_nt) (solo (wg_trace k)) /\ thread_settled (wg_trace k).
Proof.
  intros k Hok. pose proof Hok as Hok0.
  unfold wg_okb in Hok. rewrite !Bool.andb_true_iff in Hok.
  destruct Hok as (((((((((((((Hini & Hfir) & _) & _) & _) & _) & _) & _) & _) & _) & _) & _) & _) & _).
  destruct (wg_store_one_run (wk_init k) 0 1 0 [0] Hini ltac:(lia)) as [Hia Hit].
  unfold wg_target_slot in Hia, Hit. change ((0 + 1) mod 2) with 1 in Hia, Hit.
  set (a1 := mk_astate [] [] (set_av (repeat false wg_nslot) 1) None).
  assert (Ea1 : arun (a0 wg_nslot) (tr bo tc 0 [0] (wk_init k)) = Some a1) by (apply Hia; reflexivity).
  set (t1 := mk_thread_sync [1] [] [] false false [] [] false ([], []) ([], []) ([], [])).
  assert (Et1 : settle_run thread_sync0 (tr bo tc 0 [0] (wk_init k)) = Some t1) by (apply Hit; reflexivity).
  destruct (wg_first_run (wk_first k) [1] Hfir a1 t1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
    as (a2 & t2 & Ea2 & Et2 & Hinv2).
  destruct (wg_items_run [2] k (tc [2]) a2 t2 Hok0 Hinv2) as (a3 & t3 & Ea3 & Et3 & _).
  split.
  - replace (ring_st0g wg_nslot wg_nt) with (ring_st0g wg_nslot (wg_nt + 0)) by (rewrite Nat.add_0_r; reflexivity).
    apply (arun_bridge_safe wg_nslot wg_nslot (wg_nt + 0) Hwg_nt0 (le_n wg_nslot)).
    unfold wg_trace. rewrite arun_app_wg, Ea1, arun_app_wg, Ea2, Ea3. discriminate.
  - unfold thread_settled, wg_trace. rewrite settle_run_app, Et1, settle_run_app, Et2, Et3. discriminate.
Qed.
End Trace.

(** *** Validator view and gate *)
Definition wg_prog (k : wg_kernel) : async_mlir_stmt :=
  let ch_body :=
    AsyncSeq (wk_ch_wload k)
      (AsyncSeq (swait 0)
        (AsyncSeq sbar
          (AsyncSeq (wk_ch_next k)
            (AsyncSeq (wk_ch_u k)
              (AsyncSeq (wk_ch_v k)
                (AsyncSeq sbar (wk_ch_fma k))))))) in
  let ch_sec :=
    if wk_single k then AsyncSeq ch_body sbar
    else AsyncSeq (AsyncFor (wk_ch_iv k) "%c0"%string (wk_ch_up k) "%c1"%string (wk_ch_args k) ch_body)
           (AsyncSeq (swait 0) sbar) in
  AsyncSeq (wk_init k)
    (AsyncSeq (wk_first k)
      (AsyncFor (wk_item_iv k) "%c0"%string (wk_item_up k) "%c1"%string []
        (AsyncSeq (wk_item_pre k)
          (AsyncSeq ch_sec
            (AsyncSeq (wk_next k)
              (AsyncSeq (wk_ep_pre k)
                (AsyncSeq (wk_r0_st k)
                  (AsyncSeq sbar
                    (AsyncSeq (wk_r0_rd k)
                      (AsyncSeq sbar
                        (AsyncSeq (wk_r1_st k)
                          (AsyncSeq sbar
                            (AsyncSeq (wk_r1_rd k) sbar))))))))))))).

Definition wg_gate (uc : list string) (sig : list (string * string))
    (plan : smem_plan) (k : wg_kernel) : bool :=
  wg_okb k && layout_okb 1 (fun _ => wg_nt) && vk_ext_okb wg_rs (fun _ => wg_nt) uc sig plan (wg_prog k).

Theorem wg_gate_one_role : forall uc sig plan k, wg_gate uc sig plan k = true ->
  forall bo tc,
    bridge_safe (ring_st0g wg_nslot wg_nt) (solo (wg_trace bo tc k)) /\
    thread_settled (wg_trace bo tc k).
Proof.
  intros uc sig plan k H bo tc.
  unfold wg_gate in H. apply andb_prop in H as [H _]. apply andb_prop in H as [Hok _].
  exact (wg_one_role bo tc k Hok).
Qed.
End WinogradProof.

(** *** Printer for [wg_kernel] *)
Section WgPrint.
Local Open Scope string_scope.
Variable h : async_print_hook.

Definition wg_ch_body_stmt (k : wg_kernel) : async_mlir_stmt :=
  AsyncSeq (wk_ch_wload k)
    (AsyncSeq (swait 0)
      (AsyncSeq sbar
        (AsyncSeq (wk_ch_next k)
          (AsyncSeq (wk_ch_u k)
            (AsyncSeq (wk_ch_v k)
              (AsyncSeq sbar (wk_ch_fma k))))))).

Definition wg_static_refs (k : wg_kernel) : async_mlir_stmt :=
  AsyncSeq (wk_init k)
    (AsyncSeq (wk_first k)
      (AsyncSeq (wk_next k)
        (AsyncSeq (wk_r0_st k) (wk_r0_rd k)))).

Definition print_wg (ind : string) (k : wg_kernel) : string :=
  let ind1 := ind ++ "  " in
  let ind2 := ind1 ++ "  " in
  let ch_body := wg_ch_body_stmt k in
  print_async_mlir_stmt_with h None ind (wk_init k) ++
  print_async_mlir_stmt_with h None ind (wk_first k) ++
  ind ++ "scf.for " ++ wk_item_iv k ++ " = " ++ wk_item_lo k ++ " to " ++ wk_item_up k ++
    " step " ++ wk_item_st k ++ " {" ++ nvvm_newline ++
  print_async_mlir_stmt_with h None ind1 (wk_item_pre k) ++
  (if wk_single k then
     print_async_mlir_stmt_with h None ind1 ch_body ++
     print_async_mlir_stmt_with h None ind1 sbar
   else
     loop_head (aph_ty h) ind1 (wk_ch_iv k) "%c0" (wk_ch_up k) "%c1" (wk_ch_args k) ++
     aph_loop_pre h ind2 (wk_ch_iv k) ch_body ++
     print_async_mlir_stmt_with h (Some (wk_ch_iv k)) ind2 ch_body ++
     ind2 ++ "scf.yield " ++ nvvm_join ", " (acc_yields (wk_ch_args k)) ++ " : " ++
       nvvm_join ", " (map (la_type (aph_ty h)) (wk_ch_args k)) ++ nvvm_newline ++
     ind1 ++ "}" ++ nvvm_newline ++
     print_async_mlir_stmt_with h None ind1 (AsyncSeq (swait 0) sbar)) ++
  print_async_mlir_stmt_with h None ind1 (wk_next k) ++
  print_async_mlir_stmt_with h None ind1 (wk_ep_pre k) ++
  print_async_mlir_stmt_with h None ind1 (wk_r0_st k) ++
  print_async_mlir_stmt_with h None ind1 sbar ++
  print_async_mlir_stmt_with h None ind1 (wk_r0_rd k) ++
  print_async_mlir_stmt_with h None ind1 sbar ++
  print_async_mlir_stmt_with h None ind1 (wk_r1_st k) ++
  print_async_mlir_stmt_with h None ind1 sbar ++
  print_async_mlir_stmt_with h None ind1 (wk_r1_rd k) ++
  print_async_mlir_stmt_with h None ind1 sbar ++
  ind ++ "}" ++ nvvm_newline.
End WgPrint.

(** ============================================================================ *)
(** ** Part 2: Fused FP32 Winograd F(2x2, 3x3) Composite Generator ([wgc_kernel])*)
(** ============================================================================ *)

Record wgc : Type := mk_wgc {
  wg_x : nat; wg_w : nat; wg_o : nat; wg_rows : nat;
  wg_xty : normalized_type; wg_wty : normalized_type; wg_oty : normalized_type;
  wg_xtext : string; wg_wtext : string; wg_otext : string;
  wg_px : nat; wg_pw : nat; wg_po : nat;
  wg_first : nat;
  wg_ic : nat; wg_oc : nat; wg_h : nat; wg_w_dim : nat;
  wg_ph : nat; wg_pw_pad : nat;
  wg_tr : nat; wg_grid : nat }.

Definition wgc_kc : nat := 8.
Definition wgc_tc (c : wgc) : nat := 32 / wg_tr c.
Definition wgc_oh (c : wgc) : nat := wg_h c + 2 * wg_ph c - 2.
Definition wgc_ow (c : wgc) : nat := wg_w_dim c + 2 * wg_pw_pad c - 2.
Definition wgc_th (c : wgc) : nat := (wgc_oh c + 1) / 2.
Definition wgc_tw (c : wgc) : nat := (wgc_ow c + 1) / 2.
Definition wgc_rt (c : wgc) : nat := (wgc_th c + wg_tr c - 1) / wg_tr c.
Definition wgc_ct (c : wgc) : nat := (wgc_tw c + wgc_tc c - 1) / wgc_tc c.
Definition wgc_tpb (c : wgc) : nat := wgc_rt c * wgc_ct c.
Definition wgc_plane (c : wgc) : nat := wg_h c * wg_w_dim c.
Definition wgc_nch (c : wgc) : nat := wg_ic c / wgc_kc.
Definition wgc_lead (c : wgc) : nat := (4 - wg_pw_pad c mod 4) mod 4.
Definition wgc_pr (c : wgc) : nat := 2 * wg_tr c + 2.
Definition wgc_pcq (c : wgc) : nat := (2 * wgc_tc c + 2 + wgc_lead c + 3) / 4 * 4.
Definition wgc_qr (c : wgc) : nat := wgc_pcq c / 4.
Definition wgc_xs (c : wgc) : nat := wgc_kc * wgc_pr c * wgc_pcq c.
Definition wgc_xq (c : wgc) : nat := wgc_xs c / 4.
Definition wgc_copies (c : wgc) : nat := (wgc_xq c + 255) / 256.
Definition wgc_sb0 (c : wgc) : nat :=
  if Nat.ltb (wgc_xq c) (wgc_copies c * 256) then (wgc_xq c + 1) * 16 else wgc_xs c * 4.
Definition wgc_sb1 : nat := 16 * 1024.
Definition wgc_sb2 : nat := 16 * 1024.

(** *** Generator helpers (i32 + f32 + global ptr) *)
Definition k32 (v : nat) : M nat := kconst i32t (Z.of_N (nvvm_bin v v)).
Definition k64 (v : nat) : M nat := kconst i64t (Z.of_N (nvvm_bin v v)).
Definition kf32_half : M nat := op1 "arith.constant" f32t [] [("value"%string, FloatingAttribute (FloatingLiteral 1056964608%Z f32t))].
Definition i32b (name : string) (a b : nat) : M nat := bin name i32t a b.
Definition i32imm (name : string) (a v : nat) : M nat := c <- k32 v ;; i32b name a c.
Definition i32addimm (a v : nat) : M nat := if Nat.eqb v 0 then ret a else i32imm "arith.addi" a v.
Definition cmp32 (p : integer_predicate) (a b : nat) : M nat := cmp p i32t a b.
Definition cmp32imm (p : integer_predicate) (a v : nat) : M nat := c <- k32 v ;; cmp32 p a c.
Definition ext_i64 (a : nat) : M nat := op1 "arith.extui" i64t [(a, i32t)] [].
Definition i32_to_idx (a : nat) : M nat := op1 "arith.index_cast" idx [(a, i32t)] [].
Definition f2i (a : nat) : M nat := op1 "arith.bitcast" i32t [(a, f32t)] [].
Definition i2f (a : nat) : M nat := op1 "arith.bitcast" f32t [(a, i32t)] [].
Definition fbin (name : string) (a b : nat) : M nat := bin name f32t a b.
Definition ffma (a b c : nat) : M nat := op1 "math.fma" f32t [(a, f32t); (b, f32t); (c, f32t)] [].

Definition wgc_gptr (mref : nat) (mty : normalized_type) (mtext : string) (elem_i32 : nat) : M nat :=
  e64 <- ext_i64 elem_i32 ;;
  p <- fresh ;;
  emit (AsyncNvvm (NvvmGlobalPtr p mref mty mtext e64)) ;;;
  ret p.

Definition wgc_mk_accs (inits : list nat) : M (list (nat * nat)) :=
  mmap (fun _ => a <- fresh ;; o <- fresh ;; ret (a, o)) inits.

Fixpoint wgc_la (inits nexts : list nat) (aos : list (nat * nat)) (ty : normalized_type) : list loop_arg :=
  match inits, nexts, aos with
  | i :: ir, n :: nr, (a, o) :: ar => LaAcc a i n o ty :: wgc_la ir nr ar ty
  | _, _, _ => []
  end.

(** *** Per-CTA constants and thread roles *)
Record wginit : Type := mk_wginit {
  wi_tid : nat; wi_bid : nat; wi_bid32 : nat; wi_rows32 : nat;
  wi_fz : nat; wi_half : nat; wi_w0 : nat; wi_w16 : nat; wi_c0_64 : nat;
  wi_cgrid : nat; wi_items : nat; wi_nch : nat; wi_first : nat;
  wi_tid16_64 : nat;
  wi_xi : nat; wi_tg : nat; wi_og : nat;
  wi_cw : nat; wi_tl : nat; wi_tlr : nat; wi_tlc : nat;
  wi_wbase : nat;
  wi_ubase_b64 : nat;
  wi_tread_b64 : nat;
  wi_gvx_b : nat; wi_gux_b : nat;
  wi_ms_woff64s : list nat;
  wi_ms_roff64_e : nat; wi_ms_roff64_o : nat;
  wi_cp_meta : list (nat * nat * nat * option nat) }. (* (er, eq, eoff, eok) per copy k *)

Definition gen_wgc_init (c : wgc) : M wginit :=
  tidx <- gpuid "gpu.thread_id" ;; bid <- gpuid "gpu.block_id" ;;
  tid <- icast tidx i32t ;; bid32 <- icast bid i32t ;;
  rows32 <- icast (wg_rows c) i32t ;;
  fz <- kf32z ;; half <- kf32_half ;;
  w0 <- k32 0 ;; w16 <- k32 16 ;; c0_64 <- k64 0 ;; c2_64 <- k64 2 ;;
  cgrid <- kidx (wg_grid c) ;; nch <- kidx (wgc_nch c) ;;
  rows1 <- imm "arith.addi" (wg_rows c) (wg_oc c - 1) ;;
  batches <- imm "arith.divui" rows1 (wg_oc c) ;;
  items <- imm "arith.muli" batches (wgc_tpb c) ;;
  first <- cmp ULt idx bid items ;;
  (* tid * 16 as i64 byte offset for cp.async *)
  tid64 <- ext_i64 tid ;; c4_64 <- k64 4 ;;
  tid16_64 <- bin "arith.shli" i64t tid64 c4_64 ;;
  (* thread roles matching WinogradConvPrinter.v *)
  xi <- i32imm "arith.divui" tid 16 ;; sub <- i32imm "arith.remui" tid 16 ;;
  tg <- i32imm "arith.divui" sub 4 ;; og <- i32imm "arith.remui" sub 4 ;;
  cw <- i32imm "arith.divui" tid 32 ;; tl <- i32imm "arith.remui" tid 32 ;;
  tlr <- i32imm "arith.divui" tl (wgc_tc c) ;; tlc <- i32imm "arith.remui" tl (wgc_tc c) ;;
  tl4 <- i32imm "arith.remui" tl 4 ;; tl48 <- i32imm "arith.muli" tl4 8 ;;
  tld4 <- i32imm "arith.divui" tl 4 ;; tpos <- i32b "arith.addi" tl48 tld4 ;;
  wb0 <- i32imm "arith.muli" cw (wg_oc c * 9) ;; wb1 <- i32imm "arith.muli" tl 9 ;;
  wbase <- i32b "arith.addi" wb0 wb1 ;;
  (* U and V store offset within each 1024-byte xi-subrange: (cw * 32 + tpos) * 4 *)
  ub0 <- i32imm "arith.muli" cw 32 ;; ub1 <- i32b "arith.addi" ub0 tpos ;;
  ub1_64 <- ext_i64 ub1 ;; ubase_b64 <- bin "arith.shli" i64t ub1_64 c2_64 ;;
  (* V read base offset within stage (word index * 4): cw*PR*PCQ + tlr*2*PCQ + tlc*2 + LEAD *)
  tr0 <- i32imm "arith.muli" cw (wgc_pr c * wgc_pcq c) ;;
  tr1 <- i32imm "arith.muli" tlr (2 * wgc_pcq c) ;;
  tr2 <- i32imm "arith.muli" tlc 2 ;;
  tr3 <- i32b "arith.addi" tr0 tr1 ;; tr4 <- i32b "arith.addi" tr3 tr2 ;;
  tread <- i32addimm tr4 (wgc_lead c) ;;
  tread64 <- ext_i64 tread ;; tread_b64 <- bin "arith.shli" i64t tread64 c2_64 ;;
  (* FMA load bases (word indices, multiplied by 4 per c): xi*256 + tg*8, xi*256 + og*8 *)
  gx <- i32imm "arith.muli" xi (wgc_kc * 32) ;;
  gt <- i32imm "arith.muli" tg 8 ;; go <- i32imm "arith.muli" og 8 ;;
  gvx <- i32b "arith.addi" gx gt ;; gux <- i32b "arith.addi" gx go ;;
  gvx_b <- i32imm "arith.muli" gvx 4 ;; gux_b <- i32imm "arith.muli" gux 4 ;;
  (* Epilogue MS write offset inside each 1024-byte (jj_local, i) subrange with XOR swizzle:
     ((xi*16 + og*4 + tg) * 4) xor (i * 16), zero-padding and 32-way bank-conflict-free *)
  mw0 <- i32imm "arith.muli" xi 16 ;; mw1 <- i32imm "arith.muli" og 4 ;;
  mw2 <- i32b "arith.addi" mw0 mw1 ;; mw3 <- i32b "arith.addi" mw2 tg ;;
  mw_b <- i32imm "arith.muli" mw3 4 ;;
  ms_woff64s <- mmap (fun i =>
    mwi <- (if Nat.eqb i 0 then ret mw_b else i32imm "arith.xori" mw_b (i * 16)) ;;
    ext_i64 mwi) (seq 0 8) ;;
  (* Epilogue MS read base offsets (even/odd q) in 1024-byte swizzled subranges:
     subrange mr_ji = (cw/4)*8 + tld4; swizzle bit b1 = tld4/4, b0 = tld4 mod 4;
     mr_col = ((cw mod 4) xor b0)*16 + tl4*4;
     even q: mr_ji*1024 + b1*64 + mr_col + (q/2)*128;
     odd  q: mr_ji*1024 + (1 - b1)*64 + mr_col + (q/2)*128 *)
  mr_jjl <- i32imm "arith.divui" cw 4 ;; mr_og <- i32imm "arith.remui" cw 4 ;;
  mr_j8 <- i32imm "arith.muli" mr_jjl 8 ;; mr_ji <- i32b "arith.addi" mr_j8 tld4 ;;
  mr_row <- i32imm "arith.muli" mr_ji 1024 ;;
  mr_b1 <- i32imm "arith.divui" tld4 4 ;; mr_b0 <- i32imm "arith.remui" tld4 4 ;;
  mr_ogx <- i32b "arith.xori" mr_og mr_b0 ;;
  mr_o16 <- i32imm "arith.muli" mr_ogx 16 ;; mr_t4 <- i32imm "arith.muli" tl4 4 ;;
  mr_col <- i32b "arith.addi" mr_o16 mr_t4 ;;
  mr_base <- i32b "arith.addi" mr_row mr_col ;;
  mr_e64 <- i32imm "arith.muli" mr_b1 64 ;;
  mr_b1n <- i32imm "arith.xori" mr_b1 1 ;;
  mr_o64 <- i32imm "arith.muli" mr_b1n 64 ;;
  mr_be <- i32b "arith.addi" mr_base mr_e64 ;;
  mr_bo <- i32b "arith.addi" mr_base mr_o64 ;;
  ms_roff64_e <- ext_i64 mr_be ;;
  ms_roff64_o <- ext_i64 mr_bo ;;
  (* Per-copy patch coordinates *)
  cp_meta <- mmap (fun k =>
    ek <- i32addimm tid (256 * k) ;;
    ec <- i32imm "arith.divui" ek (wgc_pr c * wgc_qr c) ;;
    em <- i32imm "arith.remui" ek (wgc_pr c * wgc_qr c) ;;
    er <- i32imm "arith.divui" em (wgc_qr c) ;;
    eq0 <- i32imm "arith.remui" ek (wgc_qr c) ;;
    eqv <- i32imm "arith.muli" eq0 4 ;;
    eo0 <- i32imm "arith.muli" ec (wgc_plane c) ;;
    eo1 <- i32imm "arith.muli" er (wg_w_dim c) ;;
    eo2 <- i32b "arith.addi" eo0 eo1 ;;
    eoff <- i32b "arith.addi" eo2 eqv ;;
    eok <- (if Nat.ltb (wgc_xq c) (256 * (k + 1)) then
              ok <- cmp32imm ULt ek (wgc_xq c) ;; ret (Some ok)
            else ret None) ;;
    ret (er, eqv, eoff, eok)) (seq 0 (wgc_copies c)) ;;
  (* One-time 4-byte store into slot (0, 1) so slot 1 is available before first wait/bar *)
  emit (AsyncSmemStore (vreg w0) ""%string (mk_smem_slot_ref 0 1) 4) ;;;
  ret (mk_wginit tid bid bid32 rows32 fz half w0 w16 c0_64 cgrid items nch first
         tid16_64 xi tg og cw tl tlr tlc wbase ubase_b64 tread_b64 gvx_b gux_b
         ms_woff64s ms_roff64_e ms_roff64_o cp_meta).

(** *** Input-patch [cp.async.cg] issue + commit into buffer 0 stage [stg] *)
Definition gen_wgc_issue (c : wgc) (iv : wginit) (item32 c0_32 : nat) (stg : nat) : M async_mlir_stmt :=
  r <- region (
    b <- i32imm "arith.divui" item32 (wgc_tpb c) ;;
    rem <- i32imm "arith.remui" item32 (wgc_tpb c) ;;
    rq <- i32imm "arith.divui" rem (wgc_ct c) ;;
    cq <- i32imm "arith.remui" rem (wgc_ct c) ;;
    gr1 <- i32imm "arith.muli" rq (2 * wg_tr c) ;;
    gr0 <- i32imm "arith.subi" gr1 (wg_ph c) ;;
    gc1 <- i32imm "arith.muli" cq (2 * wgc_tc c) ;;
    gc0 <- i32imm "arith.subi" gc1 (wg_pw_pad c + wgc_lead c) ;;
    bb <- i32imm "arith.muli" b (wg_ic c * wgc_plane c) ;;
    cb <- i32imm "arith.muli" c0_32 (wgc_plane c) ;;
    rb <- i32imm "arith.muli" gr0 (wg_w_dim c) ;;
    s0 <- i32b "arith.addi" bb cb ;;
    s1 <- i32b "arith.addi" s0 rb ;;
    base <- i32b "arith.addi" s1 gc0 ;;
    lines <- mmap (fun k =>
      let '(er, eqv, eoff, eok_opt) := nth k (wi_cp_meta iv) (0, 0, 0, None) in
      gr <- i32b "arith.addi" gr0 er ;;
      gc <- i32b "arith.addi" gc0 eqv ;;
      okr <- cmp32imm ULt gr (wg_h c) ;;
      okc <- cmp32imm ULt gc (wg_w_dim c) ;;
      ok0 <- bin "arith.andi" i1t okr okc ;;
      ok <- (match eok_opt with Some eok => bin "arith.andi" i1t eok ok0 | None => ret ok0 end) ;;
      src0 <- i32b "arith.addi" base eoff ;;
      src <- sel i32t ok src0 (wi_w0 iv) ;;
      sz <- sel i32t ok (wi_w16 iv) (wi_w0 iv) ;;
      gp <- wgc_gptr (wg_x c) (wg_xty c) (wg_xtext c) src ;;
      d_off <- (match eok_opt with
                | Some eok =>
                    sink <- k64 ((wgc_xq c - 256 * k) * 16) ;;
                    sel i64t eok (wi_tid16_64 iv) sink
                | None => ret (wi_tid16_64 iv)
                end) ;;
      let span := match eok_opt with Some _ => (wgc_xq c - 256 * k + 1) * 16 | None => 4096 end in
      ret (mk_cp_line (vreg d_off) (k * 4096) span (vreg gp) 16 (Some (vreg sz)) []))
      (seq 0 (wgc_copies c)) ;;
    tg <- tagq ;;
    emit (AsyncNvvm (NvvmCpAsyncSharedGlobalN tg (mk_smem_slot_ref 0 stg) lines "cg"%string))) ;;
  ret (AsyncSeq (snd r) (AsyncNvvm NvvmCpAsyncCommitGroup)).

(** *** Weight loads (9 words, flipped index [8 - 3*k - l]) *)
Definition gen_wgc_wload (c : wgc) (iv : wginit) (chw : nat) : M (list (list nat)) :=
  wc0 <- i32imm "arith.muli" chw (wgc_kc * wg_oc c * 9) ;;
  wc1 <- i32b "arith.addi" wc0 (wi_wbase iv) ;;
  mmap (fun k =>
    mmap (fun l =>
      wi <- i32addimm wc1 (8 - 3 * k - l) ;;
      wix <- i32_to_idx wi ;;
      op1 "memref.load" f32t [(wg_w c, wg_wty c); (wix, idx)] []) [0; 1; 2]) [0; 1; 2].

(** *** Weight transform [U = G g G^T] and store to buffer 1 [(1, 0)] *)
Definition gen_wgc_u (iv : wginit) (gs : list (list nat)) : M unit :=
  let g k l := nth l (nth k gs []) 0 in
  ts <- mmap (fun l =>
    te <- fbin "arith.addf" (g 0 l) (g 2 l) ;;
    tf1 <- fbin "arith.addf" te (g 1 l) ;;
    t1 <- fbin "arith.mulf" tf1 (wi_half iv) ;;
    tf2 <- fbin "arith.subf" te (g 1 l) ;;
    t2 <- fbin "arith.mulf" tf2 (wi_half iv) ;;
    ret [g 0 l; t1; t2; g 2 l]) [0; 1; 2] ;;
  let t a l := nth a (nth l ts []) 0 in
  words <- mmap (fun a =>
    ue <- fbin "arith.addf" (t a 0) (t a 2) ;;
    uf1 <- fbin "arith.addf" ue (t a 1) ;;
    u1 <- fbin "arith.mulf" uf1 (wi_half iv) ;;
    uf2 <- fbin "arith.subf" ue (t a 1) ;;
    u2 <- fbin "arith.mulf" uf2 (wi_half iv) ;;
    let us := [t a 0; u1; u2; t a 2] in
    mmap (fun b =>
      let xi := 4 * a + b in
      ui <- f2i (nth b us 0) ;;
      ret (ui, mk_cp_line (vreg (wi_ubase_b64 iv)) (xi * 1024) 1024 ""%string 4 None [])) [0; 1; 2; 3]) [0; 1; 2; 3] ;;
  let flat := concat words in
  match flat with
  | w0 :: ws =>
      tg <- tagq ;;
      emit (AsyncNvvm (NvvmSmemStoreN tg (mk_smem_slot_ref 1 0) w0 ws))
  | [] => ret tt
  end.

(** *** Input patch transform [V = B^T d B]: loads from [(0, 0)], stores to [(2, 0)] *)
Definition wgc_bt (a : nat) : nat * nat * bool :=
  match a with 0 => (0, 2, true) | 1 => (1, 2, false) | 2 => (2, 1, true) | _ => (1, 3, true) end.
Definition wgc_addsub (sub : bool) : string := if sub then "arith.subf"%string else "arith.addf"%string.

Definition gen_wgc_v (c : wgc) (iv : wginit) : M async_mlir_stmt :=
  let dspan := (wgc_xs c - (3 * wgc_pcq c + 3)) * 4 in
  rd_r <- region (
    ds <- mmap (fun i =>
      mmap (fun m =>
        d_i <- fresh ;; tg <- tagq ;;
        emit (AsyncNvvm (NvvmSmemLoadAt tg d_i (mk_smem_slot_ref 0 0)
                (mk_cp_line (vreg (wi_tread_b64 iv)) ((i * wgc_pcq c + m) * 4) dspan ""%string 4 None []))) ;;;
        i2f d_i) [0; 1; 2; 3]) [0; 1; 2; 3] ;;
    let d i m := nth m (nth i ds []) 0 in
    ss <- mmap (fun a =>
      let '(ia1, ia2, sa) := wgc_bt a in
      mmap (fun m => fbin (wgc_addsub sa) (d ia1 m) (d ia2 m)) [0; 1; 2; 3]) [0; 1; 2; 3] ;;
    let sv a m := nth m (nth a ss []) 0 in
    words <- mmap (fun a =>
      mmap (fun b =>
        let '(jb1, jb2, sb) := wgc_bt b in
        let xi := 4 * a + b in
        vf <- fbin (wgc_addsub sb) (sv a jb1) (sv a jb2) ;;
        vi <- f2i vf ;;
        ret (vi, mk_cp_line (vreg (wi_ubase_b64 iv)) (xi * 1024) 1024 ""%string 4 None [])) [0; 1; 2; 3]) [0; 1; 2; 3] ;;
    ret (concat words)) ;;
  let '(flat, rd_stmt) := rd_r in
  st_r <- region (
    match flat with
    | w0 :: ws =>
        tg <- tagq ;;
        emit (AsyncNvvm (NvvmSmemStoreN tg (mk_smem_slot_ref 2 0) w0 ws))
    | [] => ret tt
    end) ;;
  ret (AsyncSeq rd_stmt (snd st_r)).

(** *** Transformed-domain FMA loop ([c = 0..7]): loads V from [(2, 0)] and U from [(1, 0)] *)
Definition gen_wgc_fma (iv : wginit) (in_accs : list nat) : M (list nat) :=
  let fix go (k : nat) (cur : list nat) : M (list nat) :=
    match k with
    | 0 => ret cur
    | S k' =>
        let ch_c := wgc_kc - S k' in
        av_b <- i32addimm (wi_gvx_b iv) (ch_c * 32 * 4) ;;
        bv_b <- i32addimm (wi_gux_b iv) (ch_c * 32 * 4) ;;
        av_b64 <- ext_i64 av_b ;;
        bv_b64 <- ext_i64 bv_b ;;
        avs <- mmap (fun i =>
          d <- fresh ;; tg <- tagq ;;
          emit (AsyncNvvm (NvvmSmemLoadAt tg d (mk_smem_slot_ref 2 0)
                  (mk_cp_line (vreg av_b64) (i * 4) (16 * 1024 - 28) ""%string 4 None []))) ;;;
          i2f d) (seq 0 8) ;;
        bvs <- mmap (fun j =>
          d <- fresh ;; tg <- tagq ;;
          emit (AsyncNvvm (NvvmSmemLoadAt tg d (mk_smem_slot_ref 1 0)
                  (mk_cp_line (vreg bv_b64) (j * 4) (16 * 1024 - 28) ""%string 4 None []))) ;;;
          i2f d) (seq 0 8) ;;
        next_rows <- mmap (fun i =>
          let ai := nth i avs 0 in
          mmap (fun j =>
            let bj := nth j bvs 0 in
            let acc := nth (8 * i + j) cur 0 in
            ffma ai bj acc) (seq 0 8)) (seq 0 8) ;;
        go k' (concat next_rows)
    end in
  go wgc_kc in_accs.

(** *** Epilogue index setup and output-transform rounds ([k = 0, 1]) *)
Record wgep : Type := mk_wgep {
  we_evt : nat; we_epix : nat; we_ebr : nat }.

Definition gen_wgc_ep_pre (c : wgc) (iv : wginit) (it32 : nat) : M wgep :=
  eb <- i32imm "arith.divui" it32 (wgc_tpb c) ;;
  erem <- i32imm "arith.remui" it32 (wgc_tpb c) ;;
  erq <- i32imm "arith.divui" erem (wgc_ct c) ;;
  ecq <- i32imm "arith.remui" erem (wgc_ct c) ;;
  et0r <- i32imm "arith.muli" erq (wg_tr c) ;;
  et0c <- i32imm "arith.muli" ecq (wgc_tc c) ;;
  eti <- i32b "arith.addi" et0r (wi_tlr iv) ;;
  etj <- i32b "arith.addi" et0c (wi_tlc iv) ;;
  evr <- cmp32imm ULt eti (wgc_th c) ;;
  evc <- cmp32imm ULt etj (wgc_tw c) ;;
  evt <- bin "arith.andi" i1t evr evc ;;
  erow <- i32imm "arith.muli" eti (2 * wgc_ow c) ;;
  ecol <- i32imm "arith.muli" etj 2 ;;
  epix <- i32b "arith.addi" erow ecol ;;
  ebr <- i32imm "arith.muli" eb (wg_oc c) ;;
  ret (mk_wgep evt epix ebr).

Definition gen_wgc_round_st (iv : wginit) (accs : list nat) (k : nat) : M async_mlir_stmt :=
  lo_r <- region (
    words <- mmap (fun jj =>
      mmap (fun i =>
        ai <- f2i (nth (8 * i + 4 * k + jj) accs 0) ;;
        ret (ai, mk_cp_line (vreg (nth i (wi_ms_woff64s iv) 0)) ((jj * 8 + i) * 1024) 1024 ""%string 4 None []))
        (seq 0 8)) [0; 1] ;;
    match concat words with
    | w0 :: ws =>
        tg <- tagq ;;
        emit (AsyncNvvm (NvvmSmemStoreN tg (mk_smem_slot_ref 1 0) w0 ws))
    | [] => ret tt
    end) ;;
  hi_r <- region (
    words <- mmap (fun jj =>
      mmap (fun i =>
        ai <- f2i (nth (8 * i + 4 * k + (2 + jj)) accs 0) ;;
        ret (ai, mk_cp_line (vreg (nth i (wi_ms_woff64s iv) 0)) ((jj * 8 + i) * 1024) 1024 ""%string 4 None []))
        (seq 0 8)) [0; 1] ;;
    match concat words with
    | w0 :: ws =>
        tg <- tagq ;;
        emit (AsyncNvvm (NvvmSmemStoreN tg (mk_smem_slot_ref 2 0) w0 ws))
    | [] => ret tt
    end) ;;
  ret (AsyncSeq (snd lo_r) (snd hi_r)).

Definition gen_wgc_round_rd (c : wgc) (iv : wginit) (ep : wgep) (k : nat) : M unit :=
  mfor 2 (fun h =>
    let buf := if Nat.eqb h 0 then 1 else 2 in
    ms <- mmap (fun q =>
      d <- fresh ;; tg <- tagq ;;
      let roff := if Nat.even q then wi_ms_roff64_e iv else wi_ms_roff64_o iv in
      emit (AsyncNvvm (NvvmSmemLoadAt tg d (mk_smem_slot_ref buf 0)
              (mk_cp_line (vreg roff) ((q / 2) * 128) (15 * 1024 + 128) ""%string 4 None []))) ;;;
      i2f d) (seq 0 16) ;;
    let m q := nth q ms 0 in
    rs <- mmap (fun j =>
      ra <- fbin "arith.addf" (m j) (m (4 + j)) ;;
      r0 <- fbin "arith.addf" ra (m (8 + j)) ;;
      rb <- fbin "arith.subf" (m (4 + j)) (m (8 + j)) ;;
      r1 <- fbin "arith.subf" rb (m (12 + j)) ;;
      ret (r0, r1)) [0; 1; 2; 3] ;;
    let r p j := let pr := nth j rs (0, 0) in if Nat.eqb p 0 then fst pr else snd pr in
    ys <- mmap (fun p =>
      ya <- fbin "arith.addf" (r p 0) (r p 1) ;;
      y0 <- fbin "arith.addf" ya (r p 2) ;;
      yb <- fbin "arith.subf" (r p 1) (r p 2) ;;
      y1 <- fbin "arith.subf" yb (r p 3) ;;
      ret (y0, y1)) [0; 1] ;;
    (* oc = cw + 8*h + 16*k *)
    oc <- i32addimm (wi_cw iv) (8 * h + 16 * k) ;;
    orow <- i32b "arith.addi" (we_ebr ep) oc ;;
    orok <- cmp32 ULt orow (wi_rows32 iv) ;;
    ook <- bin "arith.andi" i1t (we_evt ep) orok ;;
    sbody <- region (
      ob <- i32imm "arith.muli" orow (wgc_oh c * wgc_ow c) ;;
      oo <- i32b "arith.addi" ob (we_epix ep) ;;
      mfor 2 (fun p =>
        let '(y0, y1) := nth p ys (0, 0) in
        oa <- i32addimm oo (p * wgc_ow c) ;;
        oix <- i32_to_idx oa ;;
        tg <- tagq ;;
        emit (AsyncNvvm (NvvmGlobalVecStore tg [y0; y1] (wg_o c) (wg_oty c) (wg_otext c) oix 8)))) ;;
    emit (AsyncLocalIf (vreg ook) (snd sbody))).

(** *** Kernel builder *)
Definition gen_wgc_kernel (c : wgc) : M wg_kernel :=
  ini <- region (gen_wgc_init c) ;;
  let '(iv, inis) := ini in
  (* first-item prologue: if bid < items then issue(bid, 0, stage 0) else store 0 to (0, 0) *)
  f_then <- gen_wgc_issue c iv (wi_bid32 iv) (wi_w0 iv) 0 ;;
  let f_else := AsyncSmemStore (vreg (wi_w0 iv)) ""%string (mk_smem_slot_ref 0 0) 4 in
  let first_stmt := AsyncBranchIf (vreg (wi_first iv)) f_then (Some f_else) in
  (* persistent item loop *)
  item <- fresh ;;
  ipre <- region (icast item i32t) ;;
  let '(it32, ipre_stmt) := ipre in
  (* channel chunk loop *)
  let single := Nat.eqb (wgc_nch c) 1 in
  ch <- fresh ;;
  let a0 := repeat (wi_fz iv) 64 in
  aa <- (if single then ret [] else wgc_mk_accs a0) ;;
  wl_r <- region (
    chw <- (if single then ret (wi_w0 iv) else icast ch i32t) ;;
    gs <- gen_wgc_wload c iv chw ;;
    ret (chw, gs)) ;;
  let '((chw, gs), wload_stmt) := wl_r in
  ch_next_stmt <- (if single then ret AsyncSkip
                   else
                     chn_pre <- region (
                       nch <- i32imm "arith.addi" chw 1 ;;
                       more <- cmp32imm ULt nch (wgc_nch c) ;;
                       nc0 <- i32imm "arith.muli" nch wgc_kc ;;
                       ret (more, nc0)) ;;
                     let '((more, nc0), chn_pre_stmt) := chn_pre in
                     chn_then <- gen_wgc_issue c iv it32 nc0 1 ;;
                     ret (AsyncSeq chn_pre_stmt (AsyncBranchIf (vreg more) chn_then None))) ;;
  u_r <- region (gen_wgc_u iv gs) ;;
  v_stmt <- gen_wgc_v c iv ;;
  let fma_in := if single then a0 else map fst aa in
  fma_r <- region (gen_wgc_fma iv fma_in) ;;
  let '(next_accs, fma_stmt) := fma_r in
  let ch_args := if single then [] else wgc_la a0 next_accs aa f32t in
  (* next-item prefetch into stage 0 *)
  nxt_pre <- region (
    nxt <- ib "arith.addi" item (wi_cgrid iv) ;;
    nmore <- cmp ULt idx nxt (wi_items iv) ;;
    nxt32 <- icast nxt i32t ;;
    ret (nmore, nxt32)) ;;
  let '((nmore, nxt32), nxt_pre_stmt) := nxt_pre in
  nxt_then <- gen_wgc_issue c iv nxt32 (wi_w0 iv) 0 ;;
  let next_stmt := AsyncSeq nxt_pre_stmt (AsyncBranchIf (vreg nmore) nxt_then None) in
  (* epilogue *)
  ep_r <- region (gen_wgc_ep_pre c iv it32) ;;
  let '(ep, ep_pre_stmt) := ep_r in
  let out_accs := if single then next_accs else map snd aa in
  r0_st <- gen_wgc_round_st iv out_accs 0 ;;
  r0_rd_r <- region (gen_wgc_round_rd c iv ep 0) ;;
  r1_st <- gen_wgc_round_st iv out_accs 1 ;;
  r1_rd_r <- region (gen_wgc_round_rd c iv ep 1) ;;
  ret (mk_wg_kernel single inis first_stmt
         (vreg item) (vreg (wi_bid iv)) (vreg (wi_items iv)) (vreg (wi_cgrid iv))
         ipre_stmt
         (vreg ch) (vreg (wi_nch iv)) ch_args
         wload_stmt ch_next_stmt (snd u_r) v_stmt fma_stmt
         next_stmt ep_pre_stmt
         r0_st (snd r0_rd_r) r1_st (snd r1_rd_r)).

Definition wgc_kernel (c : wgc) : wg_kernel := fst (gen_wgc_kernel c (mk_gst (wg_first c) [])).

(** *** Plan, signature, gate, and one-role soundness theorem *)
Definition wgc_threads : role_id -> nat := fun _ => wg_nt.

Definition wgc_plan (c : wgc) : smem_plan :=
  let sb0 := wgc_sb0 c in
  let off1 := 2 * sb0 in
  let off2 := off1 + wgc_sb1 in
  let bytes := off2 + wgc_sb2 in
  mk_smem_plan
    [mk_smem_region 0 0 sb0;
     mk_smem_region 1 off1 wgc_sb1;
     mk_smem_region 2 off2 wgc_sb2]
    bytes (bytes + 1024).

Definition wgc_sig (c : wgc) : list (string * string) :=
  [(vreg (wg_x c), wg_xtext c);
   (vreg (wg_w c), wg_wtext c);
   (vreg (wg_o c), wg_otext c);
   (vreg (wg_rows c), "index");
   (vreg (wg_px c), "index");
   (vreg (wg_pw c), "index");
   (vreg (wg_po c), "index")]%string.

Definition wgc_uc (k : wg_kernel) : list string := stmt_branch_conds (wg_prog k).

Definition wgc_gate (c : wgc) (k : wg_kernel) : bool :=
  wg_gate (wgc_uc k) (wgc_sig c) (wgc_plan c) k.

Theorem wgc_gate_one_role : forall c k, wgc_gate c k = true ->
  forall bo tc,
    bridge_safe (ring_st0g wg_nslot wg_nt) (solo (wg_trace bo tc k)) /\
    thread_settled (wg_trace bo tc k).
Proof.
  intros c k H bo tc. exact (wg_gate_one_role (wgc_uc k) (wgc_sig c) (wgc_plan c) k H bo tc).
Qed.

Definition wgc_print_body (c : wgc) (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    (ind : string) (k : wg_kernel) : string :=
  ext_preamble wg_rs wgc_threads (wgc_plan c) ind (ext_validator_prog (wg_prog k)) (wg_static_refs k) ++
  print_wg (ext_kernel_hook_elem rp rt wg_rs) ind k.
