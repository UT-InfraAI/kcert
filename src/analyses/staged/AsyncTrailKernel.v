(** * A persistent kernel on the trailing-barrier cp.async ring (KCert #1697, #1706 Wave 1)

    The statement form of AsyncRingTrail.v's schedule, as AsyncSchedBlock.v and AsyncVxKernel.v are for the
    read-ahead ring of the [Tf32MmaGemm] composites.  A trail tile ([trail_tile]) is

    - its [ns - 1] prologue groups ([pro_okb]: a full group, or a branch between a full group and the zero group),
      at window position 0;
    - one window loop [scf.for iv = %c0 to max(ub, %c0)] whose body is the group of window [w + ns - 1] (again
      [pro_okb]), [wait_group (ns - 1)], [gpu.barrier], the reads of window [w] ([rd_okb 0]) and [gpu.barrier];
    - [wait_group 0], the epilogue's register work and the tile-end [gpu.barrier].

    The kernel ([tkernel]) is register work once per CTA and a persistent loop of tiles, each register work, a
    trail tile and, optionally, the block vote of AsyncVxKernel.v ([vote_stmt]: every warp stores its vote into the
    vote bank, a barrier, every thread reads the votes, then the uniform branch between the epilogue and the exact
    fallback) after the tile-end barrier.  [tk_trace] is its action list for a branch and trip-count oracle; [tk_gate_one_role]: a kernel that
    passes [tk_gate] (the shape check and the printer extension's checks) is accepted by the epoch monitor in every
    schedule of its one role and is settled between the role's threads, for every oracle and every depth
    [ns >= 1].  The trusted modelling fact is the one of AsyncSchedBlock.v and AsyncVxKernel.v: the printed loops run
    as [sb_trace] says (docs/TRUST_BOUNDARY.md).

    The window group's [scf.if] is a free branch of the oracle, not tied to the window loop's trip count, so its
    else side must still give the window's slots a writer ([zgrp]): with an empty group there, a first tile whose
    oracle skips the copy of window [ns - 1] and still reads it reads a slot no thread wrote, which the epoch
    monitor rejects.  The legacy kernel's empty [commit] in that branch needs the branch tied to the trip count. *)
From Stdlib Require Import Strings.String.
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncProjection AsyncEpochBridge
  AsyncRingOneRole AsyncRingTrail AsyncSchedBlock AsyncOpConsistency AsyncPrimGuard AsyncKernelExt AsyncVxKernel.
Import ListNotations.
Open Scope list_scope.

(** ** The tile and the kernel *)
Record trail_tile : Type := mk_trail {
  tt_pro : list async_mlir_stmt;                    (* the prologue groups, stage [st] *)
  tt_iv : string; tt_ub : string; tt_args : list loop_arg;
  tt_g : async_mlir_stmt;                           (* the group of window [w + ns - 1], stage [ns - 1] *)
  tt_r : async_mlir_stmt;                           (* the reads of window [w], stage 0 *)
  tt_ep : async_mlir_stmt }.                        (* the epilogue *)

Record trail_wv_tile : Type := mk_trail_wv {
  tw_pro : list async_mlir_stmt;
  tw_iv : string; tw_ub : string; tw_args : list loop_arg;
  tw_g : async_mlir_stmt;
  tw_r1 : async_mlir_stmt;
  tw_vote : vvote;
  tw_ep : async_mlir_stmt }.

Section Shape.
Variable ns : nat.

Definition tt_body (t : trail_tile) : async_mlir_stmt :=
  AsyncSeq (tt_g t) (AsyncSeq (swait (ns - 1)) (AsyncSeq sbar (AsyncSeq (tt_r t) sbar))).
Definition tt_tail (t : trail_tile) : async_mlir_stmt := AsyncSeq (swait 0) (AsyncSeq (tt_ep t) sbar).
Definition tt_sblock (t : trail_tile) : sblock :=
  SbSeq (SbAt (fold_right AsyncSeq AsyncSkip (tt_pro t)))
    (SbSeq (SbSeg (tt_iv t) (tt_ub t) (tt_args t) (tt_body t)) (SbAt (tt_tail t))).

Definition tt_okb (t : trail_tile) : bool :=
  Nat.eqb (length (tt_pro t)) (ns - 1) &&
  forallb (fun x => pro_okb (fst x) (snd x)) (combine (seq 0 (ns - 1)) (tt_pro t)) &&
  pro_okb (ns - 1) (tt_g t) && rd_okb 0 (tt_r t) && sc_okb (tt_ep t).

Definition tw_body (t : trail_wv_tile) : async_mlir_stmt :=
  AsyncSeq (tw_g t) (AsyncSeq (swait (ns - 1)) (AsyncSeq sbar (AsyncSeq (tw_r1 t) (AsyncSeq (vote_stmt (tw_vote t)) sbar)))).
Definition tw_tail (t : trail_wv_tile) : async_mlir_stmt := AsyncSeq (swait 0) (AsyncSeq (tw_ep t) sbar).
Definition tw_sblock (t : trail_wv_tile) : sblock :=
  SbSeq (SbAt (fold_right AsyncSeq AsyncSkip (tw_pro t)))
    (SbSeq (SbSeg (tw_iv t) (tw_ub t) (tw_args t) (tw_body t)) (SbAt (tw_tail t))).

Definition wrb_okb (d : nat) (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncSeq a (AsyncNvvm (NvvmSmemStoreN _ r _ _)) =>
      sc_okb a && Nat.eqb (ssr_buf r) 1 && Nat.eqb (ssr_stage r) d
  | AsyncNvvm (NvvmSmemStoreN _ r _ _) =>
      Nat.eqb (ssr_buf r) 1 && Nat.eqb (ssr_stage r) d
  | _ => false
  end.

Fixpoint rd2_okb (d : nat) (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncBranchIf _ x (Some y) => rd2_okb d x && rd2_okb d y
  | AsyncSeq p (AsyncSeq (AsyncBarrier BinNums.N0) (AsyncSeq wr (AsyncSeq (AsyncBarrier BinNums.N0) rd))) =>
      rd2_okb d p && wrb_okb d wr && rd_okb d rd
  | _ => rd_okb d s
  end.

Definition tw_okb (nt : nat) (t : trail_wv_tile) : bool :=
  Nat.eqb (length (tw_pro t)) (ns - 1) &&
  forallb (fun x => pro_okb (fst x) (snd x)) (combine (seq 0 (ns - 1)) (tw_pro t)) &&
  pro_okb (ns - 1) (tw_g t) && rd_okb 0 (tw_r1 t) &&
  Nat.eqb (vv_warps (tw_vote t) * 32) nt && rd2_okb 0 (vv_tail (tw_vote t)) &&
  sc_okb (tw_ep t).
End Shape.

(** A tile of the persistent loop: register work, then the trail tile, then optionally the block vote. *)
Record ttile_s : Type := mk_ttile_s { ts_pre : async_mlir_stmt; ts_ring : trail_tile; ts_vote : option vvote }.
Definition ts_sblock (ns : nat) (t : ttile_s) : sblock := SbSeq (SbAt (ts_pre t)) (tt_sblock ns (ts_ring t)).
Definition ts_post (t : ttile_s) : async_mlir_stmt :=
  match ts_vote t with None => AsyncSkip | Some v => vote_stmt v end.

Inductive tkernel : Type :=
| TkLoop (tk_init_ : async_mlir_stmt) (tk_iv_ tk_lo_ tk_up_ tk_st_ : string) (tk_tile_ : ttile_s)
| TkSingleVote (tk_init_ : async_mlir_stmt) (tk_cond_ : string) (tk_wv_ : trail_wv_tile).

Definition mk_tkernel := TkLoop.
Definition tk_init (k : tkernel) : async_mlir_stmt :=
  match k with TkLoop ini _ _ _ _ _ | TkSingleVote ini _ _ => ini end.

(** Tile [i]: its block from window position 0, then its vote, traced at the tile loop's iteration [i] (the vote's
    evaluation). *)
Definition tk_tile_trace (ns nt : nat) (bo : list nat -> bool) (tc : list nat -> nat) (t : ttile_s) (i : nat) :=
  fst (sbt ns nt bo tc [1; i] 0 (ts_sblock ns t)) ++ trs ns nt bo tc i ([1; i] ++ [2]) (ts_post t).

Definition tk_trace (ns nt : nat) (bo : list nat -> bool) (tc : list nat -> nat) (k : tkernel) : list epoch_action :=
  match k with
  | TkLoop ini _ _ _ _ tile =>
      trs ns nt bo tc 0 [0] ini ++ concat (map (tk_tile_trace ns nt bo tc tile) (seq 0 (tc [1])))
  | TkSingleVote ini _ wv =>
      trs ns nt bo tc 0 [0] ini ++ (if bo [1] then fst (sbt ns nt bo tc [1; 0] 0 (tw_sblock ns wv)) else [])
  end.

Definition tk_okb (ns nt : nat) (k : tkernel) : bool :=
  match k with
  | TkLoop ini _ _ _ _ tile =>
      sc_okb ini && sc_okb (ts_pre tile) && tt_okb ns (ts_ring tile) &&
      match ts_vote tile with None => true | Some v => vote_okb nt v end
  | TkSingleVote ini _ wv =>
      sc_okb ini && tw_okb ns nt wv
  end.

(** ** The action list of a checked kernel is a [fring_items] *)
Section Trace.
Variable ns : nat.
Hypothesis Hns : 0 < ns.
Variable nt : nat.
Variable bo : list nat -> bool.
Variable tc : list nat -> nat.
Notation tr := (trs ns nt bo tc).
Notation sbt := (sbt ns nt bo tc).
(** The role's [nt] threads (a barrier of the trace counts [nt + 0]), the two rings and the vote bank. *)
Local Notation M := (S (2 * ns)).
Local Notation rbar := (AsyncRingOneRole.rbar (nt + 0)).
Local Notation ftile_acts := (AsyncRingTrail.ftile_acts ns (nt + 0)).
Local Notation fitem_acts := (AsyncRingTrail.fitem_acts ns (nt + 0)).
Local Notation fitem_ok := (AsyncRingTrail.fitem_ok ns (nt + 0) M).

Lemma tr_skip : forall it p, tr it p AsyncSkip = [].
Proof. reflexivity. Qed.

Lemma body_tt : forall t w P, tr w P (tt_body ns t) =
  tr w (P ++ [0]) (tt_g t) ++ [ActCpAsyncWait 0 (ns - 1); rbar] ++ tr w (P ++ [1; 1; 1; 0]) (tt_r t) ++ [rbar].
Proof. intros. unfold tt_body. rewrite !tr_seq, <- !app_assoc. reflexivity. Qed.

Lemma tail_tt : forall t it P, tr it P (tt_tail t) = [ActCpAsyncWait 0 0] ++ tr it (P ++ [1; 0]) (tt_ep t) ++ [rbar].
Proof. intros. unfold tt_tail. rewrite !tr_seq, <- !app_assoc. reflexivity. Qed.

(** A checked tile, after register actions [pre], is an [ftile_ok] tile of [fring_prog]. *)
Lemma tt_tile : forall t p pre, forallb is_sc pre = true -> tt_okb ns t = true ->
  exists ft, ftile_ok ns ft /\ pre ++ fst (sbt p 0 (tt_sblock ns t)) = ftile_acts ft.
Proof.
  intros t p pre Hpre H. unfold tt_okb in H.
  apply andb_prop in H as [H Hep]. apply andb_prop in H as [H Hr]. apply andb_prop in H as [H Hg].
  apply andb_prop in H as [Hlen Hpro]. apply Nat.eqb_eq in Hlen. rewrite <- Hlen in Hpro.
  unfold tt_sblock. rewrite sbt_seq, sbt_at. cbn [fst snd]. rewrite sbt_seq, sbt_seg, sbt_at. cbn [fst snd].
  destruct (head_trace ns Hns nt bo tc (tt_pro t) 0 0 (p ++ [0]) AsyncSkip Hpro) as (f & p' & Hf & Eh).
  rewrite Eh, tr_skip, app_nil_r. rewrite Hlen in Hf |- *. rewrite Nat.max_0_r, Nat.sub_0_r.
  set (np := tc ((p ++ [1]) ++ [0])).
  exists (mk_ftile pre (fun st => if Nat.ltb st (ns - 1) then f st else zgrp ns st) np
            (fun w => if Nat.ltb w np then tr w ((((p ++ [1]) ++ [0]) ++ [w]) ++ [0]) (tt_g t) else zgrp ns (w + ns - 1))
            (fun w => if Nat.ltb w np then tr w ((((p ++ [1]) ++ [0]) ++ [w]) ++ [1; 1; 1; 0]) (tt_r t) else [])
            (tr np (((p ++ [1]) ++ [1]) ++ [1; 0]) (tt_ep t))).
  split.
  - unfold ftile_ok. cbn [ft_pre ft_pro ft_np ft_g ft_r ft_ep]. split; [exact Hpre|]. split; [|split].
    + intros st Hst. rewrite (proj2 (Nat.ltb_lt st (ns - 1)) Hst). exact (Hf st ltac:(lia)).
    + intros w. cbv beta. destruct (Nat.ltb_spec w np) as [Hw|Hw].
      * split.
        -- replace (w + ns - 1) with (w + (ns - 1)) by lia. apply (tr_pro ns Hns nt bo tc (tt_g t) (ns - 1) w). exact Hg.
        -- pose proof (tr_rd ns Hns nt bo tc (tt_r t) 0 w ((((p ++ [1]) ++ [0]) ++ [w]) ++ [1; 1; 1; 0]) Hr) as R.
           rewrite Nat.add_0_r in R. exact R.
      * split; [right; exists []; split; reflexivity|reflexivity].
    + exact (tr_sc ns nt bo tc (tt_ep t) np _ Hep).
  - unfold ftile_acts. cbn [ft_pre ft_pro ft_np ft_g ft_r ft_ep]. f_equal.
    assert (Ep : flat_map (fun st => if Nat.ltb st (ns - 1) then f st else zgrp ns st) (seq 0 (ns - 1)) = flat_map f (seq 0 (ns - 1))).
    { apply flat_map_ext_in. intros i Hi. apply in_seq in Hi. rewrite (proj2 (Nat.ltb_lt i (ns - 1))) by lia. reflexivity. }
    rewrite Ep. f_equal. rewrite tail_tt. cbn [ft_ep ft_np]. f_equal.
    rewrite flat_map_concat_map. f_equal. apply map_ext_in. intros w Hw. apply in_seq in Hw.
    unfold fwin_acts. cbn [ft_g ft_r]. rewrite (proj2 (Nat.ltb_lt w np)) by lia. rewrite body_tt. reflexivity.
Qed.

Lemma fgens_ok_mono : forall its lo lo', lo <= lo' -> fgens_ok lo' its -> fgens_ok lo its.
Proof.
  induction its as [|x its IH]; intros lo lo' Hl H; [exact I|].
  destruct x as [t|t w g tl]; cbn [fgens_ok] in *; [exact (IH lo lo' Hl H)|]. destruct H as [H1 H2]. split; [lia|exact H2].
Qed.

(** The vote of a voting tile has evaluation [i]. *)
Definition fgen (i : nat) (x : fitem) : Prop := match x with FVote _ _ g _ => g = i | _ => True end.

Lemma tr_vote : forall v i q, tr i q (vote_stmt v) =
  vote_acts ns (nt + 0) (vv_warps v) i ++ tr i (q ++ [1; 1; 1]) (vv_tail v).
Proof. intros v i q. unfold vote_stmt. rewrite !tr_seq, <- !app_assoc. reflexivity. Qed.

(** A checked tile is a trail tile, followed by its vote when it has one. *)
Lemma tk_item : forall tile i,
  sc_okb (ts_pre tile) && tt_okb ns (ts_ring tile) &&
  match ts_vote tile with None => true | Some v => vote_okb nt v end = true ->
  exists x, fitem_ok x /\ tk_tile_trace ns nt bo tc tile i = fitem_acts x /\ fgen i x.
Proof.
  intros tile i H. apply andb_prop in H as [H Hv]. apply andb_prop in H as [Hp Ht].
  destruct (tt_tile (ts_ring tile) ([1; i] ++ [1]) (tr 0 ([1; i] ++ [0]) (ts_pre tile))
              (tr_sc ns nt bo tc _ 0 _ Hp) Ht) as (ft & Hft & Eft).
  unfold tk_tile_trace, ts_sblock. rewrite sbt_seq, sbt_at. cbn [fst snd]. rewrite Eft. unfold ts_post.
  destruct (ts_vote tile) as [v|].
  - apply andb_prop in Hv as [Hw Htl]. apply Nat.eqb_eq in Hw. rewrite tr_vote.
    exists (FVote ft (vv_warps v) i (tr i (([1; i] ++ [2]) ++ [1; 1; 1]) (vv_tail v))).
    split; [|split; reflexivity]. cbn [AsyncRingTrail.fitem_ok]. split; [exact Hft|]. split; [lia|]. split; [lia|].
    exact (tr_scl ns nt bo tc _ i _ Htl).
  - exists (FTile ft). rewrite tr_skip, app_nil_r. split; [exact Hft|split; reflexivity].
Qed.

Lemma tk_items : forall tile n lo,
  sc_okb (ts_pre tile) && tt_okb ns (ts_ring tile) &&
  match ts_vote tile with None => true | Some v => vote_okb nt v end = true ->
  exists its, Forall fitem_ok its /\ fgens_ok lo its /\
    concat (map (tk_tile_trace ns nt bo tc tile) (seq lo n)) = flat_map fitem_acts its.
Proof.
  intros tile n. induction n as [|n IH]; intros lo H; [exists []; split; [constructor|split; [exact I|reflexivity]]|].
  destruct (IH (S lo) H) as (its & Hits & Hg & E). destruct (tk_item tile lo H) as (x & Hx & Ex & Gx).
  exists (x :: its). split; [constructor; assumption|]. split.
  - destruct x as [t|t w g tl]; cbn [fgens_ok fgen] in *; [exact (fgens_ok_mono its lo (S lo) ltac:(lia) Hg)|].
    subst g. split; [lia|exact Hg].
  - cbn [seq map concat flat_map]. rewrite Ex, E. reflexivity.
Qed.

Lemma body_tw : forall t w P, tr w P (tw_body ns t) =
  tr w (P ++ [0]) (tw_g t) ++ [ActCpAsyncWait 0 (ns - 1); rbar] ++
  tr w (P ++ [1; 1; 1; 0]) (tw_r1 t) ++
  vote_acts ns (nt + 0) (vv_warps (tw_vote t)) w ++
  tr w ((P ++ [1; 1; 1; 1; 0]) ++ [1; 1; 1]) (vv_tail (tw_vote t)) ++ [rbar].
Proof.
  intros. unfold tw_body. rewrite !tr_seq, tr_vote, <- !app_assoc. reflexivity.
Qed.

Lemma tail_tw : forall t it P, tr it P (tw_tail t) = [ActCpAsyncWait 0 0] ++ tr it (P ++ [1; 0]) (tw_ep t) ++ [rbar].
Proof. intros. unfold tw_tail. rewrite !tr_seq, <- !app_assoc. reflexivity. Qed.

Lemma forallb_sc_reg_reads : forall l, forallb is_sc (map (ActScalarRegRead 0) l) = true.
Proof. induction l as [|x l IH]; [reflexivity|cbn; exact IH]. Qed.

Lemma tr_wrb : forall s w p, wrb_okb 0 s = true -> wsb_ok ns w (tr w p s).
Proof.
  intros s w p H. destruct s as [|op| | | | | | |a b| | |]; cbn [wrb_okb] in H; try discriminate.
  - destruct op; try discriminate.
    apply andb_prop in H as [Hbuf Hst]. apply Nat.eqb_eq in Hbuf. apply Nat.eqb_eq in Hst.
    unfold tr, trs. cbn. rewrite app_nil_r.
    exists (map (ActScalarRegRead 0) (map fst (smem_store_words w0 ws))), [].
    split; [|split; [exact (forallb_sc_reg_reads _)|reflexivity]].
    rewrite app_nil_r. f_equal. f_equal. f_equal.
    unfold acc_slot_index, rcfg, AsyncRingOneRole.sb. cbn. rewrite Hbuf, Hst. cbn. rewrite !Nat.add_0_r. reflexivity.
  - destruct b as [|op| | | | | | | | | |]; try discriminate. destruct op; try discriminate.
    apply andb_prop in H as [H Hst]. apply andb_prop in H as [Hsc Hbuf].
    apply Nat.eqb_eq in Hbuf. apply Nat.eqb_eq in Hst.
    rewrite tr_seq.
    exists (tr w (p ++ [0]) a ++ map (ActScalarRegRead 0) (map fst (smem_store_words w0 ws))), [].
    split; [|split; [rewrite forallb_app, (tr_sc ns nt bo tc _ w _ Hsc), forallb_sc_reg_reads; reflexivity|reflexivity]].
    rewrite app_nil_r, <- app_assoc. f_equal.
    unfold tr, trs. cbn. rewrite app_nil_r. f_equal. f_equal. f_equal.
    unfold acc_slot_index, rcfg, AsyncRingOneRole.sb. cbn. rewrite Hbuf, Hst. cbn. rewrite !Nat.add_0_r. reflexivity.
Qed.

Fixpoint tr_rd2 (s : async_mlir_stmt) : forall w p, rd2_okb 0 s = true -> r2_ok ns (nt + 0) w (tr w p s).
Proof.
  destruct s as [| | | | | | |c tb eb|p1 s2| | |];
    intros w p H;
    try (apply R2Base; pose proof (tr_rd ns Hns nt bo tc _ 0 w p H) as R; rewrite Nat.add_0_r in R; exact R).
  - destruct eb as [e|].
    + cbn [rd2_okb] in H. apply andb_prop in H as [H1 H2].
      unfold tr, trs. cbn [stmt_trace]. destruct (bo p).
      * exact (tr_rd2 tb w (p ++ [0]) H1).
      * exact (tr_rd2 e w (p ++ [1]) H2).
    + apply R2Base. pose proof (tr_rd ns Hns nt bo tc _ 0 w p H) as R. rewrite Nat.add_0_r in R. exact R.
  - destruct s2 as [| | | | | | | |b1 r1| | |];
      try (apply R2Base; pose proof (tr_rd ns Hns nt bo tc _ 0 w p H) as R; rewrite Nat.add_0_r in R; exact R).
    destruct b1 as [| | | |st1| | | | | | |];
      try (apply R2Base; pose proof (tr_rd ns Hns nt bo tc _ 0 w p H) as R; rewrite Nat.add_0_r in R; exact R).
    destruct st1;
      try (apply R2Base; pose proof (tr_rd ns Hns nt bo tc _ 0 w p H) as R; rewrite Nat.add_0_r in R; exact R).
    destruct r1 as [| | | | | | | |wr r2| | |];
      try (apply R2Base; pose proof (tr_rd ns Hns nt bo tc _ 0 w p H) as R; rewrite Nat.add_0_r in R; exact R).
    destruct r2 as [| | | | | | | |b2 rd| | |];
      try (apply R2Base; pose proof (tr_rd ns Hns nt bo tc _ 0 w p H) as R; rewrite Nat.add_0_r in R; exact R).
    destruct b2 as [| | | |st2| | | | | | |];
      try (apply R2Base; pose proof (tr_rd ns Hns nt bo tc _ 0 w p H) as R; rewrite Nat.add_0_r in R; exact R).
    destruct st2;
      try (apply R2Base; pose proof (tr_rd ns Hns nt bo tc _ 0 w p H) as R; rewrite Nat.add_0_r in R; exact R).
    cbn [rd2_okb] in H. apply andb_prop in H as [H Hrd]. apply andb_prop in H as [Hp Hwr].
    rewrite !tr_seq, <- !app_assoc.
    apply R2Reuse.
    + exact (tr_rd2 p1 w (p ++ [0]) Hp).
    + exact (tr_wrb _ w _ Hwr).
    + match goal with
      | |- forallb _ (tr _ ?q _) = true =>
          pose proof (tr_rd ns Hns nt bo tc rd 0 w q Hrd) as R; rewrite Nat.add_0_r in R; exact R
      end.
Qed.

Lemma tw_tile : forall t p, tw_okb ns nt t = true ->
  exists ft, fwv_tile_ok ns (nt + 0) M ft /\ fst (sbt p 0 (tw_sblock ns t)) = fwv_tile_acts ns (nt + 0) ft.
Proof.
  intros t p H. unfold tw_okb in H.
  apply andb_prop in H as [H Hep]. apply andb_prop in H as [H Hr2]. apply andb_prop in H as [H Hwrp].
  apply andb_prop in H as [H Hr1]. apply andb_prop in H as [H Hg].
  apply andb_prop in H as [Hlen Hpro]. apply Nat.eqb_eq in Hlen. apply Nat.eqb_eq in Hwrp.
  rewrite <- Hlen in Hpro.
  unfold tw_sblock. rewrite sbt_seq, sbt_at. cbn [fst snd]. rewrite sbt_seq, sbt_seg, sbt_at. cbn [fst snd].
  destruct (head_trace ns Hns nt bo tc (tw_pro t) 0 0 (p ++ [0]) AsyncSkip Hpro) as (f & p' & Hf & Eh).
  rewrite Eh, tr_skip, app_nil_r. rewrite Hlen in Hf |- *. rewrite Nat.max_0_r, Nat.sub_0_r.
  set (np := tc ((p ++ [1]) ++ [0])).
  exists (mk_fwv_tile [] (fun st => if Nat.ltb st (ns - 1) then f st else zgrp ns st) np
            (fun w => if Nat.ltb w np then tr w ((((p ++ [1]) ++ [0]) ++ [w]) ++ [0]) (tw_g t) else zgrp ns (w + ns - 1))
            (fun w => if Nat.ltb w np then tr w ((((p ++ [1]) ++ [0]) ++ [w]) ++ [1; 1; 1; 0]) (tw_r1 t) else [])
            (vv_warps (tw_vote t))
            (fun w => if Nat.ltb w np then tr w (((((p ++ [1]) ++ [0]) ++ [w]) ++ [1; 1; 1; 1; 0]) ++ [1; 1; 1]) (vv_tail (tw_vote t)) else [])
            (tr np (((p ++ [1]) ++ [1]) ++ [1; 0]) (tw_ep t))).
  split.
  - unfold fwv_tile_ok. cbn [fw_pre fw_pro fw_np fw_g fw_r1 fw_warps fw_r2 fw_ep].
    split; [reflexivity|]. split.
    + intros st Hst. rewrite (proj2 (Nat.ltb_lt st (ns - 1)) Hst). exact (Hf st ltac:(lia)).
    + split; [lia|]. split; [lia|]. split.
      * intros w. cbv beta. destruct (Nat.ltb_spec w np) as [Hw|Hw].
        -- split; [replace (w + ns - 1) with (w + (ns - 1)) by lia; apply (tr_pro ns Hns nt bo tc (tw_g t) (ns - 1) w); exact Hg|].
           split.
           ++ pose proof (tr_rd ns Hns nt bo tc (tw_r1 t) 0 w ((((p ++ [1]) ++ [0]) ++ [w]) ++ [1; 1; 1; 0]) Hr1) as R. rewrite Nat.add_0_r in R. exact R.
           ++ exact (tr_rd2 (vv_tail (tw_vote t)) w _ Hr2).
        -- split; [right; exists []; split; reflexivity|split; [reflexivity|apply R2Base; reflexivity]].
      * exact (tr_sc ns nt bo tc (tw_ep t) np _ Hep).
  - unfold fwv_tile_acts. cbn [fw_pre fw_pro fw_np fw_g fw_r1 fw_warps fw_r2 fw_ep]. cbn [app].
    assert (Ep : flat_map (fun st => if Nat.ltb st (ns - 1) then f st else zgrp ns st) (seq 0 (ns - 1)) = flat_map f (seq 0 (ns - 1))).
    { apply flat_map_ext_in. intros i Hi. apply in_seq in Hi. rewrite (proj2 (Nat.ltb_lt i (ns - 1))) by lia. reflexivity. }
    rewrite Ep. f_equal. rewrite tail_tw. f_equal.
    rewrite flat_map_concat_map. f_equal. apply map_ext_in. intros w Hw. apply in_seq in Hw.
    unfold fwv_win_acts. cbn [fw_g fw_r1 fw_warps fw_r2]. rewrite (proj2 (Nat.ltb_lt w np)) by lia.
    rewrite body_tw. reflexivity.
Qed.

Theorem tk_trace_ring : forall ini iv lo up st tile,
  tk_okb ns nt (TkLoop ini iv lo up st tile) = true ->
  exists ini_a its, forallb is_sc ini_a = true /\ Forall fitem_ok its /\ fgens_ok 0 its /\
    tk_trace ns nt bo tc (TkLoop ini iv lo up st tile) = fring_items ns (nt + 0) ini_a its.
Proof.
  intros ini iv lo up st tile H. cbn [tk_okb tk_trace] in H |- *.
  rewrite <- !andb_assoc in H. apply andb_prop in H as [Hi Hrest].
  rewrite andb_assoc in Hrest.
  destruct (tk_items tile (tc [1]) 0 Hrest) as (its & Hits & Hg & E).
  exists (tr 0 [0] ini), its. split; [exact (tr_sc ns nt bo tc ini 0 [0] Hi)|].
  split; [exact Hits|split; [exact Hg|rewrite E; reflexivity]].
Qed.

(** The role of [nt] threads over the two rings and the vote bank ([2 * ns + 1] slots). *)
Theorem tk_one_role : layout_okb 1 (fun _ => nt) = true -> forall k, tk_okb ns nt k = true ->
  bridge_safe (ring_st0g (S (2 * ns)) nt) (solo (tk_trace ns nt bo tc k)) /\ thread_settled (tk_trace ns nt bo tc k).
Proof.
  intros HT k H.
  assert (HT' : layout_okb 1 (fun _ => nt + 0) = true) by (rewrite Nat.add_0_r; exact HT).
  replace (ring_st0g (S (2 * ns)) nt) with (ring_st0g (S (2 * ns)) (nt + 0)) by (rewrite Nat.add_0_r; reflexivity).
  destruct k as [ini iv lo up st tile|ini cond wv]; cbn [tk_okb tk_trace] in H |- *.
  - rewrite <- !andb_assoc in H. apply andb_prop in H as [Hi Hrest].
    rewrite andb_assoc in Hrest.
    destruct (tk_items tile (tc [1]) 0 Hrest) as (its & Hits & Hg & E).
    rewrite E.
    exact (fring_items_one_role ns Hns (nt + 0) M HT' ltac:(lia) (tr 0 [0] ini) its (tr_sc ns nt bo tc ini 0 [0] Hi) Hits Hg).
  - apply andb_prop in H as [Hi Hwv].
    destruct (bo [1]).
    + destruct (tw_tile wv [1; 0] Hwv) as (ft & Hft & Eft). rewrite Eft.
      exact (fwv_prog_one_role ns Hns (nt + 0) M HT' ltac:(lia) (tr 0 [0] ini) ft (tr_sc ns nt bo tc ini 0 [0] Hi) Hft).
    + change (tr 0 [0] ini ++ []) with (fring_items ns (nt + 0) (tr 0 [0] ini) []).
      exact (fring_items_one_role ns Hns (nt + 0) M HT' ltac:(lia) (tr 0 [0] ini) [] (tr_sc ns nt bo tc ini 0 [0] Hi) (Forall_nil _) I).
Qed.
End Trace.

(** ** The kernel as one statement, for the checks of the printer extension *)
Definition ts_body (ns : nat) (t : ttile_s) : async_mlir_stmt :=
  match ts_vote t with None => sb_prog (ts_sblock ns t) | Some _ => AsyncSeq (sb_prog (ts_sblock ns t)) (ts_post t) end.

Definition tk_prog (ns : nat) (k : tkernel) : async_mlir_stmt :=
  match k with
  | TkLoop ini iv _ up _ tile => AsyncSeq ini (AsyncFor iv "%c0"%string up "%c1"%string [] (ts_body ns tile))
  | TkSingleVote ini cond wv => AsyncSeq ini (AsyncBranchIf cond (sb_prog (tw_sblock ns wv)) None)
  end.

Definition tk_gate (ns nt : nat) (rs : ring_spec) (uc : list string)
    (sig : list (string * string)) (plan : smem_plan) (k : tkernel) : bool :=
  tk_okb ns nt k && layout_okb 1 (fun _ => nt) && vk_ext_okb rs (fun _ => nt) uc sig plan (tk_prog ns k).

Theorem tk_gate_one_role : forall ns nt rs uc sig plan k, 0 < ns -> tk_gate ns nt rs uc sig plan k = true ->
  forall bo tc, bridge_safe (ring_st0g (S (2 * ns)) nt) (solo (tk_trace ns nt bo tc k)) /\ thread_settled (tk_trace ns nt bo tc k).
Proof.
  intros ns nt rs uc sig plan k Hns H bo tc. apply andb_prop in H as [H _]. apply andb_prop in H as [H HT].
  exact (tk_one_role ns Hns nt bo tc HT k H).
Qed.

(** ** The printed kernel *)
Section TkPrint.
Local Open Scope string_scope.
Variable h : async_print_hook.
Variable ns : nat.

Definition print_tk (ind : string) (k : tkernel) : string :=
  match k with
  | TkLoop ini iv lo up st tile =>
      print_async_mlir_stmt_with h None ind ini ++
      ind ++ "scf.for " ++ iv ++ " = " ++ lo ++ " to " ++ up ++ " step " ++ st ++ " {" ++ nvvm_newline ++
      fst (print_sb h (ind ++ "  ") "%c0" (ts_sblock ns tile)) ++
      match ts_vote tile with None => "" | Some _ => print_at h (ind ++ "  ") "%c0" (ts_post tile) end ++
      ind ++ "}" ++ nvvm_newline
  | TkSingleVote ini cond wv =>
      print_async_mlir_stmt_with h None ind ini ++
      ind ++ "scf.if " ++ cond ++ " {" ++ nvvm_newline ++
      fst (print_sb h (ind ++ "  ") "%c0" (tw_sblock ns wv)) ++
      ind ++ "}" ++ nvvm_newline
  end.

(** The tile prints its register work and prologue at [%c0], its window loop from [%c0] to [max(ub, %c0)], and its
    tail at that bound. *)
Theorem print_tk_tile : forall ind ini iv lo up st tile,
  print_tk ind (TkLoop ini iv lo up st tile) =
  print_async_mlir_stmt_with h None ind ini ++
  ind ++ "scf.for " ++ iv ++ " = " ++ lo ++ " to " ++ up ++ " step " ++ st ++ " {" ++ nvvm_newline ++
  (print_at h (ind ++ "  ") "%c0" (ts_pre tile) ++
   (print_at h (ind ++ "  ") "%c0" (fold_right AsyncSeq AsyncSkip (tt_pro (ts_ring tile))) ++
    (print_seg h (ind ++ "  ") "%c0" (tt_iv (ts_ring tile)) (tt_ub (ts_ring tile)) (tt_args (ts_ring tile))
       (tt_body ns (ts_ring tile)) ++
     print_at h (ind ++ "  ") (seg_ub (tt_iv (ts_ring tile))) (tt_tail (ts_ring tile)))) ++
   match ts_vote tile with None => "" | Some _ => print_at h (ind ++ "  ") "%c0" (ts_post tile) end) ++
  ind ++ "}" ++ nvvm_newline.
Proof. intros. unfold print_tk, ts_sblock, tt_sblock. cbn [print_sb fst snd]. rewrite !nvvm_append_assoc. reflexivity. Qed.
End TkPrint.
