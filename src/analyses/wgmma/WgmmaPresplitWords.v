(** * The pre-split expanded words (#798, part B2).
    The source chain of the pre-split GEMM source ([gps_chain],
    spec/machine/PresplitTf32Gemm.v) is the expanded source chain
    [wx_source_value] of spec/machine/WgmmaExpandedTf32Contraction.v at the
    pre-split expanded words [wps_xa], [wps_xb], for any machine depth
    [pad + kact] ([wps_source_value_chain]): the [pad] leading terms are [+0]
    words, and three FMAs of [rna(+0)] words keep a [+0] carry. So a pre-split
    kernel whose machine is the expanded machine at these words has the output
    relation [wx_run_related] (analyses/numerics/WgmmaSplitNumerics.v)
    against the source chain, with the padding premise [wps_pad_words] and
    the validity premises [wps_xa_valid], [wps_xb_valid].

    [gps_step_split]: over the split words of a raw word ([gt_split_hi],
    [gt_split_lo]) the pre-split step is the split step [gt_split_step]:
    [rna] is idempotent on both. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import OrderedTileGemm WgmmaTf32Contraction WgmmaSplitTf32Contraction WgmmaExpandedTf32Contraction
 PresplitTf32Gemm.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceIteration.
From Kcert.Analyses.wgmma Require Import WgmmaGemmPlan.
Import ListNotations.
Open Scope nat_scope.

(** The leading terms of the expanded words are [+0]. *)
Theorem wps_pad_words : forall s A B pad p row col k,k<pad -> wps_xa s A pad p row k=0%Z /\ wps_xb s B pad p col k=0%Z.
Proof.
  intros s A B pad p row col k K;unfold wps_xa,wps_xb.
  assert (L:Nat.ltb k pad=true) by (apply Nat.ltb_lt;exact K);rewrite L;split;reflexivity.
Qed.
(** The expanded words are valid FP32 words when the workspace words are. *)
Theorem wps_xa_valid : forall s A pad,tc_words_valid A -> forall p row k,floating_raw_valid Binary32 (wps_xa s A pad p row k).
Proof.
  intros s A pad Valid p row k;unfold wps_xa;destruct (Nat.ltb k pad);[unfold floating_raw_valid;cbn;lia|apply Valid].
Qed.
Theorem wps_xb_valid : forall s B pad,tc_words_valid B -> forall p col k,floating_raw_valid Binary32 (wps_xb s B pad p col k).
Proof.
  intros s B pad Valid p col k;unfold wps_xb;destruct (Nat.ltb k pad);[unfold floating_raw_valid;cbn;lia|apply Valid].
Qed.

Lemma wps_padding_step : forall acc,acc=0%Z ->
  gt_fma_word (tf32_rna_word 0) (tf32_rna_word 0)
    (gt_fma_word (tf32_rna_word 0) (tf32_rna_word 0) (gt_fma_word (tf32_rna_word 0) (tf32_rna_word 0) acc))=0%Z.
Proof. intros acc ->;vm_compute;reflexivity. Qed.

(** The expanded source chain at the pre-split words is the source chain. *)
Theorem wps_source_value_chain : forall s xs A B pad kact row col,wg_depth xs=pad+kact ->
  wx_source_value xs (wps_xa s A pad) (wps_xb s B pad) row col=gps_chain s A B kact row col.
Proof.
  intros s xs A B pad kact row col Depth.
  unfold wx_source_value,gps_chain;rewrite Depth.
  replace (seq 0 (pad+kact)) with (seq 0 pad++seq pad kact) by (rewrite <-seq_app;reflexivity).
  rewrite fold_left_app,wgg_fold_zero.
  2:{ intros k Hk;apply in_seq in Hk;unfold wx_source_step.
      destruct (wps_pad_words s A B pad 0 row col k ltac:(lia)) as [A0 B0];
      destruct (wps_pad_words s A B pad 1 row col k ltac:(lia)) as [A1 B1];
      destruct (wps_pad_words s A B pad 2 row col k ltac:(lia)) as [A2 B2].
      rewrite A0,B0,A1,B1,A2,B2;exact (wps_padding_step 0%Z eq_refl). }
  rewrite wgg_fold_shift;apply wgg_fold_ext;intros acc j Hj;apply in_seq in Hj.
  unfold wx_source_step,wps_xa,wps_xb.
  assert (Ge:Nat.ltb (pad+j) pad=false) by (apply Nat.ltb_ge;lia);rewrite Ge.
  replace (pad+j-pad) with j by lia;cbn [Nat.eqb Nat.add].
  unfold gps_step;reflexivity.
Qed.

(** Over the split words of raw words, the pre-split step is the split step. *)
Theorem gps_step_split : forall a b acc,floating_raw_valid Binary32 a -> floating_raw_valid Binary32 b ->
  gps_step (gt_split_hi a) (gt_split_lo a) (gt_split_hi b) (gt_split_lo b) acc=gt_split_step a b acc.
Proof.
  intros a b acc Va Vb;unfold gps_step,gt_split_step,gt_split_hi,gt_split_lo.
  rewrite !tf32_rna_word_idempotent by (first [exact Va|exact Vb|apply gm_binary_word_valid]);reflexivity.
Qed.
