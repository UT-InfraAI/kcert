(** The virtual GEMM of a three-component direct-convolution tile.
    All functions below describe existing caller words; no new allocation or
    memory alias is introduced. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction OrderedTileGemm SplitTf32Gemm SplitTf32Conv.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput Tf32MmaLayout.
From Kcert.Analyses.tf32conv Require Import Tf32ConvShape Tf32ConvOutput Tf32ConvDischarge.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output.
From Kcert.Analyses.numerics Require Import SplitTf32Words.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOperands.
Import ListNotations.
Open Scope nat_scope.

Lemma t3_virtual_shape_valid : forall s g,sg_shape_validb (t3_gemm_shape s g)=true.
Proof. reflexivity. Qed.
Lemma t3_virtual_tile_valid : forall s g,t3_geometryb g=true ->
  sg_tile_validb (t3_gemm_shape s g) (t3_gemm_tile g)=true.
Proof.
  intros s [mb slots cols high] Geometry;unfold t3_geometryb in Geometry;cbn in Geometry.
  apply Bool.andb_true_iff in Geometry as [_ Slots].
  apply Bool.orb_true_iff in Slots as [Slots|Slots];apply Nat.eqb_eq in Slots;subst slots;reflexivity.
Qed.
Lemma t3_virtual_bases : forall s g,
  gt_row_base (t3_gemm_shape s g) (t3_gemm_tile g) 0=0 /\
  gt_col_base (t3_gemm_shape s g) (t3_gemm_tile g) 0=0.
Proof.
  intros;unfold gt_row_base,gt_col_base,t3_gemm_shape,t3_gemm_tile;cbn.
  rewrite Nat.sub_diag;split;apply Nat.min_0_r.
Qed.

Lemma t3_virtual_weight_at : forall s g w m k,0<tg_terms s -> k<tg_terms s ->
  t3_virtual_weights s w (gt_a_index (t3_gemm_shape s g) m k)=w (tg_weight_index s m k).
Proof.
  intros s g w m k Terms K.
  unfold t3_virtual_weights,gt_a_index,t3_gemm_shape,gt_row_major;cbn.
  rewrite (tc_div_eq (m*tg_terms s+k) (tg_terms s) m k) by lia.
  rewrite (tc_mod_eq (m*tg_terms s+k) (tg_terms s) m k) by lia;reflexivity.
Qed.
Lemma t3_virtual_input_at : forall s g x tile m n k,0<tg_slots g -> n<tg_slots g ->
  tg_slot_activeb s g tile n=true ->
  t3_virtual_inputs s g x tile (gt_b_index (t3_gemm_shape s g) m k n)=
  x (tg_input_index s (tg_tile_batch s g tile) (tg_slot_position s g tile n) k).
Proof.
  intros s g x tile m n k Slots N Active.
  unfold t3_virtual_inputs,gt_b_index,t3_gemm_shape,gt_row_major;cbn.
  rewrite (tc_mod_eq (k*tg_slots g+n) (tg_slots g) k n) by lia.
  rewrite (tc_div_eq (k*tg_slots g+n) (tg_slots g) k n) by lia;rewrite Active;reflexivity.
Qed.
Lemma t3_virtual_weights_valid : forall s w,tc_words_valid w -> tc_words_valid (t3_virtual_weights s w).
Proof. intros s w Valid index;apply Valid. Qed.
Lemma t3_virtual_inputs_valid : forall s g x tile,tc_words_valid x -> tc_words_valid (t3_virtual_inputs s g x tile).
Proof.
  intros s g x tile Valid index;unfold t3_virtual_inputs.
  destruct (tg_slot_activeb _ _ _ _);[apply Valid|unfold floating_raw_valid;cbn;lia].
Qed.

(** A split-normal word that passes the guard splits into zero-or-normal words. *)
Lemma sg_split_ok_of_normal : forall words,tc_words_valid words -> sw_words_split_normal words -> sg_words_split_ok words.
Proof.
  intros words Valid Split i Small;split.
  - exact (tc_raw_normal_rounded _ (Valid i) (split_normal_premise_normal _ (Split i))).
  - exact (sw_lo_normal _ (Valid i) Small (Split i)).
Qed.
Lemma t3_virtual_weights_split : forall s w,sw_words_split_normal w -> sw_words_split_normal (t3_virtual_weights s w).
Proof. intros s w Split index;apply Split. Qed.
Lemma t3_virtual_inputs_split : forall s g x tile,sw_words_split_normal x -> sw_words_split_normal (t3_virtual_inputs s g x tile).
Proof.
  intros s g x tile Split index;unfold t3_virtual_inputs.
  destruct (tg_slot_activeb _ _ _ _);[apply Split|reflexivity].
Qed.

(** The residual of a finite small word is exactly representable and small.
    This uses the existing split-word theorem with its existing reviewed
    numerical foundations; no new assumption is introduced. *)
Lemma t3_small_split : forall word,floating_raw_valid Binary32 word -> tc_smallb word=true -> sg_smallb word=true.
Proof.
  intros word Valid Small;unfold sg_smallb;rewrite Small;cbn.
  exact (proj2 (proj2 (sw_difference_exact word Valid Small))).
Qed.
Lemma t3_virtual_weights_small : forall s w,tc_words_valid w -> tc_words_small w ->
  forall index,sg_smallb (t3_virtual_weights s w index)=true.
Proof. intros s w Valid Small index;apply t3_small_split;[apply Valid|apply Small]. Qed.
Lemma t3_virtual_inputs_small : forall s g x tile,tc_words_valid x -> tc_words_small x ->
  forall index,sg_smallb (t3_virtual_inputs s g x tile index)=true.
Proof.
  intros s g x tile Valid Small index;unfold t3_virtual_inputs.
  destruct (tg_slot_activeb _ _ _ _);[apply t3_small_split;[apply Valid|apply Small]|vm_compute;reflexivity].
Qed.

Lemma t3_slots_positive : forall g,t3_geometryb g=true -> 0<tg_slots g.
Proof.
  intros g Geometry;unfold t3_geometryb in Geometry.
  apply Bool.andb_true_iff in Geometry as [_ Slots].
  apply Bool.orb_true_iff in Slots as [Slots|Slots];apply Nat.eqb_eq in Slots;lia.
Qed.
Lemma t3_virtual_guard : forall s g w x tile,
  tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
  sg_guardb (t3_gemm_shape s g) (t3_gemm_tile g)
    (t3_virtual_weights s w) (t3_virtual_inputs s g x tile) (tg_terms s) 0=true.
Proof.
  intros s g w x tile WV XV WS XS;unfold sg_guardb;apply Bool.andb_true_iff;split.
  - apply forallb_forall;intros rho _;apply forallb_forall;intros k _.
    apply t3_virtual_weights_small;assumption.
  - apply forallb_forall;intros gam _;apply forallb_forall;intros k _.
    apply t3_virtual_inputs_small;assumption.
Qed.
