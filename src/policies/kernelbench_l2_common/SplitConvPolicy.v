From Kcert.Analyses.numerics Require Import SplitTf32ConvVirtual.
(** Exact-real convolution bound for the checked three-component tile.
    The existing split-GEMM envelope is applied to virtual operands; their
    equality with the original convolution terms is proved below. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Bool.Bool Arith.PeanoNat Lia Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.numerics Require Import FloatingUnits FlocqBridge FloatingExpInput PolicyOperations PolicySums.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction OrderedTileGemm SplitTf32Gemm SplitTf32Conv.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput Tf32MmaChain.
From Kcert.Analyses.tf32conv Require Import Tf32ConvShape Tf32ConvDischarge.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output.
From Kcert.Analyses.numerics Require Import SplitTf32Policy Tf32SourceChain Tf32ConvExact SplitTf32ConvNumerics.
From Kcert.Policies.kernelbench_split_tf32 Require Import NumericalPolicy.
Import ListNotations.
Open Scope R_scope.

Lemma l2t3_unpadded_inside : forall s p k,tg_shape_validb s=true ->
  tg_pad_d s=0%nat -> tg_pad_h s=0%nat -> tg_pad_w s=0%nat ->
  (p<tg_out_plane s)%nat -> (k<tg_terms s)%nat -> tg_insideb s p k=true.
Proof.
  intros s p k Shape Pd Ph Pw P K.
  destruct (tg_spread_bounds s (tg_shape_validb_facts s Shape) p k P K) as [D [H W]].
  rewrite Pd in D;rewrite Ph in H;rewrite Pw in W;cbn in D,H,W.
  unfold tg_insideb,tg_axis_inb;rewrite Pd,Ph,Pw;cbn.
  repeat rewrite Bool.andb_true_iff;repeat split;apply Nat.ltb_lt;lia.
Qed.

Lemma l2t3_virtual_exact : forall s g w x tile m n,
  tg_shape_validb s=true -> t3_geometryb g=true ->
  tg_pad_d s=0%nat -> tg_pad_h s=0%nat -> tg_pad_w s=0%nat ->
  (n<tg_slots g)%nat -> tg_slot_activeb s g tile n=true ->
  (tg_slot_position s g tile n<tg_out_plane s)%nat ->
  sg_exact (t3_gemm_shape s g) (t3_virtual_weights s w) (t3_virtual_inputs s g x tile) (tg_terms s) m n=
    tg_exact s w x (tg_tile_batch s g tile) m (tg_slot_position s g tile n).
Proof.
  intros s g w x tile m n Shape Geometry Pd Ph Pw N Active P.
  unfold sg_exact,sg_x,sg_y,tg_exact;apply policy_sum_ext;intros k K.
  rewrite (t3_virtual_weight_at s g w m k (tg_terms_positive s (tg_shape_validb_facts s Shape)) K).
  rewrite (t3_virtual_input_at s g x tile m n k (t3_slots_positive g Geometry) N Active).
  rewrite (l2t3_unpadded_inside s _ k Shape Pd Ph Pw P K);reflexivity.
Qed.
Lemma l2t3_virtual_mass : forall s g w x tile m n,
  tg_shape_validb s=true -> t3_geometryb g=true ->
  tg_pad_d s=0%nat -> tg_pad_h s=0%nat -> tg_pad_w s=0%nat ->
  (n<tg_slots g)%nat -> tg_slot_activeb s g tile n=true ->
  (tg_slot_position s g tile n<tg_out_plane s)%nat ->
  stp_abs (t3_gemm_shape s g) (t3_virtual_weights s w) (t3_virtual_inputs s g x tile) (tg_terms s) m n=
    tg_magnitude s w x (tg_tile_batch s g tile) m (tg_slot_position s g tile n).
Proof.
  intros s g w x tile m n Shape Geometry Pd Ph Pw N Active P.
  unfold stp_abs,sg_x,sg_y,tg_magnitude;apply policy_sum_ext;intros k K.
  rewrite (t3_virtual_weight_at s g w m k (tg_terms_positive s (tg_shape_validb_facts s Shape)) K).
  rewrite (t3_virtual_input_at s g x tile m n k (t3_slots_positive g Geometry) N Active).
  rewrite (l2t3_unpadded_inside s _ k Shape Pd Ph Pw P K),Rabs_mult;reflexivity.
Qed.

Theorem l2t3_published_exact : forall s g w x tile m n word,
  tg_shape_validb s=true -> t3_geometryb g=true ->
  tg_pad_d s=0%nat -> tg_pad_h s=0%nat -> tg_pad_w s=0%nat ->
  tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
  (tg_terms s<=sg_kact_limit)%nat ->
  (n<tg_slots g)%nat -> tg_slot_activeb s g tile n=true ->
  (tg_slot_position s g tile n<tg_out_plane s)%nat ->
  t3_native_related s g w x tile m n word ->
  policy_finite word /\
  Rabs (fp32_word_real word-tg_exact s w x (tg_tile_batch s g tile) m (tg_slot_position s g tile n))<=
    stp_alpha (tg_terms s)*tg_magnitude s w x (tg_tile_batch s g tile) m (tg_slot_position s g tile n)+stp_beta (tg_terms s).
Proof.
  intros s g w x tile m n word Shape Geometry Pd Ph Pw WV XV WS XS Limit N Active P [units [Units Native]].
  assert (Premises:sg_policy_premises (t3_gemm_shape s g) (t3_virtual_weights s w)
    (t3_virtual_inputs s g x tile) (tg_terms s) m n).
  { refine (conj eq_refl (conj (t3_virtual_weights_valid s w WV)
      (conj (t3_virtual_inputs_valid s g x tile XV) (conj _ Limit)))).
    intros k K;split;[apply t3_virtual_weights_small|apply t3_virtual_inputs_small];assumption. }
  unfold t3_native_budget,t3_norm,t3_ideal in Native.
  pose proof (sg_word_policy _ _ _ _ _ _ Premises word units _ Units Native) as Error.
  pose proof (stp_tc_budget_real (sg_instructions (tg_terms s)*10)
    (sg_norm (t3_gemm_shape s g) (t3_virtual_weights s w) (t3_virtual_inputs s g x tile) (tg_terms s) m n)) as Budget.
  pose proof (stp_closed_envelope _ _ _ _ _ _ Premises) as Closed.
  unfold stp_allowances in Closed.
  rewrite (l2t3_virtual_exact s g w x tile m n Shape Geometry Pd Ph Pw N Active P) in Error.
  rewrite (l2t3_virtual_mass s g w x tile m n Shape Geometry Pd Ph Pw N Active P) in Closed.
  split;[split;[exact (finite_units_valid _ _ _ Units)|exact (proj1 (fp32_units_real _ _ Units))]|lra].
Qed.
