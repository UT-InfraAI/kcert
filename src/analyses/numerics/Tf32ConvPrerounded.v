(** * Composition of the pre-rounding stage with the convolution (design G2).
    The pre-rounding stage writes the workspaces [W' = rna(W)] (weights, [OC*K] words) and [X' = rna(X)]
    (inputs, [NB*IC*PLANE] words for [NB] batches), each followed by its flag word. The convolution stage
    reads the workspaces. Its declared source chain over the workspace words, and its output budget, are
    the source chain and the budget over the caller's words: every term the chain reads rounds its words
    with tf32-rna/v1, which is idempotent on binary32 words (Tf32Numerics.tf32_rna_word_idempotent), and
    every word a term reads lies inside the written data (never at a flag word). So a word published within
    [tg_output_budget] of the chain over the workspaces ([tg_stage_relation] of the pre-rounded stage) is
    within the same budget of the chain over the caller's words ([tp_workspace_output_related]).

    That the stage writes [rna] of the caller's words ([tp_written]) is a premise here, like
    [PresplitStage.presplit_written]: it is checked word for word natively
    (bench/problems/kernelbench_conv_standard/tf32_prerounded.py), not proved. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaTerms Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvShape Tf32ConvOutput.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics.
Import ListNotations.
Open Scope nat_scope.

(** The workspace [V] holds [rna] of the caller's words [U] on its first [n] words. *)
Definition tp_written (n:nat) (U V:nat->Z) := forall i,i<n -> V i=tf32_rna_word (U i).

Lemma tp_fold_left_ext_in : forall (f g:Z->nat->Z) l a,(forall acc k,In k l -> f acc k=g acc k) ->
  fold_left f l a=fold_left g l a.
Proof.
  intros f g l;induction l as [|k l IH];intros a Same;cbn;[reflexivity|].
  rewrite Same by (left;reflexivity);apply IH;intros;apply Same;right;assumption.
Qed.

(** The lemmas below take the shape [s], the caller's words [W] (weights) and [X] (inputs) of [batches]
    batches, and the workspaces [W'] and [X'] that the pre-rounding stage writes from them. *)
Lemma tp_weight_round : forall s W W',tg_shape_validb s=true -> tc_words_valid W ->
  tp_written (tg_out_channels s*tg_terms s) W W' ->
  forall oc k,oc<tg_out_channels s -> k<tg_terms s ->
  tf32_rna_word (W' (tg_weight_index s oc k))=tf32_rna_word (W (tg_weight_index s oc k)).
Proof.
  intros s W W' ShapeValid WeightsValid WrittenW oc k Oc K.
  pose proof (tg_shape_validb_facts s ShapeValid) as Shape.
  rewrite WrittenW by (apply (tg_weight_index_bound s Shape);assumption).
  apply tf32_rna_word_idempotent,WeightsValid.
Qed.
Lemma tp_input_round : forall s X X' batches,tg_shape_validb s=true -> tc_words_valid X ->
  tp_written (batches*(tg_in_channels s*tg_plane s)) X X' ->
  forall b p k,b<batches -> k<tg_terms s -> tg_insideb s p k=true ->
  tf32_rna_word (X' (tg_input_index s b p k))=tf32_rna_word (X (tg_input_index s b p k)).
Proof.
  intros s X X' batches ShapeValid InputsValid WrittenX b p k B K Inside.
  pose proof (tg_shape_validb_facts s ShapeValid) as Shape.
  assert (Bound:tg_input_index s b p k<batches*(tg_in_channels s*tg_plane s)).
  { rewrite (tg_input_index_batch s Shape).
    pose proof (tg_input_index_bound s Shape p k K Inside).
    assert ((b+1)*(tg_in_channels s*tg_plane s)<=batches*(tg_in_channels s*tg_plane s)) by (apply Nat.mul_le_mono_r;lia).
    nia. }
  rewrite WrittenX by exact Bound;apply tf32_rna_word_idempotent,InputsValid.
Qed.

(** The declared source chain over the workspaces is the chain over the caller's words. *)
Theorem tp_workspace_source_chain : forall s W X W' X' batches,tg_shape_validb s=true -> tc_words_valid W -> tc_words_valid X ->
  tp_written (tg_out_channels s*tg_terms s) W W' -> tp_written (batches*(tg_in_channels s*tg_plane s)) X X' ->
  forall b oc p,b<batches -> oc<tg_out_channels s ->
  tg_source_chain s W' X' b oc p=tg_source_chain s W X b oc p.
Proof.
  intros s W X W' X' batches ShapeValid WeightsValid InputsValid WrittenW WrittenX b oc p B Oc;unfold tg_source_chain;apply tp_fold_left_ext_in;intros acc k Member.
  apply in_seq in Member;unfold tg_source_step.
  destruct (tg_insideb s p k) eqn:Inside;[|reflexivity].
  rewrite (tp_weight_round s W W'),(tp_input_round s X X' batches) by (try assumption;lia);reflexivity.
Qed.
Lemma tp_workspace_norm : forall s W X W' X' batches,tg_shape_validb s=true -> tc_words_valid W -> tc_words_valid X ->
  tp_written (tg_out_channels s*tg_terms s) W W' -> tp_written (batches*(tg_in_channels s*tg_plane s)) X X' ->
  forall b oc p,b<batches -> oc<tg_out_channels s ->
  tg_norm s W' X' b oc p=tg_norm s W X b oc p.
Proof.
  intros s W X W' X' batches ShapeValid WeightsValid InputsValid WrittenW WrittenX b oc p B Oc;unfold tg_norm;apply zsum_ext;intros k K.
  unfold tg_term_units,tg_weight_word,tg_input_word.
  destruct (tg_insideb s p k) eqn:Inside;[|reflexivity].
  rewrite (tp_weight_round s W W'),(tp_input_round s X X' batches) by (try assumption;lia);reflexivity.
Qed.
(** The output budget over the workspaces is the budget over the caller's words. *)
Theorem tp_workspace_budget_at : forall s W X W' X' batches,tg_shape_validb s=true -> tc_words_valid W -> tc_words_valid X ->
  tp_written (tg_out_channels s*tg_terms s) W W' -> tp_written (batches*(tg_in_channels s*tg_plane s)) X X' ->
  forall params b oc p,b<batches -> oc<tg_out_channels s ->
  tg_output_budget_at params s W' X' b oc p=tg_output_budget_at params s W X b oc p.
Proof.
  intros s W X W' X' batches ShapeValid WeightsValid InputsValid WrittenW WrittenX params b oc p B Oc;unfold tg_output_budget_at.
  rewrite (tp_workspace_norm s W X W' X' batches) by assumption;reflexivity.
Qed.
Theorem tp_workspace_output_related_at : forall s W X W' X' batches,tg_shape_validb s=true -> tc_words_valid W -> tc_words_valid X ->
  tp_written (tg_out_channels s*tg_terms s) W W' -> tp_written (batches*(tg_in_channels s*tg_plane s)) X X' ->
  forall params b oc p v,b<batches -> oc<tg_out_channels s ->
  tc_output_related (tg_output_budget_at params s W' X' b oc p) (tg_source_chain s W' X' b oc p) v ->
  tc_output_related (tg_output_budget_at params s W X b oc p) (tg_source_chain s W X b oc p) v.
Proof.
  intros s W X W' X' batches ShapeValid WeightsValid InputsValid WrittenW WrittenX params b oc p v B Oc.
  rewrite (tp_workspace_budget_at s W X W' X' batches),(tp_workspace_source_chain s W X W' X' batches) by assumption.
  exact (fun H=>H).
Qed.
Theorem tp_workspace_output_related : forall s W X W' X' batches,tg_shape_validb s=true -> tc_words_valid W -> tc_words_valid X ->
  tp_written (tg_out_channels s*tg_terms s) W W' -> tp_written (batches*(tg_in_channels s*tg_plane s)) X X' ->
  forall b oc p v,b<batches -> oc<tg_out_channels s ->
  tc_output_related (tg_output_budget s W' X' b oc p) (tg_source_chain s W' X' b oc p) v ->
  tc_output_related (tg_output_budget s W X b oc p) (tg_source_chain s W X b oc p) v.
Proof.
  intros s W X W' X' batches ShapeValid WeightsValid InputsValid WrittenW WrittenX b oc p v B Oc;rewrite !tg_output_budget_profile.
  apply (tp_workspace_output_related_at s W X W' X' batches);assumption.
Qed.
(** The declared source value (with the bias epilogue) over the workspaces is the value over the caller's words. *)
Theorem tp_workspace_source_value : forall s W X W' X' batches,tg_shape_validb s=true -> tc_words_valid W -> tc_words_valid X ->
  tp_written (tg_out_channels s*tg_terms s) W W' -> tp_written (batches*(tg_in_channels s*tg_plane s)) X X' ->
  forall e b oc p,b<batches -> oc<tg_out_channels s ->
  tg_source_value s W' X' e b oc p=tg_source_value s W X e b oc p.
Proof.
  intros s W X W' X' batches ShapeValid WeightsValid InputsValid WrittenW WrittenX e b oc p B Oc;unfold tg_source_value.
  rewrite (tp_workspace_source_chain s W X W' X' batches) by assumption;reflexivity.
Qed.

(** A pre-rounded workspace is flagged-ready: every written word is a tf32-rna/v1 fixed point
    ([tf32_rna_word] of a binary32 word is one), so the flag stage's premise reduces to the TF32 guard of
    the rounded words ([ValuePremise.flag_band_rounds_out] gives the band where it differs from the guard
    of the caller's words). *)
Theorem tp_written_fixed : forall n U V,tc_words_valid U -> tp_written n U V -> forall i,i<n -> tf32_rna_word (V i)=V i.
Proof. intros n U V Valid Written i I;rewrite Written by exact I;apply tf32_rna_word_idempotent,Valid. Qed.
