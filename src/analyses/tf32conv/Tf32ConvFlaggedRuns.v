(** * The flag-gated pre-rounded machine under its flagged premises (design G2).
    When both flag words of spec/machine/Tf32ConvFlagged.v are set and every word of the weight and input
    views is a tf32-rna/v1 fixed point below the guard limit (the flagged premise, spec/problem/ValuePremise.v),
    the fast path's operand words are the guarded machine's ([tf32_rna_word] is the identity on them) and the
    guarded machine's guard holds on every tile ([tg_guard_discharged]). So the flag-gated machine and the
    guarded machine of spec/machine/Tf32ConvContraction.v have the same tile values, the same steps and the
    same runs ([tf_run_iff]); with a flag clear they are the same by definition. Every theorem about runs of
    the guarded machine (finished runs exist, maximal runs are finished and publish words within
    [tg_output_budget] of the source chain) therefore holds for the flag-gated machine.

    [tf_premise_words] reads the flagged premise of a caller view as the hypothesis of these theorems:
    a view word at the flag index equal to [1.0] is the flag element loading as [1.0]. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome FloatingBits FloatingValue RuntimeBinding RuntimeMemory.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import LaunchContext Tf32MmaContraction Tf32ConvContraction Tf32ConvFlagged.
From Kcert.Spec.problem Require Import InputContract ValuePremise.
From Kcert.Analyses.tf32mma Require Import Tf32SourceIteration Tf32SourceValues.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
Import ListNotations.
Open Scope nat_scope.

(** Every word of [w] is a fixed point below the guard limit that is zero or normal. *)
Definition tf_words_flagged (w:nat->Z) := forall i,tf32_rna_word (w i)=w i /\ tc_smallb (w i)=true /\ mma_tf32_not_subnormalb (w i)=true.

Lemma tf_flag_word_same : tf_flag_word=tf32_flag_word.
Proof. reflexivity. Qed.

Section Flagged.
Variable native:mma_tf32_dot->Z->Prop.
Variable s:tg_shape.
Variable g:tg_geometry.
Variables rows grid:nat.
Variables w x e:nat->Z.
Variables nw nx:nat.
(** The premises, as the machine reads them: set flags give flagged words. *)
Hypothesis Flagged:tf_flaggedb w x nw nx=true -> tf_words_flagged w /\ tf_words_flagged x.

Lemma tf_a_word_fixed : tf_words_flagged w -> forall oc k,tf_a_word s w oc k=tg_a_word s w oc k.
Proof. intros W oc k;unfold tf_a_word,tg_a_word;destruct (_ && _);[symmetry;apply W|reflexivity]. Qed.
Lemma tf_b_word_fixed : tf_words_flagged x -> forall b p k,tf_b_word s x b p k=tg_b_word s x b p k.
Proof. intros X b p k;unfold tf_b_word,tg_b_word;destruct (_ && _);[symmetry;apply X|reflexivity]. Qed.
Lemma tf_step_input_fixed : tf_words_flagged w -> tf_words_flagged x ->
  forall tile m0 n0 st seed row col,tf_step_input s g w x tile m0 n0 st seed row col=tg_step_input s g w x tile m0 n0 st seed row col.
Proof.
  intros W X tile m0 n0 st seed row col;unfold tf_step_input,tg_step_input,ptx_mma_input;f_equal.
  - apply map_ext;intros c;unfold tf_a_register,tg_a_register;apply tf_a_word_fixed,W.
  - apply map_ext;intros k;unfold tf_b_register,tg_b_register;destruct (tg_slot_activeb _ _ _ _);[apply tf_b_word_fixed,X|reflexivity].
Qed.
Lemma tf_chain_fixed : tf_words_flagged w -> tf_words_flagged x ->
  forall tile m0 n0 row col steps seed final,
  tf_native_chain native s g w x tile m0 n0 row col steps seed final <-> tg_native_chain native s g w x tile m0 n0 row col steps seed final.
Proof.
  intros W X tile m0 n0 row col steps;induction steps as [|st rest IH];intros seed final;split;intros Chain.
  - inversion Chain;subst;constructor.
  - inversion Chain;subst;constructor.
  - inversion Chain as [|st' rest' seed' middle final' Step Rest];subst.
    econstructor;[rewrite <-tf_step_input_fixed by assumption;exact Step|apply IH;exact Rest].
  - inversion Chain as [|st' rest' seed' middle final' Step Rest];subst.
    econstructor;[rewrite tf_step_input_fixed by assumption;exact Step|apply IH;exact Rest].
Qed.

Theorem tf_tile_values_iff : forall t value,
  tf_tile_values native s g rows w x e nw nx t value <-> tg_tile_values native s g rows w x e t value.
Proof.
  intros t value;unfold tf_tile_values.
  destruct (tf_flaggedb w x nw nx) eqn:FlagSet;[|reflexivity].
  destruct (Flagged eq_refl) as [W X].
  assert (Guard:tg_guardb s g w x t=true) by (apply tg_guard_discharged;intros i;[apply W|apply X|apply W|apply X]).
  unfold tg_tile_values;rewrite Guard;split;intros Values m n M N A C R;
    destruct (Values m n M N A C R) as [chain [Chain Value]];exists chain;(split;[|exact Value]);
    [apply tf_chain_fixed|apply (tf_chain_fixed W X)];assumption.
Qed.
Theorem tf_step_iff : forall action state next,
  tf_step native s g rows grid w x e nw nx action state next <-> tg_step native s g rows grid w x e action state next.
Proof.
  intros action state next;split;intros Step;destruct Step as [bid state value B t Tile Values].
  - apply TgStep;[exact B|exact Tile|apply tf_tile_values_iff;exact Values].
  - apply TfStep;[exact B|exact Tile|apply tf_tile_values_iff;exact Values].
Qed.
Theorem tf_run_iff : forall actions state final,
  tf_run native s g rows grid w x e nw nx actions state final <-> tg_run native s g rows grid w x e actions state final.
Proof.
  intros actions;induction actions as [|action rest IH];intros state final;split;intros Run.
  - inversion Run;subst;constructor.
  - inversion Run;subst;constructor.
  - inversion Run as [|action' rest' state' middle final' Step Rest];subst.
    econstructor;[apply tf_step_iff;exact Step|apply IH;exact Rest].
  - inversion Run as [|action' rest' state' middle final' Step Rest];subst.
    econstructor;[apply tf_step_iff;exact Step|apply IH;exact Rest].
Qed.
End Flagged.

(** The flagged premise of a caller view, read on its words: a set flag (the word at the flag index is
    [1.0]) makes every word of the view a fixed point below the guard limit. A view word that does not load
    is [+0], which is such a word. *)
Theorem tf_premise_words : forall cfg context memory values premise view,
  flag_premise_valid Index64 cfg (execution_access_context context) memory values premise ->
  argument_view values (flag_argument premise)=Some view -> (0<=flag_index premise)%Z ->
  let words:=tc_view_words cfg context memory view in
  Z.eqb (words (Z.to_nat (flag_index premise))) tf_flag_word=true -> tf_words_flagged words.
Proof.
  intros cfg context memory values premise view [other [Other Valid]] View Index words Flag i.
  rewrite View in Other;injection Other as <-.
  assert (FlagSet:premise_word Index64 cfg (execution_access_context context) memory view (flag_index premise)=Some tf32_flag_word).
  { apply Z.eqb_eq in Flag;unfold words,tc_view_words in Flag;rewrite tc_load_word_premise,Z2Nat.id in Flag by exact Index.
    destruct (premise_word _ _ _ _ _ _) as [raw|];[rewrite Flag;reflexivity|discriminate]. }
  unfold words,tc_view_words;rewrite tc_load_word_premise.
  destruct (premise_word _ _ _ _ _ (Z.of_nat i)) as [raw|] eqn:Word.
  - exact (flag_premise_word_spec _ (Valid FlagSet _ _ Word)).
  - exact (flag_premise_word_spec _ zero_word_flagged).
Qed.
