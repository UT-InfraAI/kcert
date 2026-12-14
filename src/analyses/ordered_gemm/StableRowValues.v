(** The stable row schedule has the same two source folds. Keeping the
    pointwise results at their row columns changes their storage, not their
    floating point order or the declared arithmetic words. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingValue FloatingConversions FloatingSoftware.
From Kcert.Spec.numerics Require Import PolicyOperations PolicySelection.
From Kcert.Analyses.ordered_gemm Require Import StableRowSyntax.
From Kcert.Analyses.warpfold Require Import WarpFoldValues.
Import ListNotations.
Local Open Scope nat_scope.

Definition stable_step operator old value :=
  match operator with
  | StableMax=>if policy_compare FloatOrderedLessEqual value old then old else value
  | StableSum=>warp_fold_add old value
  end.

Definition stable_leaf_fold operator leaves trips (value:nat->Z) leaf :=
  fold_left (fun acc step=>stable_step operator acc (value (leaf+step*leaves)))
    (seq 0 trips) (stable_fold_seed operator).

Definition stable_row_fold operator leaves trips value :=
  fold_left (fun acc leaf=>stable_step operator acc (stable_leaf_fold operator leaves trips value leaf))
    (seq 0 leaves) (stable_fold_seed operator).

Lemma stable_fold_left_ext : forall (A B:Type) (f g:A->B->A) candidates start,
  (forall acc item,In item candidates->f acc item=g acc item) ->
  fold_left f candidates start=fold_left g candidates start.
Proof.
  intros A B f g candidates. induction candidates as [|item rest IH];intros start H;cbn;[reflexivity|].
  rewrite H by now left. apply IH. intros;apply H;now right.
Qed.

Lemma stable_row_columns : forall leaves trips column,
  0<leaves -> column<leaves*trips ->
  exists owner step,owner<leaves /\ step<trips /\ column=owner+step*leaves /\
    forall owner' step', owner'<leaves -> column=owner'+step'*leaves ->
      owner'=owner /\ step'=step.
Proof.
  intros leaves trips column Positive Bound.
  exists (column mod leaves),(column/leaves).
  pose proof (Nat.mod_upper_bound column leaves ltac:(lia)) as Mod.
  pose proof (Nat.div_mod column leaves ltac:(lia)) as Div.
  split;[exact Mod|].
  split;[apply Nat.Div0.div_lt_upper_bound;nia|].
  split;[nia|].
  intros owner step Small Flat. split.
  - apply (Nat.mod_unique column leaves step owner Small). nia.
  - apply (Nat.div_unique column leaves step owner Small). nia.
Qed.

Theorem stable_row_fold_ext : forall operator leaves trips (source saved:nat->Z),
  (forall column,column<leaves*trips -> saved column=source column) ->
  stable_row_fold operator leaves trips saved=stable_row_fold operator leaves trips source.
Proof.
  intros operator leaves trips source saved Same.
  unfold stable_row_fold. apply stable_fold_left_ext. intros old leaf Leaf.
  apply in_seq in Leaf. f_equal.
  unfold stable_leaf_fold. apply stable_fold_left_ext. intros carry step Step.
  apply in_seq in Step. rewrite Same by nia. reflexivity.
Qed.

Definition stable_exp_value profile maximum value :=
  floating_software_compute profile (policy_subtract value maximum).
Definition stable_normalized_word numerator denominator := policy_divide numerator denominator.
Definition stable_logsumexp_word maximum denominator :=
  option_map (fun logarithm=>warp_fold_add logarithm maximum)
    (floating_software_compute SoftwareFP32LogApproxV1 denominator).

(** This theorem covers the subtraction, exponential, rounding and both
    folds when the declared exponential is defined. The retained values can
    be used by either of the two source finalizations. *)
Theorem stable_saved_transform_and_terms : forall leaves trips profile (source saved exponential:nat->Z)
    maximum,
  (forall column,column<leaves*trips -> saved column=source column) ->
  maximum=stable_row_fold StableMax leaves trips saved ->
  (forall column,column<leaves*trips -> stable_exp_value profile maximum (saved column)=Some (exponential column)) ->
  maximum=stable_row_fold StableMax leaves trips source /\
  forall column,column<leaves*trips ->
    stable_exp_value profile (stable_row_fold StableMax leaves trips source) (source column)=
      Some (exponential column).
Proof.
  intros leaves trips profile source saved exponential maximum Same Fold Terms.
  rewrite (stable_row_fold_ext StableMax _ _ _ _ Same) in Fold.
  split;[exact Fold|].
  intros column Bound. rewrite <-Fold,<-Same by exact Bound. now apply Terms.
Qed.

Theorem stable_saved_exp_fold_and_publication : forall leaves trips (terms saved_terms:nat->Z) maximum,
  (forall column,column<leaves*trips -> saved_terms column=terms column) ->
  let source_total:=stable_row_fold StableSum leaves trips terms in
  let cached_total:=stable_row_fold StableSum leaves trips saved_terms in
  stable_logsumexp_word maximum cached_total=stable_logsumexp_word maximum source_total /\
  forall column,column<leaves*trips ->
    stable_normalized_word (saved_terms column) cached_total=stable_normalized_word (terms column) source_total.
Proof.
  intros leaves trips terms saved_terms maximum Same. cbn zeta.
  rewrite (stable_row_fold_ext StableSum _ _ _ _ Same). split;[reflexivity|].
  intros column Bound. now rewrite Same.
Qed.

From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.

Theorem stable_fold_reconstructs_source : forall operator p q stride j k body fold,
  stable_fold_decode operator p q stride j k body=Some fold ->
  exists syntax,body=wf_kernel syntax.
Proof.
  intros operator p q stride j k body fold Checked. unfold stable_fold_decode in Checked.
  destruct (wf_describe body) as [syntax|] eqn:Decoded;[|discriminate].
  unfold wf_describe in Decoded.
  destruct (wf_parse body) as [parsed|];[|discriminate].
  destruct (structured_region_equalb body (wf_kernel parsed)) eqn:Rebuilt;[|discriminate].
  apply structured_region_equalb_spec in Rebuilt. now exists parsed.
Qed.
