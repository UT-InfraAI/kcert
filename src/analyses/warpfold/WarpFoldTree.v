(** Lane zero's exchanged family value is the source tree of the lane folds.
    The relation is structural, so it holds for every binary operation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From Kcert.Spec.machine Require Import I32Subgroup OrderedSubgroup OrderedWarpFold.
From Kcert.Analyses.reduction Require Import OrderedFp32.
From Kcert.Analyses.warpfold Require Import WarpFoldExecution WarpFoldLaunch.
Import ListNotations.

Theorem warp_fold_ordered_values_tree:forall (operation:Z->Z->Z) partials stage lane,
 ordered_values operation partials stage lane=
 ordered_word_tree_eval operation(fun _ physical=>partials physical)(ordered_source_tree stage 0 lane).
Proof.
 intros operation partials stage;induction stage as[|stage IH];intros lane;cbn[ordered_values ordered_source_tree ordered_word_tree_eval];
 [reflexivity|rewrite !IH;reflexivity].
Qed.
Theorem warp_fold_value_source_tree:forall operation update indices seeds family,
 warp_fold_value operation update indices seeds family 5 0=
 ordered_word_tree_eval operation(fun _ lane=>warp_fold_family_partials update indices seeds family lane)
  (ordered_source_tree 5 0 0).
Proof. intros;unfold warp_fold_value;apply warp_fold_ordered_values_tree. Qed.
(** The published roots, one source-ordered tree per family. *)
Theorem warp_fold_roots_source_trees:forall families operation update indices seeds,
 warp_fold_roots families operation update indices seeds=
 map(fun family=>ordered_word_tree_eval operation(fun _ lane=>warp_fold_family_partials update indices seeds family lane)
   (ordered_source_tree 5 0 0))(seq 0 families).
Proof. intros;unfold warp_fold_roots;apply map_ext;intros;apply warp_fold_value_source_tree. Qed.
