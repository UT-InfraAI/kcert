(** * Companion theorem for vectorized (vector<4xf32>) stable-row emission (#1382, #1706 W4).

    [core/WgmmaStableRowEmission.v] defines [srb_vector_scheduleb],
    [srb_vector_chunk_owner], and [srb_vector_chunk_unique];
    [core/StableRowCompositeEmission.v] routes vector width 4 through the
    proved composite [srbc_labelled_row]. This module proves the guard
    characterization [srb_row_native_vector_requires_div4_normalize]. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Strings.String.
From Kcert.Analyses.staged Require Import StableRowComposite.
From Kcert.Emit Require Import StableRowCompositePrinter.
From Kcert.Core Require Import WgmmaStableRowSource WgmmaStableRowEmission StableRowCompositeEmission.
Local Open Scope nat_scope.
Local Open Scope string_scope.

Theorem srb_row_native_vector_requires_div4_normalize : forall plan lbl text,
  srbc_labelled_row plan 4 = Some (lbl, text) ->
  srb_width plan mod 4 = 0 /\
  exists count, srb_finalization plan = SrbNormalize count.
Proof.
  intros plan lbl text Hemit.
  unfold srbc_labelled_row in Hemit.
  destruct (srbc_try_body true (srb_capacity plan) (srb_width plan) (srb_leaf_columns plan)
              (srb_output_words plan) (srb_matrix plan) (srb_fold_output (srb_max_final plan))
              (srbc_ro plan) (srb_transform plan) (srb_exponential plan) (srbc_lse_post plan))
    as [body|] eqn:Htry; [|discriminate].
  unfold srbc_try_body, srbc_prog_opt, srbc_lse_post in Htry.
  match type of Htry with
  | match (if ?g then None else _) with _ => _ end = _ => destruct g; [discriminate|]
  end.
  destruct (srb_finalization plan) as [count|post] eqn:Hfin; [|discriminate].
  destruct (Nat.eqb (srb_width plan mod 4) 0) eqn:Hmod; [|discriminate].
  apply Nat.eqb_eq in Hmod.
  split; [exact Hmod | exists count; reflexivity].
Qed.
