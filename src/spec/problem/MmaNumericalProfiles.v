(** * Complete-output budgets for sequential FP16 MMA tiles.
    This profile composes an approved instruction envelope parameterized by
    [mma_half_parameters] (instantiated for both A100 with 18 allowances and
    H100 with 19 allowances). It is separate from the existing rounded-dot
    profiles and adds no target capability.
    A native FP16 result is transported as bits without another rounding step. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingResult FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Spec.target Require Import MmaNumerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaNumerics.
From Kcert.Spec.profiles.h100_v0 Require Import MmaNumerics.
Import ListNotations.
Open Scope Z_scope.

(** ** Profile-parameterized FP16 MMA sequential tile budgets *)

Definition mma_sequential_tiles_at (params : mma_half_parameters) count :=
  ((count + pred (mma_half_inner_dimension params)) / mma_half_inner_dimension params)%nat.
Definition mma_sequential_tile_budget_at (params : mma_half_parameters) tiles norm :=
  accumulation_error_budget (mma_half_rounding_allowances params * tiles)
    (mma_half_denominator params) (mma_half_flush_noise params) norm.
Definition mma_candidate_budget_at (params : mma_half_parameters) count norm :=
  mma_sequential_tile_budget_at params (mma_sequential_tiles_at params count) norm.
Definition mma_complete_output_budget_at (params : mma_half_parameters) count norm :=
  match count with
  | O => 0
  | S _ => budget_ceil (dot_stored_budget DotFP32 count norm + mma_candidate_budget_at params count norm) 16777216
  end.

(** ** Legacy A100 specializations (preserved for backward compatibility) *)

Definition mma_sequential_tiles count :=
  mma_sequential_tiles_at a100_mma_half_envelope_parameters count.
Definition mma_sequential_tile_budget tiles norm :=
  mma_sequential_tile_budget_at a100_mma_half_envelope_parameters tiles norm.
Definition mma_candidate_budget count norm :=
  mma_candidate_budget_at a100_mma_half_envelope_parameters count norm.
Definition mma_complete_output_budget count norm :=
  mma_complete_output_budget_at a100_mma_half_envelope_parameters count norm.

(** ** H100 specializations (19 rounding allowances) *)

Definition h100_mma_sequential_tile_budget tiles norm :=
  mma_sequential_tile_budget_at h100_mma_half_envelope_parameters tiles norm.
Definition h100_mma_candidate_budget count norm :=
  mma_candidate_budget_at h100_mma_half_envelope_parameters count norm.
Definition h100_mma_complete_output_budget count norm :=
  mma_complete_output_budget_at h100_mma_half_envelope_parameters count norm.

Lemma mma_accumulation_budget_norm_monotone : forall steps denominator noise first second,
  0<denominator -> first<=second ->
  accumulation_error_budget steps denominator noise first<=
    accumulation_error_budget steps denominator noise second.
Proof.
  induction steps as [|steps IH];intros denominator noise first second Denominator Norm;cbn;[lia|].
  specialize (IH denominator noise first second Denominator Norm).
  pose proof (budget_ceil_mono
    (first+accumulation_error_budget steps denominator noise first)
    (second+accumulation_error_budget steps denominator noise second)
    denominator ltac:(lia) Denominator);lia.
Qed.

Lemma mma_accumulation_budget_count_monotone : forall denominator noise norm first second,
  0<denominator ->0<=noise ->0<=norm ->(first<=second)%nat ->
  accumulation_error_budget first denominator noise norm<=
    accumulation_error_budget second denominator noise norm.
Proof.
  intros denominator noise norm first second Denominator Noise Norm Count.
  induction Count;[lia|].
  cbn [accumulation_error_budget].
  pose proof (accumulation_error_nonnegative m denominator noise norm Denominator Noise Norm).
  pose proof (budget_ceil_nonnegative
    (norm+accumulation_error_budget m denominator noise norm) denominator ltac:(lia) Denominator);lia.
Qed.

Lemma mma_accumulation_budget_chunks : forall first second denominator noise norm,
  accumulation_error_budget (first+second) denominator noise norm=
    accumulation_error_budget first denominator noise norm+
    accumulation_error_budget second denominator noise
      (norm+accumulation_error_budget first denominator noise norm).
Proof. exact accumulation_error_budget_chunks. Qed.

Lemma mma_sequential_tiles_at_monotone : forall params first second,
  (first<=second)%nat -> (mma_sequential_tiles_at params first<=mma_sequential_tiles_at params second)%nat.
Proof.
  intros params first second Count;unfold mma_sequential_tiles_at;apply Nat.Div0.div_le_mono;lia.
Qed.

Lemma mma_sequential_tiles_at_cover : forall params count,
  (0 < mma_half_inner_dimension params)%nat ->
  (count <= mma_half_inner_dimension params * mma_sequential_tiles_at params count <=
    count + pred (mma_half_inner_dimension params))%nat.
Proof.
  intros params count Pos;unfold mma_sequential_tiles_at.
  pose proof (Nat.div_mod (count + pred (mma_half_inner_dimension params)) (mma_half_inner_dimension params) ltac:(lia)).
  pose proof (Nat.mod_upper_bound (count + pred (mma_half_inner_dimension params)) (mma_half_inner_dimension params) ltac:(lia));lia.
Qed.

Lemma mma_sequential_tiles_monotone : forall first second,
  (first<=second)%nat -> (mma_sequential_tiles first<=mma_sequential_tiles second)%nat.
Proof. exact (mma_sequential_tiles_at_monotone a100_mma_half_envelope_parameters). Qed.

Lemma mma_sequential_tiles_cover : forall count,
  (count<=16*mma_sequential_tiles count<=count+15)%nat.
Proof.
  intro count;exact (mma_sequential_tiles_at_cover a100_mma_half_envelope_parameters count ltac:(cbn;lia)).
Qed.

Lemma mma_sequential_tile_budget_at_nonnegative : forall params tiles norm,
  0<=norm -> 0<=mma_sequential_tile_budget_at params tiles norm.
Proof.
  intros params tiles norm Norm;unfold mma_sequential_tile_budget_at.
  apply accumulation_error_nonnegative;[apply mma_half_denominator_positive|apply mma_half_flush_noise_nonnegative|exact Norm].
Qed.

Lemma mma_sequential_tile_budget_at_norm_monotone : forall params tiles first second,
  first<=second -> mma_sequential_tile_budget_at params tiles first<=mma_sequential_tile_budget_at params tiles second.
Proof.
  intros params tiles first second Norm;unfold mma_sequential_tile_budget_at.
  apply mma_accumulation_budget_norm_monotone;[apply mma_half_denominator_positive|exact Norm].
Qed.

Lemma mma_sequential_tile_budget_at_count_monotone : forall params first second norm,
  (first<=second)%nat -> 0<=norm ->
  mma_sequential_tile_budget_at params first norm<=mma_sequential_tile_budget_at params second norm.
Proof.
  intros params first second norm Count Norm;unfold mma_sequential_tile_budget_at.
  apply mma_accumulation_budget_count_monotone;
    [apply mma_half_denominator_positive|apply mma_half_flush_noise_nonnegative|exact Norm|nia].
Qed.

Theorem mma_sequential_tile_budget_chunk_at : forall params tiles norm,
  mma_sequential_tile_budget_at params (S tiles) norm=
    mma_sequential_tile_budget_at params tiles norm+
    mma_half_error params (norm+mma_sequential_tile_budget_at params tiles norm).
Proof.
  intros params tiles norm;unfold mma_sequential_tile_budget_at,mma_half_error.
  replace (mma_half_rounding_allowances params * S tiles)%nat
    with (mma_half_rounding_allowances params * tiles + mma_half_rounding_allowances params)%nat by lia.
  apply mma_accumulation_budget_chunks.
Qed.

Lemma mma_sequential_tile_budget_nonnegative : forall tiles norm,
  0<=norm ->0<=mma_sequential_tile_budget tiles norm.
Proof. exact (mma_sequential_tile_budget_at_nonnegative a100_mma_half_envelope_parameters). Qed.

Lemma mma_sequential_tile_budget_norm_monotone : forall tiles first second,
  first<=second ->mma_sequential_tile_budget tiles first<=mma_sequential_tile_budget tiles second.
Proof. exact (mma_sequential_tile_budget_at_norm_monotone a100_mma_half_envelope_parameters). Qed.

Lemma mma_sequential_tile_budget_count_monotone : forall first second norm,
  (first<=second)%nat ->0<=norm ->
  mma_sequential_tile_budget first norm<=mma_sequential_tile_budget second norm.
Proof. exact (mma_sequential_tile_budget_at_count_monotone a100_mma_half_envelope_parameters). Qed.

Theorem mma_sequential_tile_budget_chunk : forall tiles norm,
  mma_sequential_tile_budget (S tiles) norm=
    mma_sequential_tile_budget tiles norm+
    mma_half_error a100_mma_half_envelope_parameters
      (norm+mma_sequential_tile_budget tiles norm).
Proof. exact (mma_sequential_tile_budget_chunk_at a100_mma_half_envelope_parameters). Qed.

Theorem h100_mma_sequential_tile_budget_chunk : forall tiles norm,
  h100_mma_sequential_tile_budget (S tiles) norm=
    h100_mma_sequential_tile_budget tiles norm+
    mma_half_error h100_mma_half_envelope_parameters
      (norm+h100_mma_sequential_tile_budget tiles norm).
Proof. exact (mma_sequential_tile_budget_chunk_at h100_mma_half_envelope_parameters). Qed.

Lemma mma_candidate_budget_at_nonnegative : forall params count norm,
  0<=norm -> 0<=mma_candidate_budget_at params count norm.
Proof. intros;apply mma_sequential_tile_budget_at_nonnegative;exact H. Qed.

Lemma mma_candidate_budget_at_norm_monotone : forall params count first second,
  first<=second -> mma_candidate_budget_at params count first<=mma_candidate_budget_at params count second.
Proof. intros;apply mma_sequential_tile_budget_at_norm_monotone;exact H. Qed.

Lemma mma_candidate_budget_at_count_monotone : forall params first second norm,
  (first<=second)%nat -> 0<=norm ->
  mma_candidate_budget_at params first norm<=mma_candidate_budget_at params second norm.
Proof.
  intros;apply mma_sequential_tile_budget_at_count_monotone;[apply mma_sequential_tiles_at_monotone;exact H|exact H0].
Qed.

Lemma mma_candidate_budget_nonnegative : forall count norm,
  0<=norm ->0<=mma_candidate_budget count norm.
Proof. exact (mma_candidate_budget_at_nonnegative a100_mma_half_envelope_parameters). Qed.

Lemma mma_candidate_budget_norm_monotone : forall count first second,
  first<=second ->mma_candidate_budget count first<=mma_candidate_budget count second.
Proof. exact (mma_candidate_budget_at_norm_monotone a100_mma_half_envelope_parameters). Qed.

Lemma mma_candidate_budget_count_monotone : forall first second norm,
  (first<=second)%nat ->0<=norm ->mma_candidate_budget first norm<=mma_candidate_budget second norm.
Proof. exact (mma_candidate_budget_at_count_monotone a100_mma_half_envelope_parameters). Qed.

Lemma mma_complete_output_budget_at_nonnegative : forall params count norm,
  0<=norm -> 0<=mma_complete_output_budget_at params count norm.
Proof.
  intros params [|count] norm Norm;cbn [mma_complete_output_budget_at];[lia|].
  apply budget_ceil_nonnegative;[|lia].
  pose proof (dot_stored_budget_nonnegative DotFP32 (S count) norm Norm).
  pose proof (mma_candidate_budget_at_nonnegative params (S count) norm Norm);lia.
Qed.

Lemma mma_complete_output_budget_nonnegative : forall count norm,
  0<=norm ->0<=mma_complete_output_budget count norm.
Proof. exact (mma_complete_output_budget_at_nonnegative a100_mma_half_envelope_parameters). Qed.

Lemma h100_mma_complete_output_budget_nonnegative : forall count norm,
  0<=norm ->0<=h100_mma_complete_output_budget count norm.
Proof. exact (mma_complete_output_budget_at_nonnegative h100_mma_half_envelope_parameters). Qed.

Lemma mma_source_stored_budget_norm_monotone : forall count first second,
  first<=second ->dot_stored_budget DotFP32 count first<=dot_stored_budget DotFP32 count second.
Proof.
  intros count first second Norm;unfold dot_stored_budget,final_rounding_budget,dot_accumulation_budget.
  pose proof (mma_accumulation_budget_norm_monotone count 16777216 0 first second ltac:(lia) Norm) as Error.
  pose proof (budget_ceil_mono
    (first+accumulation_error_budget count 16777216 0 first)
    (second+accumulation_error_budget count 16777216 0 second) 2048 ltac:(lia) ltac:(lia));cbn;lia.
Qed.

Lemma mma_complete_output_budget_at_norm_monotone : forall params count first second,
  first<=second -> mma_complete_output_budget_at params count first<=mma_complete_output_budget_at params count second.
Proof.
  intros params [|count] first second Norm;cbn [mma_complete_output_budget_at];[lia|].
  apply budget_ceil_mono;[|lia].
  pose proof (mma_source_stored_budget_norm_monotone (S count) first second Norm).
  pose proof (mma_candidate_budget_at_norm_monotone params (S count) first second Norm);lia.
Qed.

Lemma mma_complete_output_budget_norm_monotone : forall count first second,
  first<=second ->mma_complete_output_budget count first<=mma_complete_output_budget count second.
Proof. exact (mma_complete_output_budget_at_norm_monotone a100_mma_half_envelope_parameters). Qed.

Lemma h100_mma_complete_output_budget_norm_monotone : forall count first second,
  first<=second ->h100_mma_complete_output_budget count first<=h100_mma_complete_output_budget count second.
Proof. exact (mma_complete_output_budget_at_norm_monotone h100_mma_half_envelope_parameters). Qed.

Lemma mma_source_stored_budget_count_monotone : forall first second norm,
  (first<=second)%nat ->0<=norm ->
  dot_stored_budget DotFP32 first norm<=dot_stored_budget DotFP32 second norm.
Proof.
  intros first second norm Count Norm;unfold dot_stored_budget,final_rounding_budget,dot_accumulation_budget.
  pose proof (mma_accumulation_budget_count_monotone 16777216 0 norm first second
    ltac:(lia) ltac:(lia) Norm Count) as Error.
  pose proof (budget_ceil_mono
    (norm+accumulation_error_budget first 16777216 0 norm)
    (norm+accumulation_error_budget second 16777216 0 norm) 2048 ltac:(lia) ltac:(lia));cbn;lia.
Qed.

Lemma mma_complete_output_budget_at_count_monotone : forall params first second norm,
  (first<=second)%nat -> 0<=norm ->
  mma_complete_output_budget_at params first norm<=mma_complete_output_budget_at params second norm.
Proof.
  intros params [|first] [|second] norm Count Norm;try (cbn [mma_complete_output_budget_at];lia).
  - apply mma_complete_output_budget_at_nonnegative;exact Norm.
  - cbn [mma_complete_output_budget_at];apply budget_ceil_mono;[|lia].
    pose proof (mma_source_stored_budget_count_monotone (S first) (S second) norm Count Norm).
    pose proof (mma_candidate_budget_at_count_monotone params (S first) (S second) norm Count Norm);lia.
Qed.

Lemma mma_complete_output_budget_count_monotone : forall first second norm,
  (first<=second)%nat ->0<=norm ->
  mma_complete_output_budget first norm<=mma_complete_output_budget second norm.
Proof. exact (mma_complete_output_budget_at_count_monotone a100_mma_half_envelope_parameters). Qed.

Lemma h100_mma_complete_output_budget_count_monotone : forall first second norm,
  (first<=second)%nat ->0<=norm ->
  h100_mma_complete_output_budget first norm<=h100_mma_complete_output_budget second norm.
Proof. exact (mma_complete_output_budget_at_count_monotone h100_mma_half_envelope_parameters). Qed.

(** The tile accumulator already contains the prior error. The source L1 bound
    controls the ideal prefix and this tile's exact source products together. *)
Lemma mma_tile_norm_with_prior_error : forall decoded source_initial prior_error norm,
  Z.abs(mma_half_initial_units decoded-source_initial)<=prior_error ->
  Z.abs source_initial+fold_right (fun term rest=>Z.abs term+rest) 0 (mma_half_product_units decoded)<=norm ->
  mma_half_norm decoded<=norm+prior_error.
Proof.
  intros decoded source_initial prior_error norm Prior SourceNorm.
  unfold mma_half_norm.
  replace (mma_half_initial_units decoded) with
    ((mma_half_initial_units decoded-source_initial)+source_initial) by ring.
  pose proof (Z.abs_triangle (mma_half_initial_units decoded-source_initial) source_initial);lia.
Qed.

Theorem mma_sequential_tile_error_at : forall params tiles norm input decoded actual units source_initial,
  decode_mma_half_dot params input=Some decoded ->
  mma_half_output_envelope params input actual ->
  floating_finite_units Binary16 actual=Some units ->
  Z.abs(mma_half_initial_units decoded-source_initial)<=mma_sequential_tile_budget_at params tiles norm ->
  Z.abs source_initial+fold_right (fun term rest=>Z.abs term+rest) 0 (mma_half_product_units decoded)<=norm ->
  Z.abs(16777216*units-(source_initial+fold_right Z.add 0 (mma_half_product_units decoded)))<=
    mma_sequential_tile_budget_at params (S tiles) norm.
Proof.
  intros params tiles norm input decoded actual units source_initial Decoded Envelope Units Prior SourceNorm.
  pose proof (mma_half_chained_error _ _ _ _ _ _ _ Decoded Envelope Units Prior) as Chained.
  pose proof (mma_tile_norm_with_prior_error _ _ _ _ Prior SourceNorm) as TileNorm.
  pose proof (mma_half_error_monotone params _ _ TileNorm).
  rewrite mma_sequential_tile_budget_chunk_at;lia.
Qed.

Theorem mma_sequential_tile_error : forall tiles norm input decoded actual units source_initial,
  decode_mma_half_dot a100_mma_half_envelope_parameters input=Some decoded ->
  mma_half_output_envelope a100_mma_half_envelope_parameters input actual ->
  floating_finite_units Binary16 actual=Some units ->
  Z.abs(mma_half_initial_units decoded-source_initial)<=mma_sequential_tile_budget tiles norm ->
  Z.abs source_initial+fold_right (fun term rest=>Z.abs term+rest) 0 (mma_half_product_units decoded)<=norm ->
  Z.abs(16777216*units-(source_initial+fold_right Z.add 0 (mma_half_product_units decoded)))<=
    mma_sequential_tile_budget (S tiles) norm.
Proof. exact (mma_sequential_tile_error_at a100_mma_half_envelope_parameters). Qed.

Theorem h100_mma_sequential_tile_error : forall tiles norm input decoded actual units source_initial,
  decode_mma_half_dot h100_mma_half_envelope_parameters input=Some decoded ->
  mma_half_output_envelope h100_mma_half_envelope_parameters input actual ->
  floating_finite_units Binary16 actual=Some units ->
  Z.abs(mma_half_initial_units decoded-source_initial)<=h100_mma_sequential_tile_budget tiles norm ->
  Z.abs source_initial+fold_right (fun term rest=>Z.abs term+rest) 0 (mma_half_product_units decoded)<=norm ->
  Z.abs(16777216*units-(source_initial+fold_right Z.add 0 (mma_half_product_units decoded)))<=
    h100_mma_sequential_tile_budget (S tiles) norm.
Proof. exact (mma_sequential_tile_error_at h100_mma_half_envelope_parameters). Qed.

Theorem mma_finite_endpoint_budget_at : forall params count norm ideal reference actual source_units candidate_units,
  (0<count)%nat -> 0<=norm ->
  floating_raw_valid Binary16 reference -> floating_raw_valid Binary16 actual ->
  floating_finite_units Binary16 reference=Some source_units ->
  floating_finite_units Binary16 actual=Some candidate_units ->
  Z.abs(16777216*source_units-ideal)<=dot_stored_budget DotFP32 count norm ->
  Z.abs(16777216*candidate_units-ideal)<=mma_candidate_budget_at params count norm ->
  floating_budget_equiv Binary16 (mma_complete_output_budget_at params count norm) reference actual.
Proof.
  intros params count norm ideal reference actual source_units candidate_units Count Norm SourceValid CandidateValid
    SourceUnits CandidateUnits SourceError CandidateError.
  split;[apply mma_complete_output_budget_at_nonnegative;exact Norm|].
  split;[exact SourceValid|];split;[exact CandidateValid|].
  right;exists source_units,candidate_units;split;[exact SourceUnits|];split;[exact CandidateUnits|].
  destruct count;[lia|];cbn [mma_complete_output_budget_at].
  eapply finite_outputs_budget;[lia|exact SourceError|exact CandidateError].
Qed.

Theorem mma_finite_endpoint_budget : forall count norm ideal reference actual source_units candidate_units,
  (0<count)%nat ->0<=norm ->
  floating_raw_valid Binary16 reference ->floating_raw_valid Binary16 actual ->
  floating_finite_units Binary16 reference=Some source_units ->
  floating_finite_units Binary16 actual=Some candidate_units ->
  Z.abs(16777216*source_units-ideal)<=dot_stored_budget DotFP32 count norm ->
  Z.abs(16777216*candidate_units-ideal)<=mma_candidate_budget count norm ->
  floating_budget_equiv Binary16 (mma_complete_output_budget count norm) reference actual.
Proof. exact (mma_finite_endpoint_budget_at a100_mma_half_envelope_parameters). Qed.

Theorem h100_mma_finite_endpoint_budget : forall count norm ideal reference actual source_units candidate_units,
  (0<count)%nat ->0<=norm ->
  floating_raw_valid Binary16 reference ->floating_raw_valid Binary16 actual ->
  floating_finite_units Binary16 reference=Some source_units ->
  floating_finite_units Binary16 actual=Some candidate_units ->
  Z.abs(16777216*source_units-ideal)<=dot_stored_budget DotFP32 count norm ->
  Z.abs(16777216*candidate_units-ideal)<=h100_mma_candidate_budget count norm ->
  floating_budget_equiv Binary16 (h100_mma_complete_output_budget count norm) reference actual.
Proof. exact (mma_finite_endpoint_budget_at h100_mma_half_envelope_parameters). Qed.

Lemma mma_empty_output_budget_at : forall params norm,mma_complete_output_budget_at params 0 norm=0.
Proof. reflexivity. Qed.

Lemma mma_empty_output_budget : forall norm,mma_complete_output_budget 0 norm=0.
Proof. reflexivity. Qed.

Theorem mma_empty_output_exact_at : forall params norm reference,
  floating_raw_valid Binary16 reference ->
  floating_budget_equiv Binary16 (mma_complete_output_budget_at params 0 norm) reference reference.
Proof.
  intros params norm reference Valid;apply floating_budget_exact;[cbn;lia|apply floating_result_equiv_refl;exact Valid].
Qed.

Theorem mma_empty_output_exact : forall norm reference,
  floating_raw_valid Binary16 reference ->
  floating_budget_equiv Binary16 (mma_complete_output_budget 0 norm) reference reference.
Proof. exact (mma_empty_output_exact_at a100_mma_half_envelope_parameters). Qed.
