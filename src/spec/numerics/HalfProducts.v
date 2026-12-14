(** * Exact widening and products of finite FP16 operands. *)
From Stdlib Require Import ZArith.ZArith Lia Reals.Reals Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary BinarySingleNaN.
From Kcert.Spec.ir Require Import FloatingCompute FloatingConversions FloatingNumericalBudget.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic
  FloatingComputeBridge FloatingConversionBridge FloatingUnits FloatingGrid FloatingOutput.
Open Scope Z_scope.

Lemma reference_real_magnitude : forall f (value : reference_value f),
  (Rabs (reference_real f value) < bpow radix2 (reference_emax f))%R.
Proof.
  intros f [sign|sign|sign payload valid|sign mantissa exponent valid];
    unfold reference_real; cbn.
  all: try (rewrite Rabs_R0; apply bpow_gt_0).
  change (Rabs (F2R (Float radix2 (cond_Zopp sign (Zpos mantissa)) exponent)) <
    bpow radix2 (reference_emax f))%R.
  rewrite <- F2R_Zabs.
  replace (Z.abs (cond_Zopp sign (Zpos mantissa))) with (Zpos mantissa)
    by (destruct sign; cbn; reflexivity).
  apply (BinarySingleNaN.bounded_lt_emax (reference_precision f) (reference_emax f)); exact valid.
Qed.

Lemma half_real_fp32_format : forall (value : reference_value Binary16),
  generic_format radix2 (SpecFloat.fexp 24 128) (reference_real Binary16 value).
Proof.
  intros value.
  pose proof (Binary.FLT_format_B2R 11 16 (reference_precision_positive Binary16) value) as H.
  destruct H as [[mantissa exponent] Value Mantissa Exponent].
  apply generic_format_FLT.
  econstructor 1 with (f := Float radix2 mantissa exponent); simpl in *.
  - exact Value.
  - change (Z.abs mantissa < 16777216); change (Z.abs mantissa < 2048) in Mantissa; lia.
  - change (-149 <= exponent); change (-24 <= exponent) in Exponent; lia.
Qed.

Lemma half_product_fp32_format : forall (left right : reference_value Binary16),
  generic_format radix2 (SpecFloat.fexp 24 128)
    (reference_real Binary16 left * reference_real Binary16 right)%R.
Proof.
  intros left right.
  pose proof (Binary.FLT_format_B2R 11 16 (reference_precision_positive Binary16) left) as L.
  pose proof (Binary.FLT_format_B2R 11 16 (reference_precision_positive Binary16) right) as R.
  destruct L as [[lm le] LV LM LE]; destruct R as [[rm re] RV RM RE].
  apply generic_format_FLT.
  econstructor 1 with (f := Float radix2 (lm*rm) (le+re)); simpl in *.
  - change ((Binary.B2R 11 16 left * Binary.B2R 11 16 right)%R = F2R (Float radix2 (lm*rm) (le+re))).
    rewrite LV, RV; unfold F2R; simpl.
    rewrite mult_IZR, bpow_plus; ring.
  - rewrite Z.abs_mul.
    change (Z.abs lm < 2048) in LM; change (Z.abs rm < 2048) in RM.
    change (Z.abs lm*Z.abs rm < 16777216).
    pose proof (Z.abs_nonneg lm); pose proof (Z.abs_nonneg rm); nia.
  - change (-149 <= le+re); change (-24<=le) in LE; change (-24<=re) in RE; lia.
Qed.

Lemma half_real_fp32_round : forall rounding (value : reference_value Binary16),
  reference_round Binary32 rounding (reference_real Binary16 value) = reference_real Binary16 value.
Proof.
  intros; unfold reference_round; apply round_generic; [apply BinarySingleNaN.valid_rnd_round_mode|apply half_real_fp32_format].
Qed.

Lemma half_product_fp32_round : forall rounding (left right : reference_value Binary16),
  reference_round Binary32 rounding
    (reference_real Binary16 left * reference_real Binary16 right)%R =
    (reference_real Binary16 left * reference_real Binary16 right)%R.
Proof.
  intros; unfold reference_round; apply round_generic; [apply BinarySingleNaN.valid_rnd_round_mode|apply half_product_fp32_format].
Qed.

Lemma half_widen_headroom : forall rounding (value : reference_value Binary16),
  reference_below_overflow Binary32 rounding (reference_real Binary16 value) = true.
Proof.
  intros; unfold reference_below_overflow; rewrite half_real_fp32_round.
  apply Rlt_bool_true.
  eapply Rlt_le_trans; [apply reference_real_magnitude|].
  apply bpow_le; change (16<=128); lia.
Qed.

Lemma half_product_headroom : forall rounding (left right : reference_value Binary16),
  reference_below_overflow Binary32 rounding
    (reference_real Binary16 left * reference_real Binary16 right)%R = true.
Proof.
  intros; unfold reference_below_overflow; rewrite half_product_fp32_round.
  apply Rlt_bool_true; rewrite Rabs_mult.
  eapply Rlt_le_trans with (bpow radix2 32).
  - replace (32) with (16+16) by reflexivity; rewrite bpow_plus.
    apply Rmult_lt_compat; try apply Rabs_pos; apply reference_real_magnitude.
  - apply bpow_le; change (32<=128); lia.
Qed.

Theorem compute_half_widen_finite : forall rounding raw result,
  floating_raw_valid Binary16 raw ->
  reference_finite Binary16 (reference_from_bits Binary16 raw)=true ->
  floating_compute_format Binary16 Binary32 rounding raw=Some result ->
  floating_raw_valid Binary32 result /\
  reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
  reference_real Binary32 (reference_from_bits Binary32 result)=
    reference_real Binary16 (reference_from_bits Binary16 raw).
Proof.
  intros rounding raw result Valid Finite Conversion.
  destruct (compute_format_finite _ _ _ _ _ Valid Finite
    (half_widen_headroom rounding (reference_from_bits Binary16 raw)) Conversion)
    as [ResultValid [ResultFinite Real]].
  rewrite half_real_fp32_round in Real; auto.
Qed.

Theorem compute_half_widen_units : forall rounding raw result units,
  floating_finite_units Binary16 raw=Some units ->
  floating_compute_format Binary16 Binary32 rounding raw=Some result ->
  floating_product_units Binary32 result=Some (16777216*units).
Proof.
  intros rounding raw result units Units Conversion.
  pose proof (finite_units_valid _ _ _ Units) as Valid.
  destruct (finite_units_reference _ _ _ Units) as [Finite Real].
  destruct (compute_half_widen_finite _ _ _ Valid Finite Conversion)
    as [ResultValid [ResultFinite ResultReal]].
  apply product_units_complete; try assumption.
  rewrite ResultReal,Real; apply eq_sym; apply half_units_product_scale.
Qed.

Theorem compute_widened_half_product_finite : forall rounding left right extended_left extended_right result,
  floating_raw_valid Binary16 left -> floating_raw_valid Binary16 right ->
  reference_finite Binary16 (reference_from_bits Binary16 left)=true ->
  reference_finite Binary16 (reference_from_bits Binary16 right)=true ->
  floating_compute_format Binary16 Binary32 NearestEven left=Some extended_left ->
  floating_compute_format Binary16 Binary32 NearestEven right=Some extended_right ->
  floating_compute_binary Binary32 rounding ComputeMultiply extended_left extended_right=Some result ->
  floating_raw_valid Binary32 result /\
  reference_finite Binary32 (reference_from_bits Binary32 result)=true /\
  reference_real Binary32 (reference_from_bits Binary32 result)=
    (reference_real Binary16 (reference_from_bits Binary16 left)*
     reference_real Binary16 (reference_from_bits Binary16 right))%R.
Proof.
  intros rounding left right extended_left extended_right result
    ValidLeft ValidRight FiniteLeft FiniteRight ExtendLeft ExtendRight Product.
  destruct (compute_half_widen_finite _ _ _ ValidLeft FiniteLeft ExtendLeft)
    as [_ [ExtendedLeftFinite ExtendedLeftReal]].
  destruct (compute_half_widen_finite _ _ _ ValidRight FiniteRight ExtendRight)
    as [_ [ExtendedRightFinite ExtendedRightReal]].
  rewrite (floating_compute_binary_reference Binary32 rounding FloatingMultiply) in Product.
  pose proof (floating_binary_valid _ _ _ _ _ _ Product) as ResultValid.
  apply floating_binary_decoded in Product.
  assert (Head : reference_below_overflow Binary32 rounding
      (reference_real Binary32 (reference_from_bits Binary32 extended_left)*
       reference_real Binary32 (reference_from_bits Binary32 extended_right))%R=true).
  { rewrite ExtendedLeftReal,ExtendedRightReal; apply half_product_headroom. }
  destruct (reference_multiply_finite _ _ _ _ ExtendedLeftFinite ExtendedRightFinite Head)
    as [ResultReal ResultFinite].
  split; [exact ResultValid|].
  rewrite Product; split; [exact ResultFinite|].
  rewrite ResultReal,ExtendedLeftReal,ExtendedRightReal; apply half_product_fp32_round.
Qed.

Theorem compute_widened_half_product_units : forall rounding left right extended_left extended_right result left_units right_units,
  floating_finite_units Binary16 left=Some left_units ->
  floating_finite_units Binary16 right=Some right_units ->
  floating_compute_format Binary16 Binary32 NearestEven left=Some extended_left ->
  floating_compute_format Binary16 Binary32 NearestEven right=Some extended_right ->
  floating_compute_binary Binary32 rounding ComputeMultiply extended_left extended_right=Some result ->
  floating_product_units Binary32 result=Some (left_units*right_units).
Proof.
  intros rounding left right extended_left extended_right result left_units right_units
    LeftUnits RightUnits ExtendLeft ExtendRight Product.
  pose proof (finite_units_valid _ _ _ LeftUnits) as LeftValid.
  pose proof (finite_units_valid _ _ _ RightUnits) as RightValid.
  destruct (finite_units_reference _ _ _ LeftUnits) as [LeftFinite LeftReal].
  destruct (finite_units_reference _ _ _ RightUnits) as [RightFinite RightReal].
  destruct (compute_widened_half_product_finite _ _ _ _ _ _
    LeftValid RightValid LeftFinite RightFinite ExtendLeft ExtendRight Product)
    as [ResultValid [ResultFinite ResultReal]].
  apply product_units_complete; try assumption.
  rewrite ResultReal,LeftReal,RightReal.
  change ((IZR left_units*bpow radix2 (-24))*(IZR right_units*bpow radix2 (-24))=
    IZR(left_units*right_units)*bpow radix2 (-48))%R.
  replace (-48) with ((-24)+(-24)) by ring.
  rewrite mult_IZR,bpow_plus; ring.
Qed.
