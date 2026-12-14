(** Source-order normalization and affine output budgets for two admitted BatchNorm paths. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Lra.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
  PolicyOperations PolicyTransport PolicyMoments.
From Kcert.Analyses.numerics Require Import ColumnBatchNormStateBudget.

Local Open Scope R_scope.

Definition cbh_normalization_room x mean denom :=
  policy_finite mean /\ policy_finite denom /\ 0<fp32_word_real denom /\
  Rabs (fp32_word_real x-fp32_word_real mean)<=policy_overflow /\
  Rabs (fp32_word_real (policy_subtract x mean)/fp32_word_real denom)<=policy_overflow.

Definition cbh_normalization_bound x mean denom mean_error denom_error ideal_scale :=
  policy_normalize_error (fp32_word_real x) (fp32_word_real mean) (fp32_word_real denom)
    (fp32_word_real (policy_subtract x mean)) mean_error denom_error ideal_scale.

Theorem cbh_normalized_pair : forall x left_mean left_denom right_mean right_denom
    ideal_mean ideal_scale left_mean_error left_denom_error right_mean_error right_denom_error,
  let left := policy_normalized_word x left_mean left_denom in
  let right := policy_normalized_word x right_mean right_denom in
  policy_finite x -> 0<ideal_scale ->
  cbh_normalization_room x left_mean left_denom -> cbh_normalization_room x right_mean right_denom ->
  Rabs (fp32_word_real left_mean-ideal_mean)<=left_mean_error ->
  Rabs (fp32_word_real right_mean-ideal_mean)<=right_mean_error ->
  Rabs (fp32_word_real left_denom-ideal_scale)<=left_denom_error ->
  Rabs (fp32_word_real right_denom-ideal_scale)<=right_denom_error ->
  policy_finite left /\ policy_finite right /\
  Rabs (fp32_word_real left-fp32_word_real right) <=
    cbh_normalization_bound x left_mean left_denom left_mean_error left_denom_error ideal_scale +
    cbh_normalization_bound x right_mean right_denom right_mean_error right_denom_error ideal_scale.
Proof.
  intros x ml dl mr dr mu scale eml edl emr edr left right X Scale
    [ML [DL [DPLeft [SubtractLeft DivideLeft]]]] [MR [DR [DPRight [SubtractRight DivideRight]]]]
    EML EMR EDL EDR.
  destruct (policy_moments_normalize _ _ _ _ _ _ _ X ML DL DPLeft Scale EML EDL SubtractLeft DivideLeft)
    as [Left ErrorLeft].
  destruct (policy_moments_normalize _ _ _ _ _ _ _ X MR DR DPRight Scale EMR EDR SubtractRight DivideRight)
    as [Right ErrorRight].
  split; [exact Left|split; [exact Right|]].
  change (Rabs (fp32_word_real left-(fp32_word_real x-mu)/scale)<=
    cbh_normalization_bound x ml dl eml edl scale) in ErrorLeft.
  change (Rabs (fp32_word_real right-(fp32_word_real x-mu)/scale)<=
    cbh_normalization_bound x mr dr emr edr scale) in ErrorRight.
  pose proof (policy_abs_sub_triangle (fp32_word_real left) ((fp32_word_real x-mu)/scale)
    (fp32_word_real right)) as Combined.
  replace ((fp32_word_real x-mu)/scale-fp32_word_real right)
    with (-(fp32_word_real right-(fp32_word_real x-mu)/scale)) in Combined by ring.
  rewrite Rabs_Ropp in Combined. lra.
Qed.

Definition cbh_affine_word normalized gain offset :=
  policy_add (policy_multiply normalized gain) offset.

Definition cbh_affine_sum normalized gain offset :=
  fp32_word_real (policy_multiply normalized gain)+fp32_word_real offset.

Definition cbh_affine_room normalized gain offset :=
  Rabs (fp32_word_real normalized*fp32_word_real gain)<=policy_overflow /\
  Rabs (cbh_affine_sum normalized gain offset)<=policy_overflow.

Theorem cbh_affine_pair : forall left right gain offset error,
  policy_finite left -> policy_finite right -> policy_finite gain -> policy_finite offset ->
  cbh_affine_room left gain offset -> cbh_affine_room right gain offset ->
  Rabs (fp32_word_real left-fp32_word_real right)<=error ->
  policy_finite (cbh_affine_word left gain offset) /\
  policy_finite (cbh_affine_word right gain offset) /\
  Rabs (fp32_word_real (cbh_affine_word left gain offset)-
        fp32_word_real (cbh_affine_word right gain offset)) <=
    Rabs (fp32_word_real gain)*error+cbh_scale_pair_roundoff left right gain+
    fp32_u*(Rabs (cbh_affine_sum left gain offset)+Rabs (cbh_affine_sum right gain offset)).
Proof.
  intros left right gain offset error Left Right Gain Offset [LeftProd LeftAdd] [RightProd RightAdd] Error.
  destruct (cbh_shared_scale_pair _ _ _ _ Left Right Gain Error LeftProd RightProd)
    as [LeftScaled [RightScaled ProductError]].
  destruct (policy_add_relative (policy_multiply left gain) offset LeftScaled Offset LeftAdd)
    as [LeftResult [_ LeftRoundoff]].
  destruct (policy_add_relative (policy_multiply right gain) offset RightScaled Offset RightAdd)
    as [RightResult [_ RightRoundoff]].
  split; [exact LeftResult|split; [exact RightResult|]].
  fold cbh_affine_word cbh_affine_sum in LeftRoundoff,RightRoundoff.
  set (a:=fp32_word_real (cbh_affine_word left gain offset)) in *.
  set (b:=fp32_word_real (cbh_affine_word right gain offset)) in *.
  set (al:=cbh_affine_sum left gain offset) in *.
  set (br:=cbh_affine_sum right gain offset) in *.
  assert (Difference:Rabs (al-br)<=Rabs (fp32_word_real gain)*error+cbh_scale_pair_roundoff left right gain).
  { unfold al,br,cbh_affine_sum.
    replace (fp32_word_real (policy_multiply left gain)+fp32_word_real offset-
      (fp32_word_real (policy_multiply right gain)+fp32_word_real offset)) with
      (fp32_word_real (policy_multiply left gain)-fp32_word_real (policy_multiply right gain)) by ring.
    exact ProductError. }
  pose proof (policy_abs_sub_triangle a al b).
  pose proof (policy_abs_sub_triangle al br b).
  replace (br-b) with (-(b-br)) in * by ring.
  rewrite Rabs_Ropp in *.
  change (Rabs (a-al)<=fp32_u*Rabs al) in LeftRoundoff.
  change (Rabs (b-br)<=fp32_u*Rabs br) in RightRoundoff.
  change (Rabs (a-b)<=Rabs (fp32_word_real gain)*error+cbh_scale_pair_roundoff left right gain+
    fp32_u*(Rabs al+Rabs br)).
  rewrite Rmult_plus_distr_l. lra.
Qed.
