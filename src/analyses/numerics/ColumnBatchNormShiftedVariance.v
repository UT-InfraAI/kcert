(** Propagate the reduction tree addition bound through the shifted variance.
    These bounds concern the given rounded terms of one column. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Lia Lra Psatz.
From Flocq.Core Require Import Raux.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
  PolicyOperations PolicySums PolicyBracket PolicyMoments.
From Kcert.Analyses.numerics Require Import ColumnBatchNormShiftedTree.

Local Open Scope R_scope.

Definition cbh_interval_magnitude lower upper := Rmax (Rabs lower) (Rabs upper).
Definition cbh_interval_minimum_magnitude lower upper := Rmax 0 (Rmax lower (-upper)).
Definition cbh_interval_error lower upper :=
  fp32_u * cbh_interval_magnitude lower upper + policy_tiny.
Definition cbh_rounded_between lower upper rounded :=
  lower - cbh_interval_error lower upper <= rounded <= upper + cbh_interval_error lower upper.

Lemma cbh_interval_absolute : forall lower upper value,
  lower <= value <= upper -> Rabs value <= cbh_interval_magnitude lower upper.
Proof.
  intros lower upper value Inside.
  pose proof (Rle_abs upper).
  pose proof (Rle_abs (-lower)) as Negative; rewrite Rabs_Ropp in Negative.
  unfold cbh_interval_magnitude,Rmax.
  destruct (Rle_dec (Rabs lower) (Rabs upper)); apply Rabs_le; lra.
Qed.

Lemma cbh_interval_square : forall lower upper value,
  lower<=value<=upper ->
  let minimum := cbh_interval_minimum_magnitude lower upper in
  let maximum := cbh_interval_magnitude lower upper in
  minimum*minimum <= value*value <= maximum*maximum.
Proof.
  intros lower upper value Inside minimum maximum.
  pose proof (Rabs_pos value).
  pose proof (Rle_abs value).
  pose proof (Rle_abs (-value)) as Negative; rewrite Rabs_Ropp in Negative.
  pose proof (cbh_interval_absolute _ _ _ Inside) as Bound.
  change (Rabs value<=maximum) in Bound.
  assert (Min:0<=minimum<=Rabs value).
  { unfold minimum,cbh_interval_minimum_magnitude,Rmax.
    destruct (Rle_dec lower (-upper)); destruct (Rle_dec 0 _); lra. }
  replace (value*value) with (Rabs value*Rabs value).
  - split; apply Rmult_le_compat; lra.
  - rewrite <-Rabs_mult, Rabs_pos_eq by nra; reflexivity.
Qed.

Lemma cbh_interval_rounding : forall lower upper value rounded,
  lower <= value <= upper ->
  Rabs (rounded-value) <= fp32_u * Rabs value + policy_tiny ->
  cbh_rounded_between lower upper rounded.
Proof.
  intros lower upper value rounded Inside Error.
  pose proof (cbh_interval_absolute _ _ _ Inside) as Bound.
  pose proof policy_u_range.
  assert (Envelope:fp32_u * Rabs value <= fp32_u * cbh_interval_magnitude lower upper)
    by (apply Rmult_le_compat_l; lra).
  apply Rabs_le_inv in Error.
  unfold cbh_rounded_between, cbh_interval_error; lra.
Qed.

Theorem cbh_guarded_shifted_average_for : forall leaf_steps (sample:nat->Z) count_word,
  let count := (64*(leaf_steps*4))%nat in
  let ideal := policy_sum count (fun row=>fp32_word_real (sample row)) in
  let norm := policy_sum count (fun row=>Rabs (fp32_word_real (sample row))) in
  let error := ((1+fp32_u)^(leaf_steps+17)-1)*norm in
  let lower := (ideal-error)/IZR (Z.of_nat count) in
  let upper := (ideal+error)/IZR (Z.of_nat count) in
  let average := policy_divide (cbh_eval (cbh_batch_tree_for leaf_steps sample)) count_word in
  (0<leaf_steps)%nat ->
  policy_finite count_word -> fp32_word_real count_word = IZR (Z.of_nat count) ->
  (forall row,(row<count)%nat -> policy_finite (sample row)) ->
  (1+fp32_u)^(leaf_steps+17)*norm <= policy_overflow ->
  cbh_interval_magnitude lower upper <= policy_overflow ->
  policy_finite average /\ cbh_rounded_between lower upper (fp32_word_real average).
Proof.
  intros leaf_steps sample count_word count ideal norm error lower upper average Positive Count CountValue Domain Room QuotientRoom.
  destruct (cbh_native_schedule_roundoff_for leaf_steps sample Domain Room) as [Finite Error].
  change (Rabs (fp32_word_real (cbh_eval (cbh_batch_tree_for leaf_steps sample))-ideal)<=error) in Error.
  apply Rabs_le_inv in Error.
  assert (CountPositive:0<IZR (Z.of_nat count)) by (rewrite <-INR_IZR_INZ; apply lt_0_INR; unfold count; lia).
  assert (Inside:lower<=fp32_word_real (cbh_eval (cbh_batch_tree_for leaf_steps sample))/fp32_word_real count_word<=upper).
  { rewrite CountValue; unfold lower,upper,Rdiv.
    split; apply Rmult_le_compat_r; try (apply Rlt_le,Rinv_0_lt_compat); lra. }
  pose proof (cbh_interval_absolute _ _ _ Inside) as Quotient.
  destruct (policy_divide_error _ count_word Finite Count ltac:(rewrite CountValue;lra) ltac:(lra))
    as [Result [_ Rounding]].
  split; [exact Result|].
  exact (cbh_interval_rounding _ _ _ _ Inside Rounding).
Qed.

Theorem cbh_guarded_shifted_average : forall (sample:nat->Z) count_word,
  let count := (64*256)%nat in
  let ideal := policy_sum count (fun row=>fp32_word_real (sample row)) in
  let norm := policy_sum count (fun row=>Rabs (fp32_word_real (sample row))) in
  let error := ((1+fp32_u)^81-1)*norm in
  let lower := (ideal-error)/16384 in
  let upper := (ideal+error)/16384 in
  let average := policy_divide (cbh_eval (cbh_batch_tree sample)) count_word in
  policy_finite count_word -> fp32_word_real count_word=16384 ->
  (forall row,(row<count)%nat -> policy_finite (sample row)) ->
  (1+fp32_u)^81*norm <= policy_overflow ->
  cbh_interval_magnitude lower upper <= policy_overflow ->
  policy_finite average /\ cbh_rounded_between lower upper (fp32_word_real average).
Proof.
  intros sample count_word.
  apply (cbh_guarded_shifted_average_for 64 sample count_word).
  lia.
Qed.

Theorem cbh_guarded_shifted_variance : forall first second first_lower first_upper second_lower second_upper
    square_lower square_upper,
  let centered := policy_multiply first first in
  let lower := second_lower-(square_upper+cbh_interval_error square_lower square_upper) in
  let upper := second_upper-(square_lower-cbh_interval_error square_lower square_upper) in
  let variance := policy_subtract second centered in
  policy_finite first -> policy_finite second ->
  first_lower <= fp32_word_real first <= first_upper ->
  second_lower <= fp32_word_real second <= second_upper ->
  (forall value,first_lower<=value<=first_upper -> square_lower<=value*value<=square_upper) ->
  cbh_interval_magnitude square_lower square_upper <= policy_overflow ->
  cbh_interval_magnitude lower upper <= policy_overflow ->
  policy_finite variance /\ cbh_rounded_between lower upper (fp32_word_real variance).
Proof.
  intros first second first_lower first_upper second_lower second_upper square_lower square_upper
    centered lower upper variance First Second FirstRange SecondRange SquareRange SquareRoom VarianceRoom.
  specialize (SquareRange _ FirstRange).
  pose proof (cbh_interval_absolute _ _ _ SquareRange) as Product.
  destruct (policy_multiply_error first first First First ltac:(lra)) as [Square [_ SquareError]].
  pose proof (cbh_interval_rounding _ _ _ _ SquareRange SquareError) as SquareBounds.
  change (cbh_rounded_between square_lower square_upper (fp32_word_real centered)) in SquareBounds.
  assert (Difference:lower<=fp32_word_real second-fp32_word_real centered<=upper).
  { unfold lower,upper; unfold cbh_rounded_between in SquareBounds; lra. }
  pose proof (cbh_interval_absolute _ _ _ Difference) as Remaining.
  destruct (policy_subtract_relative second centered Second Square ltac:(lra)) as [Finite [_ Error]].
  split; [exact Finite|].
  apply (cbh_interval_rounding _ _ _ _ Difference).
  unfold variance; eapply Rle_trans; [exact Error|].
  pose proof policy_constants_positive as [_ [Tiny _]]; lra.
Qed.

Theorem cbh_guarded_variance_with_epsilon : forall variance epsilon variance_lower variance_upper,
  let lower := variance_lower+fp32_word_real epsilon in
  let upper := variance_upper+fp32_word_real epsilon in
  let radicand := policy_add variance epsilon in
  policy_finite variance -> policy_finite epsilon ->
  variance_lower<=fp32_word_real variance<=variance_upper ->
  cbh_interval_magnitude lower upper <= policy_overflow ->
  policy_finite radicand /\ cbh_rounded_between lower upper (fp32_word_real radicand).
Proof.
  intros variance epsilon variance_lower variance_upper lower upper radicand Var Epsilon InVariance Room.
  assert (Inside:lower<=fp32_word_real variance+fp32_word_real epsilon<=upper)
    by (unfold lower,upper; lra).
  pose proof (cbh_interval_absolute _ _ _ Inside) as Bound.
  destruct (policy_add_relative variance epsilon Var Epsilon ltac:(lra)) as [Finite [_ Error]].
  split; [exact Finite|].
  apply (cbh_interval_rounding _ _ _ _ Inside).
  unfold radicand; eapply Rle_trans; [exact Error|].
  pose proof policy_constants_positive as [_ [Tiny _]]; lra.
Qed.
