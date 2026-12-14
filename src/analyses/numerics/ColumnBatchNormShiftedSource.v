(** From finite raw column words to the registered shifted-moment budget. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Lia Lra.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
  PolicyOperations PolicySums PolicyMoments.
From Kcert.Analyses.numerics Require Import ColumnBatchNormShiftedTree.
From Kcert.Analyses Require Import ordered_gemm.ColumnBatchNormOrder.

Local Open Scope R_scope.

Definition cbh_column_norm_for leaf_steps sample :=
  policy_sum (64*(leaf_steps*4))%nat (fun j=>Rabs (fp32_word_real (sample j))).

Definition cbh_column_error_for leaf_steps sample :=
  ((1+fp32_u)^(leaf_steps+17)-1)*cbh_column_norm_for leaf_steps sample.

Definition cbh_column_norm sample := cbh_column_norm_for 64 sample.
Definition cbh_column_error sample := cbh_column_error_for 64 sample.

Lemma cbh_bias_scale_finite : forall matrix bias scale,
  policy_finite matrix -> policy_finite bias ->
  Rabs (fp32_word_real matrix+fp32_word_real bias)<=policy_overflow ->
  (forall factor,scale=Some factor -> policy_finite factor /\
    Rabs (fp32_word_real (policy_add matrix bias)*fp32_word_real factor)<=policy_overflow) ->
  policy_finite (cbn_input matrix bias scale).
Proof.
  intros matrix bias [factor|] Matrix Bias Room Scale;
    destruct (policy_add_relative _ _ Matrix Bias Room) as [Sum _]; [|exact Sum].
  destruct (Scale factor eq_refl) as [Factor ProductRoom].
  exact (proj1 (policy_multiply_error _ _ Sum Factor ProductRoom)).
Qed.

Lemma cbh_shifted_square_headroom : forall words anchor j,
  let exact := Rabs (policy_shifted words anchor j) in
  let limit := (1+fp32_u)*exact in
  let delta := fp32_word_real (policy_moment_term words anchor j) in
  policy_finite (words j) -> policy_finite anchor ->
  exact<=policy_overflow -> limit*limit<=policy_overflow ->
  Rabs (delta*delta)<=policy_overflow.
Proof.
  intros words anchor j exact limit delta Word Anchor DifferenceRoom ProductRoom.
  destruct (policy_moment_term_error _ _ _ Word Anchor DifferenceRoom) as [_ Error].
  change (Rabs (delta-policy_shifted words anchor j)<=fp32_u*exact) in Error.
  pose proof (Rabs_triang (delta-policy_shifted words anchor j) (policy_shifted words anchor j)) as Bound.
  replace (delta-policy_shifted words anchor j+policy_shifted words anchor j) with delta in Bound by ring.
  fold exact in Bound.
  assert (Delta:Rabs delta<=limit) by (unfold limit; lra).
  rewrite Rabs_mult.
  eapply Rle_trans; [|exact ProductRoom].
  apply Rmult_le_compat; try apply Rabs_pos; exact Delta.
Qed.

(** The result discharges the raw-term and sum hypotheses of
    [policy_moments_statistics]. Its conclusions are relative to the real
    centered moments of the already-rounded input words. *)
Theorem cbh_trees_supply_shifted_moments_for : forall leaf_steps words anchor count_word epsilon,
  let count := (64*(leaf_steps*4))%nat in
  let first_terms := policy_moment_term words anchor in
  let second_terms := policy_moment_square words anchor in
  let first := cbh_eval (cbh_batch_tree_for leaf_steps first_terms) in
  let second := cbh_eval (cbh_batch_tree_for leaf_steps second_terms) in
  let mean := policy_divide first count_word in
  let square := policy_multiply mean mean in
  let variance := policy_moments_variance_word first second count_word in
  (0<leaf_steps)%nat ->
  policy_finite anchor -> policy_finite count_word -> policy_finite epsilon ->
  fp32_word_real count_word=INR count -> 0<fp32_word_real epsilon ->
  (forall j,(j<count)%nat ->
    let magnitude := Rabs (policy_shifted words anchor j) in
    let delta_limit := (1+fp32_u)*magnitude in
    policy_finite (words j) /\ magnitude<=policy_overflow /\ delta_limit*delta_limit<=policy_overflow) ->
  (1+fp32_u)^(leaf_steps+17)*cbh_column_norm_for leaf_steps first_terms<=policy_overflow ->
  (1+fp32_u)^(leaf_steps+17)*cbh_column_norm_for leaf_steps second_terms<=policy_overflow ->
  Rabs (fp32_word_real first/fp32_word_real count_word)<=policy_overflow ->
  Rabs (fp32_word_real second/fp32_word_real count_word)<=policy_overflow ->
  Rabs (fp32_word_real anchor+fp32_word_real mean)<=policy_overflow ->
  Rabs (fp32_word_real mean*fp32_word_real mean)<=policy_overflow ->
  Rabs (fp32_word_real (policy_divide second count_word)-fp32_word_real square)<=policy_overflow ->
  Rabs (fp32_word_real variance+fp32_word_real epsilon)<=policy_overflow ->
  policy_moments_premises count words anchor first second count_word epsilon
    (cbh_column_error_for leaf_steps first_terms) (cbh_column_error_for leaf_steps second_terms).
Proof.
  intros leaf_steps words anchor count_word epsilon count first_terms second_terms first second mean square variance
    LeafPositive Anchor Count Epsilon CountValue EpsilonPositive Words FirstTreeRoom SecondTreeRoom
    FirstMeanRoom SecondMeanRoom MeanRoom SquareRoom VarianceRoom ShiftedRoom.
  assert (TermRoom:forall j,(j<count)%nat ->
    policy_finite (words j) /\ Rabs (policy_shifted words anchor j)<=policy_overflow /\
    Rabs (fp32_word_real (first_terms j)*fp32_word_real (first_terms j))<=policy_overflow).
  { intros j J; destruct (Words j J) as [Word [DifferenceRoom ProductRoom]].
    split; [exact Word|split; [exact DifferenceRoom|]].
    exact (cbh_shifted_square_headroom _ _ _ Word Anchor DifferenceRoom ProductRoom). }
  assert (FirstTerms:forall j,(j<count)%nat -> policy_finite (first_terms j)).
  { intros j J; destruct (TermRoom j J) as [Word [DifferenceRoom _]].
    exact (proj1 (policy_moment_term_error _ _ _ Word Anchor DifferenceRoom)). }
  assert (SecondTerms:forall j,(j<count)%nat -> policy_finite (second_terms j)).
  { intros j J; destruct (TermRoom j J) as [Word [DifferenceRoom ProductRoom]].
    exact (proj1 (policy_moment_square_error _ _ _ Word Anchor DifferenceRoom ProductRoom)). }
  destruct (cbh_native_schedule_roundoff_for leaf_steps first_terms FirstTerms FirstTreeRoom) as [First FirstError].
  destruct (cbh_native_schedule_roundoff_for leaf_steps second_terms SecondTerms SecondTreeRoom) as [Second SecondError].
  unfold policy_moments_premises.
  split; [unfold count; lia|].
  split; [exact Anchor|]. split; [exact First|]. split; [exact Second|].
  split; [exact Count|]. split; [exact Epsilon|]. split; [exact CountValue|].
  split; [exact EpsilonPositive|]. split; [exact TermRoom|].
  split; [exact FirstError|]. split; [exact SecondError|].
  split; [exact FirstMeanRoom|]. split; [exact SecondMeanRoom|].
  split; [exact MeanRoom|]. split; [exact SquareRoom|].
  split; [exact VarianceRoom|exact ShiftedRoom].
Qed.

Theorem cbh_trees_supply_shifted_moments : forall words anchor count_word epsilon,
  let count := (64*256)%nat in
  let first_terms := policy_moment_term words anchor in
  let second_terms := policy_moment_square words anchor in
  let first := cbh_eval (cbh_batch_tree first_terms) in
  let second := cbh_eval (cbh_batch_tree second_terms) in
  let mean := policy_divide first count_word in
  let square := policy_multiply mean mean in
  let variance := policy_moments_variance_word first second count_word in
  policy_finite anchor -> policy_finite count_word -> policy_finite epsilon ->
  fp32_word_real count_word=INR count -> 0<fp32_word_real epsilon ->
  (forall j,(j<count)%nat ->
    let magnitude := Rabs (policy_shifted words anchor j) in
    let delta_limit := (1+fp32_u)*magnitude in
    policy_finite (words j) /\ magnitude<=policy_overflow /\ delta_limit*delta_limit<=policy_overflow) ->
  (1+fp32_u)^81*cbh_column_norm first_terms<=policy_overflow ->
  (1+fp32_u)^81*cbh_column_norm second_terms<=policy_overflow ->
  Rabs (fp32_word_real first/fp32_word_real count_word)<=policy_overflow ->
  Rabs (fp32_word_real second/fp32_word_real count_word)<=policy_overflow ->
  Rabs (fp32_word_real anchor+fp32_word_real mean)<=policy_overflow ->
  Rabs (fp32_word_real mean*fp32_word_real mean)<=policy_overflow ->
  Rabs (fp32_word_real (policy_divide second count_word)-fp32_word_real square)<=policy_overflow ->
  Rabs (fp32_word_real variance+fp32_word_real epsilon)<=policy_overflow ->
  policy_moments_premises count words anchor first second count_word epsilon
    (cbh_column_error first_terms) (cbh_column_error second_terms).
Proof.
  intros words anchor count_word epsilon.
  apply (cbh_trees_supply_shifted_moments_for 64 words anchor count_word epsilon).
  lia.
Qed.
