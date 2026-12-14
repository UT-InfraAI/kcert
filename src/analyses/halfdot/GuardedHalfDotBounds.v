(** Pure integer bounds for a guarded scalar half-dot transformation.
    Source recognition and actual floating guard laws are separate obligations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import halfdot.HalfDotNumericalTrace.
From Kcert.Spec.numerics Require Import HalfDotGuards.
Import ListNotations.
Open Scope Z_scope.

Definition small_half_product_limit : Z := 128*2^48.
Definition small_half_dot_norm_limit : Z := 32768*2^48.
Definition small_half_dot_count_limit : nat := 256%nat.

Lemma accumulation_budget_norm_monotone : forall count denominator noise first second,
  0<denominator -> first<=second ->
  accumulation_error_budget count denominator noise first<=
    accumulation_error_budget count denominator noise second.
Proof.
  induction count as [|count IH];intros denominator noise first second Denominator Norm;
    cbn [accumulation_error_budget];[lia|].
  pose proof (IH denominator noise first second Denominator Norm) as Previous.
  pose proof (budget_ceil_mono
    (first+accumulation_error_budget count denominator noise first)
    (second+accumulation_error_budget count denominator noise second)
    denominator ltac:(lia) Denominator);lia.
Qed.

Lemma dot_accumulation_budget_norm_monotone : forall profile count first second,
  first<=second ->dot_accumulation_budget profile count first<=
    dot_accumulation_budget profile count second.
Proof.
  intros profile count first second Norm;unfold dot_accumulation_budget.
  apply accumulation_budget_norm_monotone;[destruct profile;cbn;lia|exact Norm].
Qed.

Lemma bounded_half_dot_norm : forall terms,
  Forall (fun term=>Z.abs term<=small_half_product_limit) terms ->
  half_dot_term_norm terms<=Z.of_nat (length terms)*small_half_product_limit.
Proof.
  intros terms Bounded;induction Bounded;cbn [half_dot_term_norm length].
  - lia.
  - rewrite Nat2Z.inj_succ;nia.
Qed.

Theorem small_half_dot_norm_bound : forall terms,
  (length terms<=small_half_dot_count_limit)%nat ->
  Forall (fun term=>Z.abs term<=small_half_product_limit) terms ->
  half_dot_term_norm terms<=small_half_dot_norm_limit.
Proof.
  intros terms Count Terms.
  pose proof (bounded_half_dot_norm terms Terms) as Bound.
  apply Nat2Z.inj_le in Count.
  change (Z.of_nat (length terms)<=256) in Count.
  change (half_dot_term_norm terms<=Z.of_nat (length terms)*36028797018963968) in Bound.
  change (half_dot_term_norm terms<=9223372036854775808);nia.
Qed.

Example half_dot_maximum_fp16_accumulation_error :
  dot_accumulation_budget DotFP16 small_half_dot_count_limit small_half_dot_norm_limit=
    1227758876770915871.
Proof. vm_compute;reflexivity. Qed.

Example half_dot_maximum_fp32_accumulation_error :
  dot_accumulation_budget DotFP32 small_half_dot_count_limit small_half_dot_norm_limit=
    140738557908380.
Proof. vm_compute;reflexivity. Qed.

Example half_dot_maximum_fp16_headroom :
  dot_trace_guardb Binary16 DotFP16 small_half_dot_count_limit small_half_dot_norm_limit=true.
Proof. vm_compute;reflexivity. Qed.

Example half_dot_maximum_fp32_headroom :
  dot_trace_guardb Binary32 DotFP32 small_half_dot_count_limit small_half_dot_norm_limit=true.
Proof. vm_compute;reflexivity. Qed.

Example half_dot_maximum_source_output_headroom :
  dot_trace_guardb Binary16 DotFP32 small_half_dot_count_limit small_half_dot_norm_limit=true.
Proof. vm_compute;reflexivity. Qed.

Lemma small_half_dot_norm_nonnegative : 0<=small_half_dot_norm_limit.
Proof. change (0<=9223372036854775808);lia. Qed.

(** Keep the recurrence symbolic while checking the generic monotonic proof. *)
Opaque small_half_dot_norm_limit small_half_dot_count_limit.

Theorem small_half_dot_guard : forall format profile count norm,
  dot_trace_guardb format profile small_half_dot_count_limit small_half_dot_norm_limit=true ->
  (count<=small_half_dot_count_limit)%nat ->0<=norm ->norm<=small_half_dot_norm_limit ->
  dot_trace_guardb format profile count norm=true.
Proof.
  intros format profile count norm Maximum Count Nonnegative Norm.
  unfold dot_trace_guardb in Maximum|-*.
  apply Bool.andb_true_iff in Maximum as [_ Maximum].
  apply Z.leb_le in Maximum.
  pose proof (dot_accumulation_budget_norm_monotone profile count norm small_half_dot_norm_limit Norm) as NormBudget.
  pose proof (dot_accumulation_budget_count_monotone profile small_half_dot_norm_limit count
    small_half_dot_count_limit small_half_dot_norm_nonnegative Count) as CountBudget.
  apply Bool.andb_true_iff;split;apply Z.leb_le.
  - exact Nonnegative.
  - eapply Z.le_trans;[|exact Maximum].
    apply Z.add_le_mono;[exact Norm|eapply Z.le_trans;[exact NormBudget|exact CountBudget]].
Qed.

Theorem small_half_dot_fp16_headroom : forall count norm,
  (count<=small_half_dot_count_limit)%nat ->0<=norm ->norm<=small_half_dot_norm_limit ->
  dot_trace_guardb Binary16 DotFP16 count norm=true.
Proof. intros;apply small_half_dot_guard;[exact half_dot_maximum_fp16_headroom|assumption|assumption|assumption]. Qed.

Theorem small_half_dot_fp32_headroom : forall count norm,
  (count<=small_half_dot_count_limit)%nat ->0<=norm ->norm<=small_half_dot_norm_limit ->
  dot_trace_guardb Binary32 DotFP32 count norm=true.
Proof. intros;apply small_half_dot_guard;[exact half_dot_maximum_fp32_headroom|assumption|assumption|assumption]. Qed.

Theorem small_half_dot_source_output_headroom : forall count norm,
  (count<=small_half_dot_count_limit)%nat ->0<=norm ->norm<=small_half_dot_norm_limit ->
  dot_trace_guardb Binary16 DotFP32 count norm=true.
Proof. intros;apply small_half_dot_guard;[exact half_dot_maximum_source_output_headroom|assumption|assumption|assumption]. Qed.

Theorem small_half_dot_terms_headroom : forall terms,
  (length terms<=small_half_dot_count_limit)%nat ->
  Forall (fun term=>Z.abs term<=small_half_product_limit) terms ->
  dot_trace_guardb Binary16 DotFP16 (length terms) (half_dot_term_norm terms)=true /\
  dot_trace_guardb Binary32 DotFP32 (length terms) (half_dot_term_norm terms)=true /\
  dot_trace_guardb Binary16 DotFP32 (length terms) (half_dot_term_norm terms)=true.
Proof.
  intros terms Count Terms.
  pose proof (small_half_dot_norm_bound terms Count Terms) as Norm.
  pose proof (half_dot_term_norm_nonnegative terms) as Nonnegative.
  repeat split;[apply small_half_dot_fp16_headroom|apply small_half_dot_fp32_headroom|
    apply small_half_dot_source_output_headroom];assumption.
Qed.

Lemma direct_half_store_within_profile_budget : forall count norm,
  0<=norm ->dot_accumulation_budget DotFP16 count norm<=dot_stored_budget DotFP16 count norm.
Proof.
  intros count norm Norm;unfold dot_stored_budget,final_rounding_budget.
  assert (Error:0<=dot_accumulation_budget DotFP16 count norm).
  { unfold dot_accumulation_budget;apply accumulation_error_nonnegative;cbn;lia. }
  pose proof (budget_ceil_nonnegative (norm+dot_accumulation_budget DotFP16 count norm)
    2048 ltac:(lia) ltac:(lia));lia.
Qed.

Theorem direct_half_candidate_endpoint_budget : forall count norm ideal reference actual source_units candidate_units,
  (0<count)%nat ->0<=norm ->
  floating_raw_valid Binary16 reference ->floating_raw_valid Binary16 actual ->
  floating_finite_units Binary16 reference=Some source_units ->
  floating_finite_units Binary16 actual=Some candidate_units ->
  Z.abs(16777216*source_units-ideal)<=dot_stored_budget DotFP32 count norm ->
  Z.abs(16777216*candidate_units-ideal)<=dot_accumulation_budget DotFP16 count norm ->
  floating_budget_equiv Binary16 (dot_output_budget DotFP16 count norm) reference actual.
Proof.
  intros count norm ideal reference actual source_units candidate_units Count Norm SourceValid CandidateValid
    SourceUnits CandidateUnits SourceError CandidateError.
  eapply finite_dot_result_budget;try eassumption.
  pose proof (direct_half_store_within_profile_budget count norm Norm);lia.
Qed.

Transparent small_half_dot_norm_limit small_half_dot_count_limit.
